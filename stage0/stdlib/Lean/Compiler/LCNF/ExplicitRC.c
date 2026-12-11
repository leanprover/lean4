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
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg___lam__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* v_vars_257_; lean_object* v_borrows_258_; lean_object* v_vars_259_; lean_object* v_borrows_260_; lean_object* v___x_262_; uint8_t v_isShared_263_; uint8_t v_isSharedCheck_295_; 
v_vars_257_ = lean_ctor_get(v_liveVars1_255_, 0);
lean_inc_ref(v_vars_257_);
v_borrows_258_ = lean_ctor_get(v_liveVars1_255_, 1);
lean_inc_ref(v_borrows_258_);
lean_dec_ref(v_liveVars1_255_);
v_vars_259_ = lean_ctor_get(v_liveVars2_256_, 0);
v_borrows_260_ = lean_ctor_get(v_liveVars2_256_, 1);
v_isSharedCheck_295_ = !lean_is_exclusive(v_liveVars2_256_);
if (v_isSharedCheck_295_ == 0)
{
v___x_262_ = v_liveVars2_256_;
v_isShared_263_ = v_isSharedCheck_295_;
goto v_resetjp_261_;
}
else
{
lean_inc(v_borrows_260_);
lean_inc(v_vars_259_);
lean_dec(v_liveVars2_256_);
v___x_262_ = lean_box(0);
v_isShared_263_ = v_isSharedCheck_295_;
goto v_resetjp_261_;
}
v_resetjp_261_:
{
lean_object* v___x_264_; lean_object* v_size_265_; lean_object* v_buckets_266_; lean_object* v_size_267_; lean_object* v___x_268_; lean_object* v___x_269_; lean_object* v___y_271_; uint8_t v___x_288_; 
v___x_264_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__9));
v_size_265_ = lean_ctor_get(v_vars_257_, 0);
v_buckets_266_ = lean_ctor_get(v_vars_257_, 1);
v_size_267_ = lean_ctor_get(v_vars_259_, 0);
v___x_268_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__10));
v___x_269_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__11));
v___x_288_ = lean_nat_dec_le(v_size_265_, v_size_267_);
if (v___x_288_ == 0)
{
lean_object* v___f_289_; lean_object* v___x_290_; 
v___f_289_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__13));
v___x_290_ = l_Std_DHashMap_Internal_Raw_u2080_insertMany___redArg(v___f_289_, v___x_268_, v___x_269_, v_vars_257_, v_vars_259_);
v___y_271_ = v___x_290_;
goto v___jp_270_;
}
else
{
lean_object* v___f_291_; size_t v_sz_292_; size_t v___x_293_; lean_object* v___x_294_; 
lean_inc_ref(v_buckets_266_);
lean_dec_ref(v_vars_257_);
v___f_291_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__14));
v_sz_292_ = lean_array_size(v_buckets_266_);
v___x_293_ = ((size_t)0ULL);
v___x_294_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_264_, v_buckets_266_, v___f_291_, v_sz_292_, v___x_293_, v_vars_259_);
v___y_271_ = v___x_294_;
goto v___jp_270_;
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
lean_object* v___f_276_; lean_object* v___x_277_; lean_object* v___x_279_; 
v___f_276_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__13));
v___x_277_ = l_Std_DHashMap_Internal_Raw_u2080_insertMany___redArg(v___f_276_, v___x_268_, v___x_269_, v_borrows_258_, v_borrows_260_);
if (v_isShared_263_ == 0)
{
lean_ctor_set(v___x_262_, 1, v___x_277_);
lean_ctor_set(v___x_262_, 0, v___y_271_);
v___x_279_ = v___x_262_;
goto v_reusejp_278_;
}
else
{
lean_object* v_reuseFailAlloc_280_; 
v_reuseFailAlloc_280_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_280_, 0, v___y_271_);
lean_ctor_set(v_reuseFailAlloc_280_, 1, v___x_277_);
v___x_279_ = v_reuseFailAlloc_280_;
goto v_reusejp_278_;
}
v_reusejp_278_:
{
return v___x_279_;
}
}
else
{
lean_object* v___f_281_; size_t v_sz_282_; size_t v___x_283_; lean_object* v___x_284_; lean_object* v___x_286_; 
lean_inc_ref(v_buckets_273_);
lean_dec_ref(v_borrows_258_);
v___f_281_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__14));
v_sz_282_ = lean_array_size(v_buckets_273_);
v___x_283_ = ((size_t)0ULL);
v___x_284_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_264_, v_buckets_273_, v___f_281_, v_sz_282_, v___x_283_, v_borrows_260_);
if (v_isShared_263_ == 0)
{
lean_ctor_set(v___x_262_, 1, v___x_284_);
lean_ctor_set(v___x_262_, 0, v___y_271_);
v___x_286_ = v___x_262_;
goto v_reusejp_285_;
}
else
{
lean_object* v_reuseFailAlloc_287_; 
v_reuseFailAlloc_287_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_287_, 0, v___y_271_);
lean_ctor_set(v_reuseFailAlloc_287_, 1, v___x_284_);
v___x_286_ = v_reuseFailAlloc_287_;
goto v_reusejp_285_;
}
v_reusejp_285_:
{
return v___x_286_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_erase(lean_object* v_liveVars_296_, lean_object* v_fvarId_297_){
_start:
{
lean_object* v_vars_298_; lean_object* v_borrows_299_; lean_object* v___x_301_; uint8_t v_isShared_302_; uint8_t v_isSharedCheck_310_; 
v_vars_298_ = lean_ctor_get(v_liveVars_296_, 0);
v_borrows_299_ = lean_ctor_get(v_liveVars_296_, 1);
v_isSharedCheck_310_ = !lean_is_exclusive(v_liveVars_296_);
if (v_isSharedCheck_310_ == 0)
{
v___x_301_ = v_liveVars_296_;
v_isShared_302_ = v_isSharedCheck_310_;
goto v_resetjp_300_;
}
else
{
lean_inc(v_borrows_299_);
lean_inc(v_vars_298_);
lean_dec(v_liveVars_296_);
v___x_301_ = lean_box(0);
v_isShared_302_ = v_isSharedCheck_310_;
goto v_resetjp_300_;
}
v_resetjp_300_:
{
lean_object* v___x_303_; lean_object* v___x_304_; lean_object* v_vars_305_; lean_object* v_borrows_306_; lean_object* v___x_308_; 
v___x_303_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__10));
v___x_304_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__11));
lean_inc(v_fvarId_297_);
v_vars_305_ = l_Std_DHashMap_Internal_Raw_u2080_erase___redArg(v___x_303_, v___x_304_, v_vars_298_, v_fvarId_297_);
v_borrows_306_ = l_Std_DHashMap_Internal_Raw_u2080_erase___redArg(v___x_303_, v___x_304_, v_borrows_299_, v_fvarId_297_);
if (v_isShared_302_ == 0)
{
lean_ctor_set(v___x_301_, 1, v_borrows_306_);
lean_ctor_set(v___x_301_, 0, v_vars_305_);
v___x_308_ = v___x_301_;
goto v_reusejp_307_;
}
else
{
lean_object* v_reuseFailAlloc_309_; 
v_reuseFailAlloc_309_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_309_, 0, v_vars_305_);
lean_ctor_set(v_reuseFailAlloc_309_, 1, v_borrows_306_);
v___x_308_ = v_reuseFailAlloc_309_;
goto v_reusejp_307_;
}
v_reusejp_307_:
{
return v___x_308_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_insertBorrow(lean_object* v_liveVars_311_, lean_object* v_fvarId_312_){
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
lean_object* v___x_318_; lean_object* v___x_319_; lean_object* v___x_320_; lean_object* v___x_321_; lean_object* v___x_323_; 
v___x_318_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__10));
v___x_319_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__11));
v___x_320_ = lean_box(0);
v___x_321_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___redArg(v___x_318_, v___x_319_, v_borrows_314_, v_fvarId_312_, v___x_320_);
if (v_isShared_317_ == 0)
{
lean_ctor_set(v___x_316_, 1, v___x_321_);
v___x_323_ = v___x_316_;
goto v_reusejp_322_;
}
else
{
lean_object* v_reuseFailAlloc_324_; 
v_reuseFailAlloc_324_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_324_, 0, v_vars_313_);
lean_ctor_set(v_reuseFailAlloc_324_, 1, v___x_321_);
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
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_insertLive(lean_object* v_liveVars_326_, lean_object* v_fvarId_327_){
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
v___x_336_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___redArg(v___x_333_, v___x_334_, v_vars_328_, v_fvarId_327_, v___x_335_);
if (v_isShared_332_ == 0)
{
lean_ctor_set(v___x_331_, 0, v___x_336_);
v___x_338_ = v___x_331_;
goto v_reusejp_337_;
}
else
{
lean_object* v_reuseFailAlloc_339_; 
v_reuseFailAlloc_339_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_339_, 0, v___x_336_);
lean_ctor_set(v_reuseFailAlloc_339_, 1, v_borrows_329_);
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
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo___redArg(lean_object* v_fvarId_349_, lean_object* v_a_350_){
_start:
{
lean_object* v_varMap_352_; lean_object* v___f_353_; lean_object* v___x_354_; lean_object* v___x_355_; lean_object* v___x_356_; 
v_varMap_352_ = lean_ctor_get(v_a_350_, 3);
v___f_353_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo___redArg___closed__0));
v___x_354_ = ((lean_object*)(l_Lean_Compiler_LCNF_instInhabitedVarInfo_default));
lean_inc(v_varMap_352_);
v___x_355_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___redArg(v___f_353_, v___x_354_, v_varMap_352_, v_fvarId_349_);
v___x_356_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_356_, 0, v___x_355_);
return v___x_356_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo___redArg___boxed(lean_object* v_fvarId_357_, lean_object* v_a_358_, lean_object* v_a_359_){
_start:
{
lean_object* v_res_360_; 
v_res_360_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo___redArg(v_fvarId_357_, v_a_358_);
lean_dec_ref(v_a_358_);
return v_res_360_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo(lean_object* v_fvarId_361_, lean_object* v_a_362_, lean_object* v_a_363_, lean_object* v_a_364_, lean_object* v_a_365_, lean_object* v_a_366_, lean_object* v_a_367_){
_start:
{
lean_object* v_varMap_369_; lean_object* v___f_370_; lean_object* v___x_371_; lean_object* v___x_372_; lean_object* v___x_373_; 
v_varMap_369_ = lean_ctor_get(v_a_362_, 3);
v___f_370_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo___redArg___closed__0));
v___x_371_ = ((lean_object*)(l_Lean_Compiler_LCNF_instInhabitedVarInfo_default));
lean_inc(v_varMap_369_);
v___x_372_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___redArg(v___f_370_, v___x_371_, v_varMap_369_, v_fvarId_361_);
v___x_373_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_373_, 0, v___x_372_);
return v___x_373_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo___boxed(lean_object* v_fvarId_374_, lean_object* v_a_375_, lean_object* v_a_376_, lean_object* v_a_377_, lean_object* v_a_378_, lean_object* v_a_379_, lean_object* v_a_380_, lean_object* v_a_381_){
_start:
{
lean_object* v_res_382_; 
v_res_382_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo(v_fvarId_374_, v_a_375_, v_a_376_, v_a_377_, v_a_378_, v_a_379_, v_a_380_);
lean_dec(v_a_380_);
lean_dec_ref(v_a_379_);
lean_dec(v_a_378_);
lean_dec_ref(v_a_377_);
lean_dec(v_a_376_);
lean_dec_ref(v_a_375_);
return v_res_382_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getJpLiveVars___redArg(lean_object* v_fvarId_383_, lean_object* v_a_384_){
_start:
{
lean_object* v_jpLiveVarMap_386_; lean_object* v___f_387_; lean_object* v___x_388_; lean_object* v___x_389_; lean_object* v___x_390_; 
v_jpLiveVarMap_386_ = lean_ctor_get(v_a_384_, 4);
v___f_387_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo___redArg___closed__0));
v___x_388_ = l_Lean_Compiler_LCNF_instInhabitedLiveVars_default;
lean_inc(v_jpLiveVarMap_386_);
v___x_389_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___redArg(v___f_387_, v___x_388_, v_jpLiveVarMap_386_, v_fvarId_383_);
v___x_390_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_390_, 0, v___x_389_);
return v___x_390_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getJpLiveVars___redArg___boxed(lean_object* v_fvarId_391_, lean_object* v_a_392_, lean_object* v_a_393_){
_start:
{
lean_object* v_res_394_; 
v_res_394_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getJpLiveVars___redArg(v_fvarId_391_, v_a_392_);
lean_dec_ref(v_a_392_);
return v_res_394_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getJpLiveVars(lean_object* v_fvarId_395_, lean_object* v_a_396_, lean_object* v_a_397_, lean_object* v_a_398_, lean_object* v_a_399_, lean_object* v_a_400_, lean_object* v_a_401_){
_start:
{
lean_object* v_jpLiveVarMap_403_; lean_object* v___f_404_; lean_object* v___x_405_; lean_object* v___x_406_; lean_object* v___x_407_; 
v_jpLiveVarMap_403_ = lean_ctor_get(v_a_396_, 4);
v___f_404_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo___redArg___closed__0));
v___x_405_ = l_Lean_Compiler_LCNF_instInhabitedLiveVars_default;
lean_inc(v_jpLiveVarMap_403_);
v___x_406_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___redArg(v___f_404_, v___x_405_, v_jpLiveVarMap_403_, v_fvarId_395_);
v___x_407_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_407_, 0, v___x_406_);
return v___x_407_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getJpLiveVars___boxed(lean_object* v_fvarId_408_, lean_object* v_a_409_, lean_object* v_a_410_, lean_object* v_a_411_, lean_object* v_a_412_, lean_object* v_a_413_, lean_object* v_a_414_, lean_object* v_a_415_){
_start:
{
lean_object* v_res_416_; 
v_res_416_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getJpLiveVars(v_fvarId_408_, v_a_409_, v_a_410_, v_a_411_, v_a_412_, v_a_413_, v_a_414_);
lean_dec(v_a_414_);
lean_dec_ref(v_a_413_);
lean_dec(v_a_412_);
lean_dec_ref(v_a_411_);
lean_dec(v_a_410_);
lean_dec_ref(v_a_409_);
return v_res_416_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isLive___redArg(lean_object* v_fvarId_417_, lean_object* v_a_418_){
_start:
{
lean_object* v___x_420_; lean_object* v___x_421_; lean_object* v___x_422_; lean_object* v_vars_423_; uint8_t v___x_424_; lean_object* v___x_425_; lean_object* v___x_426_; 
v___x_420_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__10));
v___x_421_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__11));
v___x_422_ = lean_st_ref_get(v_a_418_);
v_vars_423_ = lean_ctor_get(v___x_422_, 0);
lean_inc_ref(v_vars_423_);
lean_dec(v___x_422_);
v___x_424_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v___x_420_, v___x_421_, v_vars_423_, v_fvarId_417_);
lean_dec_ref(v_vars_423_);
v___x_425_ = lean_box(v___x_424_);
v___x_426_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_426_, 0, v___x_425_);
return v___x_426_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isLive___redArg___boxed(lean_object* v_fvarId_427_, lean_object* v_a_428_, lean_object* v_a_429_){
_start:
{
lean_object* v_res_430_; 
v_res_430_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isLive___redArg(v_fvarId_427_, v_a_428_);
lean_dec(v_a_428_);
return v_res_430_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isLive(lean_object* v_fvarId_431_, lean_object* v_a_432_, lean_object* v_a_433_, lean_object* v_a_434_, lean_object* v_a_435_, lean_object* v_a_436_, lean_object* v_a_437_){
_start:
{
lean_object* v___x_439_; lean_object* v___x_440_; lean_object* v___x_441_; lean_object* v_vars_442_; uint8_t v___x_443_; lean_object* v___x_444_; lean_object* v___x_445_; 
v___x_439_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__10));
v___x_440_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__11));
v___x_441_ = lean_st_ref_get(v_a_433_);
v_vars_442_ = lean_ctor_get(v___x_441_, 0);
lean_inc_ref(v_vars_442_);
lean_dec(v___x_441_);
v___x_443_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v___x_439_, v___x_440_, v_vars_442_, v_fvarId_431_);
lean_dec_ref(v_vars_442_);
v___x_444_ = lean_box(v___x_443_);
v___x_445_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_445_, 0, v___x_444_);
return v___x_445_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isLive___boxed(lean_object* v_fvarId_446_, lean_object* v_a_447_, lean_object* v_a_448_, lean_object* v_a_449_, lean_object* v_a_450_, lean_object* v_a_451_, lean_object* v_a_452_, lean_object* v_a_453_){
_start:
{
lean_object* v_res_454_; 
v_res_454_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isLive(v_fvarId_446_, v_a_447_, v_a_448_, v_a_449_, v_a_450_, v_a_451_, v_a_452_);
lean_dec(v_a_452_);
lean_dec_ref(v_a_451_);
lean_dec(v_a_450_);
lean_dec_ref(v_a_449_);
lean_dec(v_a_448_);
lean_dec_ref(v_a_447_);
return v_res_454_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowed___redArg(lean_object* v_fvarId_455_, lean_object* v_a_456_){
_start:
{
lean_object* v___x_458_; lean_object* v___x_459_; lean_object* v___x_460_; lean_object* v_borrows_461_; uint8_t v___x_462_; lean_object* v___x_463_; lean_object* v___x_464_; 
v___x_458_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__10));
v___x_459_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__11));
v___x_460_ = lean_st_ref_get(v_a_456_);
v_borrows_461_ = lean_ctor_get(v___x_460_, 1);
lean_inc_ref(v_borrows_461_);
lean_dec(v___x_460_);
v___x_462_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v___x_458_, v___x_459_, v_borrows_461_, v_fvarId_455_);
lean_dec_ref(v_borrows_461_);
v___x_463_ = lean_box(v___x_462_);
v___x_464_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_464_, 0, v___x_463_);
return v___x_464_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowed___redArg___boxed(lean_object* v_fvarId_465_, lean_object* v_a_466_, lean_object* v_a_467_){
_start:
{
lean_object* v_res_468_; 
v_res_468_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowed___redArg(v_fvarId_465_, v_a_466_);
lean_dec(v_a_466_);
return v_res_468_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowed(lean_object* v_fvarId_469_, lean_object* v_a_470_, lean_object* v_a_471_, lean_object* v_a_472_, lean_object* v_a_473_, lean_object* v_a_474_, lean_object* v_a_475_){
_start:
{
lean_object* v___x_477_; lean_object* v___x_478_; lean_object* v___x_479_; lean_object* v_borrows_480_; uint8_t v___x_481_; lean_object* v___x_482_; lean_object* v___x_483_; 
v___x_477_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__10));
v___x_478_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__11));
v___x_479_ = lean_st_ref_get(v_a_471_);
v_borrows_480_ = lean_ctor_get(v___x_479_, 1);
lean_inc_ref(v_borrows_480_);
lean_dec(v___x_479_);
v___x_481_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v___x_477_, v___x_478_, v_borrows_480_, v_fvarId_469_);
lean_dec_ref(v_borrows_480_);
v___x_482_ = lean_box(v___x_481_);
v___x_483_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_483_, 0, v___x_482_);
return v___x_483_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowed___boxed(lean_object* v_fvarId_484_, lean_object* v_a_485_, lean_object* v_a_486_, lean_object* v_a_487_, lean_object* v_a_488_, lean_object* v_a_489_, lean_object* v_a_490_, lean_object* v_a_491_){
_start:
{
lean_object* v_res_492_; 
v_res_492_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowed(v_fvarId_484_, v_a_485_, v_a_486_, v_a_487_, v_a_488_, v_a_489_, v_a_490_);
lean_dec(v_a_490_);
lean_dec_ref(v_a_489_);
lean_dec(v_a_488_);
lean_dec_ref(v_a_487_);
lean_dec(v_a_486_);
lean_dec_ref(v_a_485_);
return v_res_492_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_modifyLive___redArg(lean_object* v_f_493_, lean_object* v_a_494_){
_start:
{
lean_object* v___x_496_; lean_object* v___x_497_; lean_object* v___x_498_; lean_object* v___x_499_; lean_object* v___x_500_; 
v___x_496_ = lean_st_ref_take(v_a_494_);
v___x_497_ = lean_box(0);
v___x_498_ = lean_apply_1(v_f_493_, v___x_496_);
v___x_499_ = lean_st_ref_put(v_a_494_, v___x_498_);
v___x_500_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_500_, 0, v___x_497_);
return v___x_500_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_modifyLive___redArg___boxed(lean_object* v_f_501_, lean_object* v_a_502_, lean_object* v_a_503_){
_start:
{
lean_object* v_res_504_; 
v_res_504_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_modifyLive___redArg(v_f_501_, v_a_502_);
lean_dec(v_a_502_);
return v_res_504_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_modifyLive(lean_object* v_f_505_, lean_object* v_a_506_, lean_object* v_a_507_, lean_object* v_a_508_, lean_object* v_a_509_, lean_object* v_a_510_, lean_object* v_a_511_){
_start:
{
lean_object* v___x_513_; lean_object* v___x_514_; lean_object* v___x_515_; lean_object* v___x_516_; lean_object* v___x_517_; 
v___x_513_ = lean_st_ref_take(v_a_507_);
v___x_514_ = lean_box(0);
v___x_515_ = lean_apply_1(v_f_505_, v___x_513_);
v___x_516_ = lean_st_ref_put(v_a_507_, v___x_515_);
v___x_517_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_517_, 0, v___x_514_);
return v___x_517_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_modifyLive___boxed(lean_object* v_f_518_, lean_object* v_a_519_, lean_object* v_a_520_, lean_object* v_a_521_, lean_object* v_a_522_, lean_object* v_a_523_, lean_object* v_a_524_, lean_object* v_a_525_){
_start:
{
lean_object* v_res_526_; 
v_res_526_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_modifyLive(v_f_518_, v_a_519_, v_a_520_, v_a_521_, v_a_522_, v_a_523_, v_a_524_);
lean_dec(v_a_524_);
lean_dec_ref(v_a_523_);
lean_dec(v_a_522_);
lean_dec_ref(v_a_521_);
lean_dec(v_a_520_);
lean_dec_ref(v_a_519_);
return v_res_526_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_modify___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__0(lean_object* v_child_527_, lean_object* v_k_528_, lean_object* v_t_529_){
_start:
{
if (lean_obj_tag(v_t_529_) == 0)
{
lean_object* v_size_530_; lean_object* v_k_531_; lean_object* v_v_532_; lean_object* v_l_533_; lean_object* v_r_534_; lean_object* v___x_536_; uint8_t v_isShared_537_; uint8_t v_isSharedCheck_560_; 
v_size_530_ = lean_ctor_get(v_t_529_, 0);
v_k_531_ = lean_ctor_get(v_t_529_, 1);
v_v_532_ = lean_ctor_get(v_t_529_, 2);
v_l_533_ = lean_ctor_get(v_t_529_, 3);
v_r_534_ = lean_ctor_get(v_t_529_, 4);
v_isSharedCheck_560_ = !lean_is_exclusive(v_t_529_);
if (v_isSharedCheck_560_ == 0)
{
v___x_536_ = v_t_529_;
v_isShared_537_ = v_isSharedCheck_560_;
goto v_resetjp_535_;
}
else
{
lean_inc(v_r_534_);
lean_inc(v_l_533_);
lean_inc(v_v_532_);
lean_inc(v_k_531_);
lean_inc(v_size_530_);
lean_dec(v_t_529_);
v___x_536_ = lean_box(0);
v_isShared_537_ = v_isSharedCheck_560_;
goto v_resetjp_535_;
}
v_resetjp_535_:
{
uint8_t v___x_538_; 
v___x_538_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_528_, v_k_531_);
switch(v___x_538_)
{
case 0:
{
lean_object* v___x_539_; lean_object* v___x_541_; 
v___x_539_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__0(v_child_527_, v_k_528_, v_l_533_);
if (v_isShared_537_ == 0)
{
lean_ctor_set(v___x_536_, 3, v___x_539_);
v___x_541_ = v___x_536_;
goto v_reusejp_540_;
}
else
{
lean_object* v_reuseFailAlloc_542_; 
v_reuseFailAlloc_542_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_542_, 0, v_size_530_);
lean_ctor_set(v_reuseFailAlloc_542_, 1, v_k_531_);
lean_ctor_set(v_reuseFailAlloc_542_, 2, v_v_532_);
lean_ctor_set(v_reuseFailAlloc_542_, 3, v___x_539_);
lean_ctor_set(v_reuseFailAlloc_542_, 4, v_r_534_);
v___x_541_ = v_reuseFailAlloc_542_;
goto v_reusejp_540_;
}
v_reusejp_540_:
{
return v___x_541_;
}
}
case 1:
{
lean_object* v_parents_543_; lean_object* v_children_544_; lean_object* v___x_546_; uint8_t v_isShared_547_; uint8_t v_isSharedCheck_555_; 
lean_dec(v_k_531_);
v_parents_543_ = lean_ctor_get(v_v_532_, 0);
v_children_544_ = lean_ctor_get(v_v_532_, 1);
v_isSharedCheck_555_ = !lean_is_exclusive(v_v_532_);
if (v_isSharedCheck_555_ == 0)
{
v___x_546_ = v_v_532_;
v_isShared_547_ = v_isSharedCheck_555_;
goto v_resetjp_545_;
}
else
{
lean_inc(v_children_544_);
lean_inc(v_parents_543_);
lean_dec(v_v_532_);
v___x_546_ = lean_box(0);
v_isShared_547_ = v_isSharedCheck_555_;
goto v_resetjp_545_;
}
v_resetjp_545_:
{
lean_object* v___x_548_; lean_object* v___x_550_; 
v___x_548_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_548_, 0, v_child_527_);
lean_ctor_set(v___x_548_, 1, v_children_544_);
if (v_isShared_547_ == 0)
{
lean_ctor_set(v___x_546_, 1, v___x_548_);
v___x_550_ = v___x_546_;
goto v_reusejp_549_;
}
else
{
lean_object* v_reuseFailAlloc_554_; 
v_reuseFailAlloc_554_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_554_, 0, v_parents_543_);
lean_ctor_set(v_reuseFailAlloc_554_, 1, v___x_548_);
v___x_550_ = v_reuseFailAlloc_554_;
goto v_reusejp_549_;
}
v_reusejp_549_:
{
lean_object* v___x_552_; 
if (v_isShared_537_ == 0)
{
lean_ctor_set(v___x_536_, 2, v___x_550_);
lean_ctor_set(v___x_536_, 1, v_k_528_);
v___x_552_ = v___x_536_;
goto v_reusejp_551_;
}
else
{
lean_object* v_reuseFailAlloc_553_; 
v_reuseFailAlloc_553_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_553_, 0, v_size_530_);
lean_ctor_set(v_reuseFailAlloc_553_, 1, v_k_528_);
lean_ctor_set(v_reuseFailAlloc_553_, 2, v___x_550_);
lean_ctor_set(v_reuseFailAlloc_553_, 3, v_l_533_);
lean_ctor_set(v_reuseFailAlloc_553_, 4, v_r_534_);
v___x_552_ = v_reuseFailAlloc_553_;
goto v_reusejp_551_;
}
v_reusejp_551_:
{
return v___x_552_;
}
}
}
}
default: 
{
lean_object* v___x_556_; lean_object* v___x_558_; 
v___x_556_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__0(v_child_527_, v_k_528_, v_r_534_);
if (v_isShared_537_ == 0)
{
lean_ctor_set(v___x_536_, 4, v___x_556_);
v___x_558_ = v___x_536_;
goto v_reusejp_557_;
}
else
{
lean_object* v_reuseFailAlloc_559_; 
v_reuseFailAlloc_559_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_559_, 0, v_size_530_);
lean_ctor_set(v_reuseFailAlloc_559_, 1, v_k_531_);
lean_ctor_set(v_reuseFailAlloc_559_, 2, v_v_532_);
lean_ctor_set(v_reuseFailAlloc_559_, 3, v_l_533_);
lean_ctor_set(v_reuseFailAlloc_559_, 4, v___x_556_);
v___x_558_ = v_reuseFailAlloc_559_;
goto v_reusejp_557_;
}
v_reusejp_557_:
{
return v___x_558_;
}
}
}
}
}
else
{
lean_dec(v_k_528_);
lean_dec(v_child_527_);
return v_t_529_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__3(lean_object* v_child_561_, lean_object* v_as_562_, size_t v_i_563_, size_t v_stop_564_, lean_object* v_b_565_){
_start:
{
uint8_t v___x_566_; 
v___x_566_ = lean_usize_dec_eq(v_i_563_, v_stop_564_);
if (v___x_566_ == 0)
{
lean_object* v___x_567_; lean_object* v___x_568_; size_t v___x_569_; size_t v___x_570_; 
v___x_567_ = lean_array_uget_borrowed(v_as_562_, v_i_563_);
lean_inc(v___x_567_);
lean_inc(v_child_561_);
v___x_568_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__0(v_child_561_, v___x_567_, v_b_565_);
v___x_569_ = ((size_t)1ULL);
v___x_570_ = lean_usize_add(v_i_563_, v___x_569_);
v_i_563_ = v___x_570_;
v_b_565_ = v___x_568_;
goto _start;
}
else
{
lean_dec(v_child_561_);
return v_b_565_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__3___boxed(lean_object* v_child_572_, lean_object* v_as_573_, lean_object* v_i_574_, lean_object* v_stop_575_, lean_object* v_b_576_){
_start:
{
size_t v_i_boxed_577_; size_t v_stop_boxed_578_; lean_object* v_res_579_; 
v_i_boxed_577_ = lean_unbox_usize(v_i_574_);
lean_dec(v_i_574_);
v_stop_boxed_578_ = lean_unbox_usize(v_stop_575_);
lean_dec(v_stop_575_);
v_res_579_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__3(v_child_572_, v_as_573_, v_i_boxed_577_, v_stop_boxed_578_, v_b_576_);
lean_dec_ref(v_as_573_);
return v_res_579_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__1___redArg(lean_object* v_k_580_, lean_object* v_v_581_, lean_object* v_t_582_){
_start:
{
if (lean_obj_tag(v_t_582_) == 0)
{
lean_object* v_size_583_; lean_object* v_k_584_; lean_object* v_v_585_; lean_object* v_l_586_; lean_object* v_r_587_; lean_object* v___x_589_; uint8_t v_isShared_590_; uint8_t v_isSharedCheck_867_; 
v_size_583_ = lean_ctor_get(v_t_582_, 0);
v_k_584_ = lean_ctor_get(v_t_582_, 1);
v_v_585_ = lean_ctor_get(v_t_582_, 2);
v_l_586_ = lean_ctor_get(v_t_582_, 3);
v_r_587_ = lean_ctor_get(v_t_582_, 4);
v_isSharedCheck_867_ = !lean_is_exclusive(v_t_582_);
if (v_isSharedCheck_867_ == 0)
{
v___x_589_ = v_t_582_;
v_isShared_590_ = v_isSharedCheck_867_;
goto v_resetjp_588_;
}
else
{
lean_inc(v_r_587_);
lean_inc(v_l_586_);
lean_inc(v_v_585_);
lean_inc(v_k_584_);
lean_inc(v_size_583_);
lean_dec(v_t_582_);
v___x_589_ = lean_box(0);
v_isShared_590_ = v_isSharedCheck_867_;
goto v_resetjp_588_;
}
v_resetjp_588_:
{
uint8_t v___x_591_; 
v___x_591_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_580_, v_k_584_);
switch(v___x_591_)
{
case 0:
{
lean_object* v_impl_592_; lean_object* v___x_593_; 
lean_dec(v_size_583_);
v_impl_592_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__1___redArg(v_k_580_, v_v_581_, v_l_586_);
v___x_593_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_r_587_) == 0)
{
lean_object* v_size_594_; lean_object* v_size_595_; lean_object* v_k_596_; lean_object* v_v_597_; lean_object* v_l_598_; lean_object* v_r_599_; lean_object* v___x_600_; lean_object* v___x_601_; uint8_t v___x_602_; 
v_size_594_ = lean_ctor_get(v_r_587_, 0);
v_size_595_ = lean_ctor_get(v_impl_592_, 0);
v_k_596_ = lean_ctor_get(v_impl_592_, 1);
v_v_597_ = lean_ctor_get(v_impl_592_, 2);
v_l_598_ = lean_ctor_get(v_impl_592_, 3);
v_r_599_ = lean_ctor_get(v_impl_592_, 4);
lean_inc(v_r_599_);
v___x_600_ = lean_unsigned_to_nat(3u);
v___x_601_ = lean_nat_mul(v___x_600_, v_size_594_);
v___x_602_ = lean_nat_dec_lt(v___x_601_, v_size_595_);
lean_dec(v___x_601_);
if (v___x_602_ == 0)
{
lean_object* v___x_603_; lean_object* v___x_604_; lean_object* v___x_606_; 
lean_dec(v_r_599_);
v___x_603_ = lean_nat_add(v___x_593_, v_size_595_);
v___x_604_ = lean_nat_add(v___x_603_, v_size_594_);
lean_dec(v___x_603_);
if (v_isShared_590_ == 0)
{
lean_ctor_set(v___x_589_, 3, v_impl_592_);
lean_ctor_set(v___x_589_, 0, v___x_604_);
v___x_606_ = v___x_589_;
goto v_reusejp_605_;
}
else
{
lean_object* v_reuseFailAlloc_607_; 
v_reuseFailAlloc_607_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_607_, 0, v___x_604_);
lean_ctor_set(v_reuseFailAlloc_607_, 1, v_k_584_);
lean_ctor_set(v_reuseFailAlloc_607_, 2, v_v_585_);
lean_ctor_set(v_reuseFailAlloc_607_, 3, v_impl_592_);
lean_ctor_set(v_reuseFailAlloc_607_, 4, v_r_587_);
v___x_606_ = v_reuseFailAlloc_607_;
goto v_reusejp_605_;
}
v_reusejp_605_:
{
return v___x_606_;
}
}
else
{
lean_object* v___x_609_; uint8_t v_isShared_610_; uint8_t v_isSharedCheck_673_; 
lean_inc(v_l_598_);
lean_inc(v_v_597_);
lean_inc(v_k_596_);
lean_inc(v_size_595_);
v_isSharedCheck_673_ = !lean_is_exclusive(v_impl_592_);
if (v_isSharedCheck_673_ == 0)
{
lean_object* v_unused_674_; lean_object* v_unused_675_; lean_object* v_unused_676_; lean_object* v_unused_677_; lean_object* v_unused_678_; 
v_unused_674_ = lean_ctor_get(v_impl_592_, 4);
lean_dec(v_unused_674_);
v_unused_675_ = lean_ctor_get(v_impl_592_, 3);
lean_dec(v_unused_675_);
v_unused_676_ = lean_ctor_get(v_impl_592_, 2);
lean_dec(v_unused_676_);
v_unused_677_ = lean_ctor_get(v_impl_592_, 1);
lean_dec(v_unused_677_);
v_unused_678_ = lean_ctor_get(v_impl_592_, 0);
lean_dec(v_unused_678_);
v___x_609_ = v_impl_592_;
v_isShared_610_ = v_isSharedCheck_673_;
goto v_resetjp_608_;
}
else
{
lean_dec(v_impl_592_);
v___x_609_ = lean_box(0);
v_isShared_610_ = v_isSharedCheck_673_;
goto v_resetjp_608_;
}
v_resetjp_608_:
{
lean_object* v_size_611_; lean_object* v_size_612_; lean_object* v_k_613_; lean_object* v_v_614_; lean_object* v_l_615_; lean_object* v_r_616_; lean_object* v___x_617_; lean_object* v___x_618_; uint8_t v___x_619_; 
v_size_611_ = lean_ctor_get(v_l_598_, 0);
v_size_612_ = lean_ctor_get(v_r_599_, 0);
v_k_613_ = lean_ctor_get(v_r_599_, 1);
v_v_614_ = lean_ctor_get(v_r_599_, 2);
v_l_615_ = lean_ctor_get(v_r_599_, 3);
v_r_616_ = lean_ctor_get(v_r_599_, 4);
v___x_617_ = lean_unsigned_to_nat(2u);
v___x_618_ = lean_nat_mul(v___x_617_, v_size_611_);
v___x_619_ = lean_nat_dec_lt(v_size_612_, v___x_618_);
lean_dec(v___x_618_);
if (v___x_619_ == 0)
{
lean_object* v___x_621_; uint8_t v_isShared_622_; uint8_t v_isSharedCheck_648_; 
lean_inc(v_r_616_);
lean_inc(v_l_615_);
lean_inc(v_v_614_);
lean_inc(v_k_613_);
v_isSharedCheck_648_ = !lean_is_exclusive(v_r_599_);
if (v_isSharedCheck_648_ == 0)
{
lean_object* v_unused_649_; lean_object* v_unused_650_; lean_object* v_unused_651_; lean_object* v_unused_652_; lean_object* v_unused_653_; 
v_unused_649_ = lean_ctor_get(v_r_599_, 4);
lean_dec(v_unused_649_);
v_unused_650_ = lean_ctor_get(v_r_599_, 3);
lean_dec(v_unused_650_);
v_unused_651_ = lean_ctor_get(v_r_599_, 2);
lean_dec(v_unused_651_);
v_unused_652_ = lean_ctor_get(v_r_599_, 1);
lean_dec(v_unused_652_);
v_unused_653_ = lean_ctor_get(v_r_599_, 0);
lean_dec(v_unused_653_);
v___x_621_ = v_r_599_;
v_isShared_622_ = v_isSharedCheck_648_;
goto v_resetjp_620_;
}
else
{
lean_dec(v_r_599_);
v___x_621_ = lean_box(0);
v_isShared_622_ = v_isSharedCheck_648_;
goto v_resetjp_620_;
}
v_resetjp_620_:
{
lean_object* v___x_623_; lean_object* v___x_624_; lean_object* v___y_626_; lean_object* v___y_627_; lean_object* v___y_628_; lean_object* v___x_636_; lean_object* v___y_638_; 
v___x_623_ = lean_nat_add(v___x_593_, v_size_595_);
lean_dec(v_size_595_);
v___x_624_ = lean_nat_add(v___x_623_, v_size_594_);
lean_dec(v___x_623_);
v___x_636_ = lean_nat_add(v___x_593_, v_size_611_);
if (lean_obj_tag(v_l_615_) == 0)
{
lean_object* v_size_646_; 
v_size_646_ = lean_ctor_get(v_l_615_, 0);
lean_inc(v_size_646_);
v___y_638_ = v_size_646_;
goto v___jp_637_;
}
else
{
lean_object* v___x_647_; 
v___x_647_ = lean_unsigned_to_nat(0u);
v___y_638_ = v___x_647_;
goto v___jp_637_;
}
v___jp_625_:
{
lean_object* v___x_629_; lean_object* v___x_631_; 
v___x_629_ = lean_nat_add(v___y_627_, v___y_628_);
lean_dec(v___y_628_);
lean_dec(v___y_627_);
if (v_isShared_622_ == 0)
{
lean_ctor_set(v___x_621_, 4, v_r_587_);
lean_ctor_set(v___x_621_, 3, v_r_616_);
lean_ctor_set(v___x_621_, 2, v_v_585_);
lean_ctor_set(v___x_621_, 1, v_k_584_);
lean_ctor_set(v___x_621_, 0, v___x_629_);
v___x_631_ = v___x_621_;
goto v_reusejp_630_;
}
else
{
lean_object* v_reuseFailAlloc_635_; 
v_reuseFailAlloc_635_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_635_, 0, v___x_629_);
lean_ctor_set(v_reuseFailAlloc_635_, 1, v_k_584_);
lean_ctor_set(v_reuseFailAlloc_635_, 2, v_v_585_);
lean_ctor_set(v_reuseFailAlloc_635_, 3, v_r_616_);
lean_ctor_set(v_reuseFailAlloc_635_, 4, v_r_587_);
v___x_631_ = v_reuseFailAlloc_635_;
goto v_reusejp_630_;
}
v_reusejp_630_:
{
lean_object* v___x_633_; 
if (v_isShared_610_ == 0)
{
lean_ctor_set(v___x_609_, 4, v___x_631_);
lean_ctor_set(v___x_609_, 3, v___y_626_);
lean_ctor_set(v___x_609_, 2, v_v_614_);
lean_ctor_set(v___x_609_, 1, v_k_613_);
lean_ctor_set(v___x_609_, 0, v___x_624_);
v___x_633_ = v___x_609_;
goto v_reusejp_632_;
}
else
{
lean_object* v_reuseFailAlloc_634_; 
v_reuseFailAlloc_634_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_634_, 0, v___x_624_);
lean_ctor_set(v_reuseFailAlloc_634_, 1, v_k_613_);
lean_ctor_set(v_reuseFailAlloc_634_, 2, v_v_614_);
lean_ctor_set(v_reuseFailAlloc_634_, 3, v___y_626_);
lean_ctor_set(v_reuseFailAlloc_634_, 4, v___x_631_);
v___x_633_ = v_reuseFailAlloc_634_;
goto v_reusejp_632_;
}
v_reusejp_632_:
{
return v___x_633_;
}
}
}
v___jp_637_:
{
lean_object* v___x_639_; lean_object* v___x_641_; 
v___x_639_ = lean_nat_add(v___x_636_, v___y_638_);
lean_dec(v___y_638_);
lean_dec(v___x_636_);
if (v_isShared_590_ == 0)
{
lean_ctor_set(v___x_589_, 4, v_l_615_);
lean_ctor_set(v___x_589_, 3, v_l_598_);
lean_ctor_set(v___x_589_, 2, v_v_597_);
lean_ctor_set(v___x_589_, 1, v_k_596_);
lean_ctor_set(v___x_589_, 0, v___x_639_);
v___x_641_ = v___x_589_;
goto v_reusejp_640_;
}
else
{
lean_object* v_reuseFailAlloc_645_; 
v_reuseFailAlloc_645_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_645_, 0, v___x_639_);
lean_ctor_set(v_reuseFailAlloc_645_, 1, v_k_596_);
lean_ctor_set(v_reuseFailAlloc_645_, 2, v_v_597_);
lean_ctor_set(v_reuseFailAlloc_645_, 3, v_l_598_);
lean_ctor_set(v_reuseFailAlloc_645_, 4, v_l_615_);
v___x_641_ = v_reuseFailAlloc_645_;
goto v_reusejp_640_;
}
v_reusejp_640_:
{
lean_object* v___x_642_; 
v___x_642_ = lean_nat_add(v___x_593_, v_size_594_);
if (lean_obj_tag(v_r_616_) == 0)
{
lean_object* v_size_643_; 
v_size_643_ = lean_ctor_get(v_r_616_, 0);
lean_inc(v_size_643_);
v___y_626_ = v___x_641_;
v___y_627_ = v___x_642_;
v___y_628_ = v_size_643_;
goto v___jp_625_;
}
else
{
lean_object* v___x_644_; 
v___x_644_ = lean_unsigned_to_nat(0u);
v___y_626_ = v___x_641_;
v___y_627_ = v___x_642_;
v___y_628_ = v___x_644_;
goto v___jp_625_;
}
}
}
}
}
else
{
lean_object* v___x_654_; lean_object* v___x_655_; lean_object* v___x_656_; lean_object* v___x_657_; lean_object* v___x_659_; 
lean_del_object(v___x_589_);
v___x_654_ = lean_nat_add(v___x_593_, v_size_595_);
lean_dec(v_size_595_);
v___x_655_ = lean_nat_add(v___x_654_, v_size_594_);
lean_dec(v___x_654_);
v___x_656_ = lean_nat_add(v___x_593_, v_size_594_);
v___x_657_ = lean_nat_add(v___x_656_, v_size_612_);
lean_dec(v___x_656_);
lean_inc_ref(v_r_587_);
if (v_isShared_610_ == 0)
{
lean_ctor_set(v___x_609_, 4, v_r_587_);
lean_ctor_set(v___x_609_, 3, v_r_599_);
lean_ctor_set(v___x_609_, 2, v_v_585_);
lean_ctor_set(v___x_609_, 1, v_k_584_);
lean_ctor_set(v___x_609_, 0, v___x_657_);
v___x_659_ = v___x_609_;
goto v_reusejp_658_;
}
else
{
lean_object* v_reuseFailAlloc_672_; 
v_reuseFailAlloc_672_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_672_, 0, v___x_657_);
lean_ctor_set(v_reuseFailAlloc_672_, 1, v_k_584_);
lean_ctor_set(v_reuseFailAlloc_672_, 2, v_v_585_);
lean_ctor_set(v_reuseFailAlloc_672_, 3, v_r_599_);
lean_ctor_set(v_reuseFailAlloc_672_, 4, v_r_587_);
v___x_659_ = v_reuseFailAlloc_672_;
goto v_reusejp_658_;
}
v_reusejp_658_:
{
lean_object* v___x_661_; uint8_t v_isShared_662_; uint8_t v_isSharedCheck_666_; 
v_isSharedCheck_666_ = !lean_is_exclusive(v_r_587_);
if (v_isSharedCheck_666_ == 0)
{
lean_object* v_unused_667_; lean_object* v_unused_668_; lean_object* v_unused_669_; lean_object* v_unused_670_; lean_object* v_unused_671_; 
v_unused_667_ = lean_ctor_get(v_r_587_, 4);
lean_dec(v_unused_667_);
v_unused_668_ = lean_ctor_get(v_r_587_, 3);
lean_dec(v_unused_668_);
v_unused_669_ = lean_ctor_get(v_r_587_, 2);
lean_dec(v_unused_669_);
v_unused_670_ = lean_ctor_get(v_r_587_, 1);
lean_dec(v_unused_670_);
v_unused_671_ = lean_ctor_get(v_r_587_, 0);
lean_dec(v_unused_671_);
v___x_661_ = v_r_587_;
v_isShared_662_ = v_isSharedCheck_666_;
goto v_resetjp_660_;
}
else
{
lean_dec(v_r_587_);
v___x_661_ = lean_box(0);
v_isShared_662_ = v_isSharedCheck_666_;
goto v_resetjp_660_;
}
v_resetjp_660_:
{
lean_object* v___x_664_; 
if (v_isShared_662_ == 0)
{
lean_ctor_set(v___x_661_, 4, v___x_659_);
lean_ctor_set(v___x_661_, 3, v_l_598_);
lean_ctor_set(v___x_661_, 2, v_v_597_);
lean_ctor_set(v___x_661_, 1, v_k_596_);
lean_ctor_set(v___x_661_, 0, v___x_655_);
v___x_664_ = v___x_661_;
goto v_reusejp_663_;
}
else
{
lean_object* v_reuseFailAlloc_665_; 
v_reuseFailAlloc_665_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_665_, 0, v___x_655_);
lean_ctor_set(v_reuseFailAlloc_665_, 1, v_k_596_);
lean_ctor_set(v_reuseFailAlloc_665_, 2, v_v_597_);
lean_ctor_set(v_reuseFailAlloc_665_, 3, v_l_598_);
lean_ctor_set(v_reuseFailAlloc_665_, 4, v___x_659_);
v___x_664_ = v_reuseFailAlloc_665_;
goto v_reusejp_663_;
}
v_reusejp_663_:
{
return v___x_664_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_679_; 
v_l_679_ = lean_ctor_get(v_impl_592_, 3);
if (lean_obj_tag(v_l_679_) == 0)
{
lean_object* v_r_680_; lean_object* v_k_681_; lean_object* v_v_682_; lean_object* v___x_684_; uint8_t v_isShared_685_; uint8_t v_isSharedCheck_693_; 
lean_inc_ref(v_l_679_);
v_r_680_ = lean_ctor_get(v_impl_592_, 4);
v_k_681_ = lean_ctor_get(v_impl_592_, 1);
v_v_682_ = lean_ctor_get(v_impl_592_, 2);
v_isSharedCheck_693_ = !lean_is_exclusive(v_impl_592_);
if (v_isSharedCheck_693_ == 0)
{
lean_object* v_unused_694_; lean_object* v_unused_695_; 
v_unused_694_ = lean_ctor_get(v_impl_592_, 3);
lean_dec(v_unused_694_);
v_unused_695_ = lean_ctor_get(v_impl_592_, 0);
lean_dec(v_unused_695_);
v___x_684_ = v_impl_592_;
v_isShared_685_ = v_isSharedCheck_693_;
goto v_resetjp_683_;
}
else
{
lean_inc(v_r_680_);
lean_inc(v_v_682_);
lean_inc(v_k_681_);
lean_dec(v_impl_592_);
v___x_684_ = lean_box(0);
v_isShared_685_ = v_isSharedCheck_693_;
goto v_resetjp_683_;
}
v_resetjp_683_:
{
lean_object* v___x_686_; lean_object* v___x_688_; 
v___x_686_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_680_);
if (v_isShared_685_ == 0)
{
lean_ctor_set(v___x_684_, 3, v_r_680_);
lean_ctor_set(v___x_684_, 2, v_v_585_);
lean_ctor_set(v___x_684_, 1, v_k_584_);
lean_ctor_set(v___x_684_, 0, v___x_593_);
v___x_688_ = v___x_684_;
goto v_reusejp_687_;
}
else
{
lean_object* v_reuseFailAlloc_692_; 
v_reuseFailAlloc_692_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_692_, 0, v___x_593_);
lean_ctor_set(v_reuseFailAlloc_692_, 1, v_k_584_);
lean_ctor_set(v_reuseFailAlloc_692_, 2, v_v_585_);
lean_ctor_set(v_reuseFailAlloc_692_, 3, v_r_680_);
lean_ctor_set(v_reuseFailAlloc_692_, 4, v_r_680_);
v___x_688_ = v_reuseFailAlloc_692_;
goto v_reusejp_687_;
}
v_reusejp_687_:
{
lean_object* v___x_690_; 
if (v_isShared_590_ == 0)
{
lean_ctor_set(v___x_589_, 4, v___x_688_);
lean_ctor_set(v___x_589_, 3, v_l_679_);
lean_ctor_set(v___x_589_, 2, v_v_682_);
lean_ctor_set(v___x_589_, 1, v_k_681_);
lean_ctor_set(v___x_589_, 0, v___x_686_);
v___x_690_ = v___x_589_;
goto v_reusejp_689_;
}
else
{
lean_object* v_reuseFailAlloc_691_; 
v_reuseFailAlloc_691_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_691_, 0, v___x_686_);
lean_ctor_set(v_reuseFailAlloc_691_, 1, v_k_681_);
lean_ctor_set(v_reuseFailAlloc_691_, 2, v_v_682_);
lean_ctor_set(v_reuseFailAlloc_691_, 3, v_l_679_);
lean_ctor_set(v_reuseFailAlloc_691_, 4, v___x_688_);
v___x_690_ = v_reuseFailAlloc_691_;
goto v_reusejp_689_;
}
v_reusejp_689_:
{
return v___x_690_;
}
}
}
}
else
{
lean_object* v_r_696_; 
v_r_696_ = lean_ctor_get(v_impl_592_, 4);
lean_inc(v_r_696_);
if (lean_obj_tag(v_r_696_) == 0)
{
lean_object* v_k_697_; lean_object* v_v_698_; lean_object* v___x_700_; uint8_t v_isShared_701_; uint8_t v_isSharedCheck_721_; 
lean_inc(v_l_679_);
v_k_697_ = lean_ctor_get(v_impl_592_, 1);
v_v_698_ = lean_ctor_get(v_impl_592_, 2);
v_isSharedCheck_721_ = !lean_is_exclusive(v_impl_592_);
if (v_isSharedCheck_721_ == 0)
{
lean_object* v_unused_722_; lean_object* v_unused_723_; lean_object* v_unused_724_; 
v_unused_722_ = lean_ctor_get(v_impl_592_, 4);
lean_dec(v_unused_722_);
v_unused_723_ = lean_ctor_get(v_impl_592_, 3);
lean_dec(v_unused_723_);
v_unused_724_ = lean_ctor_get(v_impl_592_, 0);
lean_dec(v_unused_724_);
v___x_700_ = v_impl_592_;
v_isShared_701_ = v_isSharedCheck_721_;
goto v_resetjp_699_;
}
else
{
lean_inc(v_v_698_);
lean_inc(v_k_697_);
lean_dec(v_impl_592_);
v___x_700_ = lean_box(0);
v_isShared_701_ = v_isSharedCheck_721_;
goto v_resetjp_699_;
}
v_resetjp_699_:
{
lean_object* v_k_702_; lean_object* v_v_703_; lean_object* v___x_705_; uint8_t v_isShared_706_; uint8_t v_isSharedCheck_717_; 
v_k_702_ = lean_ctor_get(v_r_696_, 1);
v_v_703_ = lean_ctor_get(v_r_696_, 2);
v_isSharedCheck_717_ = !lean_is_exclusive(v_r_696_);
if (v_isSharedCheck_717_ == 0)
{
lean_object* v_unused_718_; lean_object* v_unused_719_; lean_object* v_unused_720_; 
v_unused_718_ = lean_ctor_get(v_r_696_, 4);
lean_dec(v_unused_718_);
v_unused_719_ = lean_ctor_get(v_r_696_, 3);
lean_dec(v_unused_719_);
v_unused_720_ = lean_ctor_get(v_r_696_, 0);
lean_dec(v_unused_720_);
v___x_705_ = v_r_696_;
v_isShared_706_ = v_isSharedCheck_717_;
goto v_resetjp_704_;
}
else
{
lean_inc(v_v_703_);
lean_inc(v_k_702_);
lean_dec(v_r_696_);
v___x_705_ = lean_box(0);
v_isShared_706_ = v_isSharedCheck_717_;
goto v_resetjp_704_;
}
v_resetjp_704_:
{
lean_object* v___x_707_; lean_object* v___x_709_; 
v___x_707_ = lean_unsigned_to_nat(3u);
if (v_isShared_706_ == 0)
{
lean_ctor_set(v___x_705_, 4, v_l_679_);
lean_ctor_set(v___x_705_, 3, v_l_679_);
lean_ctor_set(v___x_705_, 2, v_v_698_);
lean_ctor_set(v___x_705_, 1, v_k_697_);
lean_ctor_set(v___x_705_, 0, v___x_593_);
v___x_709_ = v___x_705_;
goto v_reusejp_708_;
}
else
{
lean_object* v_reuseFailAlloc_716_; 
v_reuseFailAlloc_716_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_716_, 0, v___x_593_);
lean_ctor_set(v_reuseFailAlloc_716_, 1, v_k_697_);
lean_ctor_set(v_reuseFailAlloc_716_, 2, v_v_698_);
lean_ctor_set(v_reuseFailAlloc_716_, 3, v_l_679_);
lean_ctor_set(v_reuseFailAlloc_716_, 4, v_l_679_);
v___x_709_ = v_reuseFailAlloc_716_;
goto v_reusejp_708_;
}
v_reusejp_708_:
{
lean_object* v___x_711_; 
if (v_isShared_701_ == 0)
{
lean_ctor_set(v___x_700_, 4, v_l_679_);
lean_ctor_set(v___x_700_, 2, v_v_585_);
lean_ctor_set(v___x_700_, 1, v_k_584_);
lean_ctor_set(v___x_700_, 0, v___x_593_);
v___x_711_ = v___x_700_;
goto v_reusejp_710_;
}
else
{
lean_object* v_reuseFailAlloc_715_; 
v_reuseFailAlloc_715_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_715_, 0, v___x_593_);
lean_ctor_set(v_reuseFailAlloc_715_, 1, v_k_584_);
lean_ctor_set(v_reuseFailAlloc_715_, 2, v_v_585_);
lean_ctor_set(v_reuseFailAlloc_715_, 3, v_l_679_);
lean_ctor_set(v_reuseFailAlloc_715_, 4, v_l_679_);
v___x_711_ = v_reuseFailAlloc_715_;
goto v_reusejp_710_;
}
v_reusejp_710_:
{
lean_object* v___x_713_; 
if (v_isShared_590_ == 0)
{
lean_ctor_set(v___x_589_, 4, v___x_711_);
lean_ctor_set(v___x_589_, 3, v___x_709_);
lean_ctor_set(v___x_589_, 2, v_v_703_);
lean_ctor_set(v___x_589_, 1, v_k_702_);
lean_ctor_set(v___x_589_, 0, v___x_707_);
v___x_713_ = v___x_589_;
goto v_reusejp_712_;
}
else
{
lean_object* v_reuseFailAlloc_714_; 
v_reuseFailAlloc_714_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_714_, 0, v___x_707_);
lean_ctor_set(v_reuseFailAlloc_714_, 1, v_k_702_);
lean_ctor_set(v_reuseFailAlloc_714_, 2, v_v_703_);
lean_ctor_set(v_reuseFailAlloc_714_, 3, v___x_709_);
lean_ctor_set(v_reuseFailAlloc_714_, 4, v___x_711_);
v___x_713_ = v_reuseFailAlloc_714_;
goto v_reusejp_712_;
}
v_reusejp_712_:
{
return v___x_713_;
}
}
}
}
}
}
else
{
lean_object* v___x_725_; lean_object* v___x_727_; 
v___x_725_ = lean_unsigned_to_nat(2u);
if (v_isShared_590_ == 0)
{
lean_ctor_set(v___x_589_, 4, v_r_696_);
lean_ctor_set(v___x_589_, 3, v_impl_592_);
lean_ctor_set(v___x_589_, 0, v___x_725_);
v___x_727_ = v___x_589_;
goto v_reusejp_726_;
}
else
{
lean_object* v_reuseFailAlloc_728_; 
v_reuseFailAlloc_728_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_728_, 0, v___x_725_);
lean_ctor_set(v_reuseFailAlloc_728_, 1, v_k_584_);
lean_ctor_set(v_reuseFailAlloc_728_, 2, v_v_585_);
lean_ctor_set(v_reuseFailAlloc_728_, 3, v_impl_592_);
lean_ctor_set(v_reuseFailAlloc_728_, 4, v_r_696_);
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
case 1:
{
lean_object* v___x_730_; 
lean_dec(v_v_585_);
lean_dec(v_k_584_);
if (v_isShared_590_ == 0)
{
lean_ctor_set(v___x_589_, 2, v_v_581_);
lean_ctor_set(v___x_589_, 1, v_k_580_);
v___x_730_ = v___x_589_;
goto v_reusejp_729_;
}
else
{
lean_object* v_reuseFailAlloc_731_; 
v_reuseFailAlloc_731_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_731_, 0, v_size_583_);
lean_ctor_set(v_reuseFailAlloc_731_, 1, v_k_580_);
lean_ctor_set(v_reuseFailAlloc_731_, 2, v_v_581_);
lean_ctor_set(v_reuseFailAlloc_731_, 3, v_l_586_);
lean_ctor_set(v_reuseFailAlloc_731_, 4, v_r_587_);
v___x_730_ = v_reuseFailAlloc_731_;
goto v_reusejp_729_;
}
v_reusejp_729_:
{
return v___x_730_;
}
}
default: 
{
lean_object* v_impl_732_; lean_object* v___x_733_; 
lean_dec(v_size_583_);
v_impl_732_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__1___redArg(v_k_580_, v_v_581_, v_r_587_);
v___x_733_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_l_586_) == 0)
{
lean_object* v_size_734_; lean_object* v_size_735_; lean_object* v_k_736_; lean_object* v_v_737_; lean_object* v_l_738_; lean_object* v_r_739_; lean_object* v___x_740_; lean_object* v___x_741_; uint8_t v___x_742_; 
v_size_734_ = lean_ctor_get(v_l_586_, 0);
v_size_735_ = lean_ctor_get(v_impl_732_, 0);
v_k_736_ = lean_ctor_get(v_impl_732_, 1);
v_v_737_ = lean_ctor_get(v_impl_732_, 2);
v_l_738_ = lean_ctor_get(v_impl_732_, 3);
lean_inc(v_l_738_);
v_r_739_ = lean_ctor_get(v_impl_732_, 4);
v___x_740_ = lean_unsigned_to_nat(3u);
v___x_741_ = lean_nat_mul(v___x_740_, v_size_734_);
v___x_742_ = lean_nat_dec_lt(v___x_741_, v_size_735_);
lean_dec(v___x_741_);
if (v___x_742_ == 0)
{
lean_object* v___x_743_; lean_object* v___x_744_; lean_object* v___x_746_; 
lean_dec(v_l_738_);
v___x_743_ = lean_nat_add(v___x_733_, v_size_734_);
v___x_744_ = lean_nat_add(v___x_743_, v_size_735_);
lean_dec(v___x_743_);
if (v_isShared_590_ == 0)
{
lean_ctor_set(v___x_589_, 4, v_impl_732_);
lean_ctor_set(v___x_589_, 0, v___x_744_);
v___x_746_ = v___x_589_;
goto v_reusejp_745_;
}
else
{
lean_object* v_reuseFailAlloc_747_; 
v_reuseFailAlloc_747_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_747_, 0, v___x_744_);
lean_ctor_set(v_reuseFailAlloc_747_, 1, v_k_584_);
lean_ctor_set(v_reuseFailAlloc_747_, 2, v_v_585_);
lean_ctor_set(v_reuseFailAlloc_747_, 3, v_l_586_);
lean_ctor_set(v_reuseFailAlloc_747_, 4, v_impl_732_);
v___x_746_ = v_reuseFailAlloc_747_;
goto v_reusejp_745_;
}
v_reusejp_745_:
{
return v___x_746_;
}
}
else
{
lean_object* v___x_749_; uint8_t v_isShared_750_; uint8_t v_isSharedCheck_811_; 
lean_inc(v_r_739_);
lean_inc(v_v_737_);
lean_inc(v_k_736_);
lean_inc(v_size_735_);
v_isSharedCheck_811_ = !lean_is_exclusive(v_impl_732_);
if (v_isSharedCheck_811_ == 0)
{
lean_object* v_unused_812_; lean_object* v_unused_813_; lean_object* v_unused_814_; lean_object* v_unused_815_; lean_object* v_unused_816_; 
v_unused_812_ = lean_ctor_get(v_impl_732_, 4);
lean_dec(v_unused_812_);
v_unused_813_ = lean_ctor_get(v_impl_732_, 3);
lean_dec(v_unused_813_);
v_unused_814_ = lean_ctor_get(v_impl_732_, 2);
lean_dec(v_unused_814_);
v_unused_815_ = lean_ctor_get(v_impl_732_, 1);
lean_dec(v_unused_815_);
v_unused_816_ = lean_ctor_get(v_impl_732_, 0);
lean_dec(v_unused_816_);
v___x_749_ = v_impl_732_;
v_isShared_750_ = v_isSharedCheck_811_;
goto v_resetjp_748_;
}
else
{
lean_dec(v_impl_732_);
v___x_749_ = lean_box(0);
v_isShared_750_ = v_isSharedCheck_811_;
goto v_resetjp_748_;
}
v_resetjp_748_:
{
lean_object* v_size_751_; lean_object* v_k_752_; lean_object* v_v_753_; lean_object* v_l_754_; lean_object* v_r_755_; lean_object* v_size_756_; lean_object* v___x_757_; lean_object* v___x_758_; uint8_t v___x_759_; 
v_size_751_ = lean_ctor_get(v_l_738_, 0);
v_k_752_ = lean_ctor_get(v_l_738_, 1);
v_v_753_ = lean_ctor_get(v_l_738_, 2);
v_l_754_ = lean_ctor_get(v_l_738_, 3);
v_r_755_ = lean_ctor_get(v_l_738_, 4);
v_size_756_ = lean_ctor_get(v_r_739_, 0);
v___x_757_ = lean_unsigned_to_nat(2u);
v___x_758_ = lean_nat_mul(v___x_757_, v_size_756_);
v___x_759_ = lean_nat_dec_lt(v_size_751_, v___x_758_);
lean_dec(v___x_758_);
if (v___x_759_ == 0)
{
lean_object* v___x_761_; uint8_t v_isShared_762_; uint8_t v_isSharedCheck_787_; 
lean_inc(v_r_755_);
lean_inc(v_l_754_);
lean_inc(v_v_753_);
lean_inc(v_k_752_);
v_isSharedCheck_787_ = !lean_is_exclusive(v_l_738_);
if (v_isSharedCheck_787_ == 0)
{
lean_object* v_unused_788_; lean_object* v_unused_789_; lean_object* v_unused_790_; lean_object* v_unused_791_; lean_object* v_unused_792_; 
v_unused_788_ = lean_ctor_get(v_l_738_, 4);
lean_dec(v_unused_788_);
v_unused_789_ = lean_ctor_get(v_l_738_, 3);
lean_dec(v_unused_789_);
v_unused_790_ = lean_ctor_get(v_l_738_, 2);
lean_dec(v_unused_790_);
v_unused_791_ = lean_ctor_get(v_l_738_, 1);
lean_dec(v_unused_791_);
v_unused_792_ = lean_ctor_get(v_l_738_, 0);
lean_dec(v_unused_792_);
v___x_761_ = v_l_738_;
v_isShared_762_ = v_isSharedCheck_787_;
goto v_resetjp_760_;
}
else
{
lean_dec(v_l_738_);
v___x_761_ = lean_box(0);
v_isShared_762_ = v_isSharedCheck_787_;
goto v_resetjp_760_;
}
v_resetjp_760_:
{
lean_object* v___x_763_; lean_object* v___x_764_; lean_object* v___y_766_; lean_object* v___y_767_; lean_object* v___y_768_; lean_object* v___y_777_; 
v___x_763_ = lean_nat_add(v___x_733_, v_size_734_);
v___x_764_ = lean_nat_add(v___x_763_, v_size_735_);
lean_dec(v_size_735_);
if (lean_obj_tag(v_l_754_) == 0)
{
lean_object* v_size_785_; 
v_size_785_ = lean_ctor_get(v_l_754_, 0);
lean_inc(v_size_785_);
v___y_777_ = v_size_785_;
goto v___jp_776_;
}
else
{
lean_object* v___x_786_; 
v___x_786_ = lean_unsigned_to_nat(0u);
v___y_777_ = v___x_786_;
goto v___jp_776_;
}
v___jp_765_:
{
lean_object* v___x_769_; lean_object* v___x_771_; 
v___x_769_ = lean_nat_add(v___y_766_, v___y_768_);
lean_dec(v___y_768_);
lean_dec(v___y_766_);
if (v_isShared_762_ == 0)
{
lean_ctor_set(v___x_761_, 4, v_r_739_);
lean_ctor_set(v___x_761_, 3, v_r_755_);
lean_ctor_set(v___x_761_, 2, v_v_737_);
lean_ctor_set(v___x_761_, 1, v_k_736_);
lean_ctor_set(v___x_761_, 0, v___x_769_);
v___x_771_ = v___x_761_;
goto v_reusejp_770_;
}
else
{
lean_object* v_reuseFailAlloc_775_; 
v_reuseFailAlloc_775_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_775_, 0, v___x_769_);
lean_ctor_set(v_reuseFailAlloc_775_, 1, v_k_736_);
lean_ctor_set(v_reuseFailAlloc_775_, 2, v_v_737_);
lean_ctor_set(v_reuseFailAlloc_775_, 3, v_r_755_);
lean_ctor_set(v_reuseFailAlloc_775_, 4, v_r_739_);
v___x_771_ = v_reuseFailAlloc_775_;
goto v_reusejp_770_;
}
v_reusejp_770_:
{
lean_object* v___x_773_; 
if (v_isShared_750_ == 0)
{
lean_ctor_set(v___x_749_, 4, v___x_771_);
lean_ctor_set(v___x_749_, 3, v___y_767_);
lean_ctor_set(v___x_749_, 2, v_v_753_);
lean_ctor_set(v___x_749_, 1, v_k_752_);
lean_ctor_set(v___x_749_, 0, v___x_764_);
v___x_773_ = v___x_749_;
goto v_reusejp_772_;
}
else
{
lean_object* v_reuseFailAlloc_774_; 
v_reuseFailAlloc_774_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_774_, 0, v___x_764_);
lean_ctor_set(v_reuseFailAlloc_774_, 1, v_k_752_);
lean_ctor_set(v_reuseFailAlloc_774_, 2, v_v_753_);
lean_ctor_set(v_reuseFailAlloc_774_, 3, v___y_767_);
lean_ctor_set(v_reuseFailAlloc_774_, 4, v___x_771_);
v___x_773_ = v_reuseFailAlloc_774_;
goto v_reusejp_772_;
}
v_reusejp_772_:
{
return v___x_773_;
}
}
}
v___jp_776_:
{
lean_object* v___x_778_; lean_object* v___x_780_; 
v___x_778_ = lean_nat_add(v___x_763_, v___y_777_);
lean_dec(v___y_777_);
lean_dec(v___x_763_);
if (v_isShared_590_ == 0)
{
lean_ctor_set(v___x_589_, 4, v_l_754_);
lean_ctor_set(v___x_589_, 0, v___x_778_);
v___x_780_ = v___x_589_;
goto v_reusejp_779_;
}
else
{
lean_object* v_reuseFailAlloc_784_; 
v_reuseFailAlloc_784_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_784_, 0, v___x_778_);
lean_ctor_set(v_reuseFailAlloc_784_, 1, v_k_584_);
lean_ctor_set(v_reuseFailAlloc_784_, 2, v_v_585_);
lean_ctor_set(v_reuseFailAlloc_784_, 3, v_l_586_);
lean_ctor_set(v_reuseFailAlloc_784_, 4, v_l_754_);
v___x_780_ = v_reuseFailAlloc_784_;
goto v_reusejp_779_;
}
v_reusejp_779_:
{
lean_object* v___x_781_; 
v___x_781_ = lean_nat_add(v___x_733_, v_size_756_);
if (lean_obj_tag(v_r_755_) == 0)
{
lean_object* v_size_782_; 
v_size_782_ = lean_ctor_get(v_r_755_, 0);
lean_inc(v_size_782_);
v___y_766_ = v___x_781_;
v___y_767_ = v___x_780_;
v___y_768_ = v_size_782_;
goto v___jp_765_;
}
else
{
lean_object* v___x_783_; 
v___x_783_ = lean_unsigned_to_nat(0u);
v___y_766_ = v___x_781_;
v___y_767_ = v___x_780_;
v___y_768_ = v___x_783_;
goto v___jp_765_;
}
}
}
}
}
else
{
lean_object* v___x_793_; lean_object* v___x_794_; lean_object* v___x_795_; lean_object* v___x_797_; 
lean_del_object(v___x_589_);
v___x_793_ = lean_nat_add(v___x_733_, v_size_734_);
v___x_794_ = lean_nat_add(v___x_793_, v_size_735_);
lean_dec(v_size_735_);
v___x_795_ = lean_nat_add(v___x_793_, v_size_751_);
lean_dec(v___x_793_);
lean_inc_ref(v_l_586_);
if (v_isShared_750_ == 0)
{
lean_ctor_set(v___x_749_, 4, v_l_738_);
lean_ctor_set(v___x_749_, 3, v_l_586_);
lean_ctor_set(v___x_749_, 2, v_v_585_);
lean_ctor_set(v___x_749_, 1, v_k_584_);
lean_ctor_set(v___x_749_, 0, v___x_795_);
v___x_797_ = v___x_749_;
goto v_reusejp_796_;
}
else
{
lean_object* v_reuseFailAlloc_810_; 
v_reuseFailAlloc_810_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_810_, 0, v___x_795_);
lean_ctor_set(v_reuseFailAlloc_810_, 1, v_k_584_);
lean_ctor_set(v_reuseFailAlloc_810_, 2, v_v_585_);
lean_ctor_set(v_reuseFailAlloc_810_, 3, v_l_586_);
lean_ctor_set(v_reuseFailAlloc_810_, 4, v_l_738_);
v___x_797_ = v_reuseFailAlloc_810_;
goto v_reusejp_796_;
}
v_reusejp_796_:
{
lean_object* v___x_799_; uint8_t v_isShared_800_; uint8_t v_isSharedCheck_804_; 
v_isSharedCheck_804_ = !lean_is_exclusive(v_l_586_);
if (v_isSharedCheck_804_ == 0)
{
lean_object* v_unused_805_; lean_object* v_unused_806_; lean_object* v_unused_807_; lean_object* v_unused_808_; lean_object* v_unused_809_; 
v_unused_805_ = lean_ctor_get(v_l_586_, 4);
lean_dec(v_unused_805_);
v_unused_806_ = lean_ctor_get(v_l_586_, 3);
lean_dec(v_unused_806_);
v_unused_807_ = lean_ctor_get(v_l_586_, 2);
lean_dec(v_unused_807_);
v_unused_808_ = lean_ctor_get(v_l_586_, 1);
lean_dec(v_unused_808_);
v_unused_809_ = lean_ctor_get(v_l_586_, 0);
lean_dec(v_unused_809_);
v___x_799_ = v_l_586_;
v_isShared_800_ = v_isSharedCheck_804_;
goto v_resetjp_798_;
}
else
{
lean_dec(v_l_586_);
v___x_799_ = lean_box(0);
v_isShared_800_ = v_isSharedCheck_804_;
goto v_resetjp_798_;
}
v_resetjp_798_:
{
lean_object* v___x_802_; 
if (v_isShared_800_ == 0)
{
lean_ctor_set(v___x_799_, 4, v_r_739_);
lean_ctor_set(v___x_799_, 3, v___x_797_);
lean_ctor_set(v___x_799_, 2, v_v_737_);
lean_ctor_set(v___x_799_, 1, v_k_736_);
lean_ctor_set(v___x_799_, 0, v___x_794_);
v___x_802_ = v___x_799_;
goto v_reusejp_801_;
}
else
{
lean_object* v_reuseFailAlloc_803_; 
v_reuseFailAlloc_803_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_803_, 0, v___x_794_);
lean_ctor_set(v_reuseFailAlloc_803_, 1, v_k_736_);
lean_ctor_set(v_reuseFailAlloc_803_, 2, v_v_737_);
lean_ctor_set(v_reuseFailAlloc_803_, 3, v___x_797_);
lean_ctor_set(v_reuseFailAlloc_803_, 4, v_r_739_);
v___x_802_ = v_reuseFailAlloc_803_;
goto v_reusejp_801_;
}
v_reusejp_801_:
{
return v___x_802_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_817_; 
v_l_817_ = lean_ctor_get(v_impl_732_, 3);
lean_inc(v_l_817_);
if (lean_obj_tag(v_l_817_) == 0)
{
lean_object* v_r_818_; lean_object* v_k_819_; lean_object* v_v_820_; lean_object* v___x_822_; uint8_t v_isShared_823_; uint8_t v_isSharedCheck_843_; 
v_r_818_ = lean_ctor_get(v_impl_732_, 4);
v_k_819_ = lean_ctor_get(v_impl_732_, 1);
v_v_820_ = lean_ctor_get(v_impl_732_, 2);
v_isSharedCheck_843_ = !lean_is_exclusive(v_impl_732_);
if (v_isSharedCheck_843_ == 0)
{
lean_object* v_unused_844_; lean_object* v_unused_845_; 
v_unused_844_ = lean_ctor_get(v_impl_732_, 3);
lean_dec(v_unused_844_);
v_unused_845_ = lean_ctor_get(v_impl_732_, 0);
lean_dec(v_unused_845_);
v___x_822_ = v_impl_732_;
v_isShared_823_ = v_isSharedCheck_843_;
goto v_resetjp_821_;
}
else
{
lean_inc(v_r_818_);
lean_inc(v_v_820_);
lean_inc(v_k_819_);
lean_dec(v_impl_732_);
v___x_822_ = lean_box(0);
v_isShared_823_ = v_isSharedCheck_843_;
goto v_resetjp_821_;
}
v_resetjp_821_:
{
lean_object* v_k_824_; lean_object* v_v_825_; lean_object* v___x_827_; uint8_t v_isShared_828_; uint8_t v_isSharedCheck_839_; 
v_k_824_ = lean_ctor_get(v_l_817_, 1);
v_v_825_ = lean_ctor_get(v_l_817_, 2);
v_isSharedCheck_839_ = !lean_is_exclusive(v_l_817_);
if (v_isSharedCheck_839_ == 0)
{
lean_object* v_unused_840_; lean_object* v_unused_841_; lean_object* v_unused_842_; 
v_unused_840_ = lean_ctor_get(v_l_817_, 4);
lean_dec(v_unused_840_);
v_unused_841_ = lean_ctor_get(v_l_817_, 3);
lean_dec(v_unused_841_);
v_unused_842_ = lean_ctor_get(v_l_817_, 0);
lean_dec(v_unused_842_);
v___x_827_ = v_l_817_;
v_isShared_828_ = v_isSharedCheck_839_;
goto v_resetjp_826_;
}
else
{
lean_inc(v_v_825_);
lean_inc(v_k_824_);
lean_dec(v_l_817_);
v___x_827_ = lean_box(0);
v_isShared_828_ = v_isSharedCheck_839_;
goto v_resetjp_826_;
}
v_resetjp_826_:
{
lean_object* v___x_829_; lean_object* v___x_831_; 
v___x_829_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_818_, 2);
if (v_isShared_828_ == 0)
{
lean_ctor_set(v___x_827_, 4, v_r_818_);
lean_ctor_set(v___x_827_, 3, v_r_818_);
lean_ctor_set(v___x_827_, 2, v_v_585_);
lean_ctor_set(v___x_827_, 1, v_k_584_);
lean_ctor_set(v___x_827_, 0, v___x_733_);
v___x_831_ = v___x_827_;
goto v_reusejp_830_;
}
else
{
lean_object* v_reuseFailAlloc_838_; 
v_reuseFailAlloc_838_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_838_, 0, v___x_733_);
lean_ctor_set(v_reuseFailAlloc_838_, 1, v_k_584_);
lean_ctor_set(v_reuseFailAlloc_838_, 2, v_v_585_);
lean_ctor_set(v_reuseFailAlloc_838_, 3, v_r_818_);
lean_ctor_set(v_reuseFailAlloc_838_, 4, v_r_818_);
v___x_831_ = v_reuseFailAlloc_838_;
goto v_reusejp_830_;
}
v_reusejp_830_:
{
lean_object* v___x_833_; 
lean_inc(v_r_818_);
if (v_isShared_823_ == 0)
{
lean_ctor_set(v___x_822_, 3, v_r_818_);
lean_ctor_set(v___x_822_, 0, v___x_733_);
v___x_833_ = v___x_822_;
goto v_reusejp_832_;
}
else
{
lean_object* v_reuseFailAlloc_837_; 
v_reuseFailAlloc_837_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_837_, 0, v___x_733_);
lean_ctor_set(v_reuseFailAlloc_837_, 1, v_k_819_);
lean_ctor_set(v_reuseFailAlloc_837_, 2, v_v_820_);
lean_ctor_set(v_reuseFailAlloc_837_, 3, v_r_818_);
lean_ctor_set(v_reuseFailAlloc_837_, 4, v_r_818_);
v___x_833_ = v_reuseFailAlloc_837_;
goto v_reusejp_832_;
}
v_reusejp_832_:
{
lean_object* v___x_835_; 
if (v_isShared_590_ == 0)
{
lean_ctor_set(v___x_589_, 4, v___x_833_);
lean_ctor_set(v___x_589_, 3, v___x_831_);
lean_ctor_set(v___x_589_, 2, v_v_825_);
lean_ctor_set(v___x_589_, 1, v_k_824_);
lean_ctor_set(v___x_589_, 0, v___x_829_);
v___x_835_ = v___x_589_;
goto v_reusejp_834_;
}
else
{
lean_object* v_reuseFailAlloc_836_; 
v_reuseFailAlloc_836_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_836_, 0, v___x_829_);
lean_ctor_set(v_reuseFailAlloc_836_, 1, v_k_824_);
lean_ctor_set(v_reuseFailAlloc_836_, 2, v_v_825_);
lean_ctor_set(v_reuseFailAlloc_836_, 3, v___x_831_);
lean_ctor_set(v_reuseFailAlloc_836_, 4, v___x_833_);
v___x_835_ = v_reuseFailAlloc_836_;
goto v_reusejp_834_;
}
v_reusejp_834_:
{
return v___x_835_;
}
}
}
}
}
}
else
{
lean_object* v_r_846_; 
v_r_846_ = lean_ctor_get(v_impl_732_, 4);
lean_inc(v_r_846_);
if (lean_obj_tag(v_r_846_) == 0)
{
lean_object* v_k_847_; lean_object* v_v_848_; lean_object* v___x_850_; uint8_t v_isShared_851_; uint8_t v_isSharedCheck_859_; 
v_k_847_ = lean_ctor_get(v_impl_732_, 1);
v_v_848_ = lean_ctor_get(v_impl_732_, 2);
v_isSharedCheck_859_ = !lean_is_exclusive(v_impl_732_);
if (v_isSharedCheck_859_ == 0)
{
lean_object* v_unused_860_; lean_object* v_unused_861_; lean_object* v_unused_862_; 
v_unused_860_ = lean_ctor_get(v_impl_732_, 4);
lean_dec(v_unused_860_);
v_unused_861_ = lean_ctor_get(v_impl_732_, 3);
lean_dec(v_unused_861_);
v_unused_862_ = lean_ctor_get(v_impl_732_, 0);
lean_dec(v_unused_862_);
v___x_850_ = v_impl_732_;
v_isShared_851_ = v_isSharedCheck_859_;
goto v_resetjp_849_;
}
else
{
lean_inc(v_v_848_);
lean_inc(v_k_847_);
lean_dec(v_impl_732_);
v___x_850_ = lean_box(0);
v_isShared_851_ = v_isSharedCheck_859_;
goto v_resetjp_849_;
}
v_resetjp_849_:
{
lean_object* v___x_852_; lean_object* v___x_854_; 
v___x_852_ = lean_unsigned_to_nat(3u);
if (v_isShared_851_ == 0)
{
lean_ctor_set(v___x_850_, 4, v_l_817_);
lean_ctor_set(v___x_850_, 2, v_v_585_);
lean_ctor_set(v___x_850_, 1, v_k_584_);
lean_ctor_set(v___x_850_, 0, v___x_733_);
v___x_854_ = v___x_850_;
goto v_reusejp_853_;
}
else
{
lean_object* v_reuseFailAlloc_858_; 
v_reuseFailAlloc_858_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_858_, 0, v___x_733_);
lean_ctor_set(v_reuseFailAlloc_858_, 1, v_k_584_);
lean_ctor_set(v_reuseFailAlloc_858_, 2, v_v_585_);
lean_ctor_set(v_reuseFailAlloc_858_, 3, v_l_817_);
lean_ctor_set(v_reuseFailAlloc_858_, 4, v_l_817_);
v___x_854_ = v_reuseFailAlloc_858_;
goto v_reusejp_853_;
}
v_reusejp_853_:
{
lean_object* v___x_856_; 
if (v_isShared_590_ == 0)
{
lean_ctor_set(v___x_589_, 4, v_r_846_);
lean_ctor_set(v___x_589_, 3, v___x_854_);
lean_ctor_set(v___x_589_, 2, v_v_848_);
lean_ctor_set(v___x_589_, 1, v_k_847_);
lean_ctor_set(v___x_589_, 0, v___x_852_);
v___x_856_ = v___x_589_;
goto v_reusejp_855_;
}
else
{
lean_object* v_reuseFailAlloc_857_; 
v_reuseFailAlloc_857_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_857_, 0, v___x_852_);
lean_ctor_set(v_reuseFailAlloc_857_, 1, v_k_847_);
lean_ctor_set(v_reuseFailAlloc_857_, 2, v_v_848_);
lean_ctor_set(v_reuseFailAlloc_857_, 3, v___x_854_);
lean_ctor_set(v_reuseFailAlloc_857_, 4, v_r_846_);
v___x_856_ = v_reuseFailAlloc_857_;
goto v_reusejp_855_;
}
v_reusejp_855_:
{
return v___x_856_;
}
}
}
}
else
{
lean_object* v___x_863_; lean_object* v___x_865_; 
v___x_863_ = lean_unsigned_to_nat(2u);
if (v_isShared_590_ == 0)
{
lean_ctor_set(v___x_589_, 4, v_impl_732_);
lean_ctor_set(v___x_589_, 3, v_r_846_);
lean_ctor_set(v___x_589_, 0, v___x_863_);
v___x_865_ = v___x_589_;
goto v_reusejp_864_;
}
else
{
lean_object* v_reuseFailAlloc_866_; 
v_reuseFailAlloc_866_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_866_, 0, v___x_863_);
lean_ctor_set(v_reuseFailAlloc_866_, 1, v_k_584_);
lean_ctor_set(v_reuseFailAlloc_866_, 2, v_v_585_);
lean_ctor_set(v_reuseFailAlloc_866_, 3, v_r_846_);
lean_ctor_set(v_reuseFailAlloc_866_, 4, v_impl_732_);
v___x_865_ = v_reuseFailAlloc_866_;
goto v_reusejp_864_;
}
v_reusejp_864_:
{
return v___x_865_;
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
lean_object* v___x_868_; lean_object* v___x_869_; 
v___x_868_ = lean_unsigned_to_nat(1u);
v___x_869_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_869_, 0, v___x_868_);
lean_ctor_set(v___x_869_, 1, v_k_580_);
lean_ctor_set(v___x_869_, 2, v_v_581_);
lean_ctor_set(v___x_869_, 3, v_t_582_);
lean_ctor_set(v___x_869_, 4, v_t_582_);
return v___x_869_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(lean_object* v_m_870_, lean_object* v_a_871_){
_start:
{
lean_object* v_buckets_872_; lean_object* v___x_873_; uint64_t v___x_874_; uint64_t v___x_875_; uint64_t v___x_876_; uint64_t v_fold_877_; uint64_t v___x_878_; uint64_t v___x_879_; uint64_t v___x_880_; size_t v___x_881_; size_t v___x_882_; size_t v___x_883_; size_t v___x_884_; size_t v___x_885_; lean_object* v___x_886_; uint8_t v___x_887_; 
v_buckets_872_ = lean_ctor_get(v_m_870_, 1);
v___x_873_ = lean_array_get_size(v_buckets_872_);
v___x_874_ = l_Lean_instHashableFVarId_hash(v_a_871_);
v___x_875_ = 32ULL;
v___x_876_ = lean_uint64_shift_right(v___x_874_, v___x_875_);
v_fold_877_ = lean_uint64_xor(v___x_874_, v___x_876_);
v___x_878_ = 16ULL;
v___x_879_ = lean_uint64_shift_right(v_fold_877_, v___x_878_);
v___x_880_ = lean_uint64_xor(v_fold_877_, v___x_879_);
v___x_881_ = lean_uint64_to_usize(v___x_880_);
v___x_882_ = lean_usize_of_nat(v___x_873_);
v___x_883_ = ((size_t)1ULL);
v___x_884_ = lean_usize_sub(v___x_882_, v___x_883_);
v___x_885_ = lean_usize_land(v___x_881_, v___x_884_);
v___x_886_ = lean_array_uget_borrowed(v_buckets_872_, v___x_885_);
v___x_887_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__0___redArg(v_a_871_, v___x_886_);
return v___x_887_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg___boxed(lean_object* v_m_888_, lean_object* v_a_889_){
_start:
{
uint8_t v_res_890_; lean_object* v_r_891_; 
v_res_890_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_m_888_, v_a_889_);
lean_dec(v_a_889_);
lean_dec_ref(v_m_888_);
v_r_891_ = lean_box(v_res_890_);
return v_r_891_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue(lean_object* v_ctx_892_, lean_object* v_parents_893_, lean_object* v_child_894_){
_start:
{
lean_object* v_resetTargets_895_; lean_object* v_unconditionalBorrows_896_; lean_object* v_derivedValMap_897_; lean_object* v_varMap_898_; lean_object* v_jpLiveVarMap_899_; lean_object* v_idx_900_; lean_object* v___x_902_; uint8_t v_isShared_903_; uint8_t v_isSharedCheck_923_; 
v_resetTargets_895_ = lean_ctor_get(v_ctx_892_, 0);
v_unconditionalBorrows_896_ = lean_ctor_get(v_ctx_892_, 1);
v_derivedValMap_897_ = lean_ctor_get(v_ctx_892_, 2);
v_varMap_898_ = lean_ctor_get(v_ctx_892_, 3);
v_jpLiveVarMap_899_ = lean_ctor_get(v_ctx_892_, 4);
v_idx_900_ = lean_ctor_get(v_ctx_892_, 5);
v_isSharedCheck_923_ = !lean_is_exclusive(v_ctx_892_);
if (v_isSharedCheck_923_ == 0)
{
v___x_902_ = v_ctx_892_;
v_isShared_903_ = v_isSharedCheck_923_;
goto v_resetjp_901_;
}
else
{
lean_inc(v_idx_900_);
lean_inc(v_jpLiveVarMap_899_);
lean_inc(v_varMap_898_);
lean_inc(v_derivedValMap_897_);
lean_inc(v_unconditionalBorrows_896_);
lean_inc(v_resetTargets_895_);
lean_dec(v_ctx_892_);
v___x_902_ = lean_box(0);
v_isShared_903_ = v_isSharedCheck_923_;
goto v_resetjp_901_;
}
v_resetjp_901_:
{
lean_object* v___x_904_; lean_object* v___x_905_; lean_object* v_derivedValMap_906_; uint8_t v___x_907_; 
v___x_904_ = lean_box(0);
lean_inc_ref(v_parents_893_);
v___x_905_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_905_, 0, v_parents_893_);
lean_ctor_set(v___x_905_, 1, v___x_904_);
lean_inc(v_child_894_);
v_derivedValMap_906_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__1___redArg(v_child_894_, v___x_905_, v_derivedValMap_897_);
v___x_907_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_resetTargets_895_, v_child_894_);
if (v___x_907_ == 0)
{
lean_object* v___x_908_; lean_object* v___x_909_; uint8_t v___x_910_; 
v___x_908_ = lean_unsigned_to_nat(0u);
v___x_909_ = lean_array_get_size(v_parents_893_);
v___x_910_ = lean_nat_dec_lt(v___x_908_, v___x_909_);
if (v___x_910_ == 0)
{
lean_object* v___x_912_; 
lean_dec(v_child_894_);
lean_dec_ref(v_parents_893_);
if (v_isShared_903_ == 0)
{
lean_ctor_set(v___x_902_, 2, v_derivedValMap_906_);
v___x_912_ = v___x_902_;
goto v_reusejp_911_;
}
else
{
lean_object* v_reuseFailAlloc_913_; 
v_reuseFailAlloc_913_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_913_, 0, v_resetTargets_895_);
lean_ctor_set(v_reuseFailAlloc_913_, 1, v_unconditionalBorrows_896_);
lean_ctor_set(v_reuseFailAlloc_913_, 2, v_derivedValMap_906_);
lean_ctor_set(v_reuseFailAlloc_913_, 3, v_varMap_898_);
lean_ctor_set(v_reuseFailAlloc_913_, 4, v_jpLiveVarMap_899_);
lean_ctor_set(v_reuseFailAlloc_913_, 5, v_idx_900_);
v___x_912_ = v_reuseFailAlloc_913_;
goto v_reusejp_911_;
}
v_reusejp_911_:
{
return v___x_912_;
}
}
else
{
size_t v___x_914_; size_t v___x_915_; lean_object* v___x_916_; lean_object* v___x_918_; 
v___x_914_ = ((size_t)0ULL);
v___x_915_ = lean_usize_of_nat(v___x_909_);
v___x_916_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__3(v_child_894_, v_parents_893_, v___x_914_, v___x_915_, v_derivedValMap_906_);
lean_dec_ref(v_parents_893_);
if (v_isShared_903_ == 0)
{
lean_ctor_set(v___x_902_, 2, v___x_916_);
v___x_918_ = v___x_902_;
goto v_reusejp_917_;
}
else
{
lean_object* v_reuseFailAlloc_919_; 
v_reuseFailAlloc_919_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_919_, 0, v_resetTargets_895_);
lean_ctor_set(v_reuseFailAlloc_919_, 1, v_unconditionalBorrows_896_);
lean_ctor_set(v_reuseFailAlloc_919_, 2, v___x_916_);
lean_ctor_set(v_reuseFailAlloc_919_, 3, v_varMap_898_);
lean_ctor_set(v_reuseFailAlloc_919_, 4, v_jpLiveVarMap_899_);
lean_ctor_set(v_reuseFailAlloc_919_, 5, v_idx_900_);
v___x_918_ = v_reuseFailAlloc_919_;
goto v_reusejp_917_;
}
v_reusejp_917_:
{
return v___x_918_;
}
}
}
else
{
lean_object* v___x_921_; 
lean_dec(v_child_894_);
lean_dec_ref(v_parents_893_);
if (v_isShared_903_ == 0)
{
lean_ctor_set(v___x_902_, 2, v_derivedValMap_906_);
v___x_921_ = v___x_902_;
goto v_reusejp_920_;
}
else
{
lean_object* v_reuseFailAlloc_922_; 
v_reuseFailAlloc_922_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_922_, 0, v_resetTargets_895_);
lean_ctor_set(v_reuseFailAlloc_922_, 1, v_unconditionalBorrows_896_);
lean_ctor_set(v_reuseFailAlloc_922_, 2, v_derivedValMap_906_);
lean_ctor_set(v_reuseFailAlloc_922_, 3, v_varMap_898_);
lean_ctor_set(v_reuseFailAlloc_922_, 4, v_jpLiveVarMap_899_);
lean_ctor_set(v_reuseFailAlloc_922_, 5, v_idx_900_);
v___x_921_ = v_reuseFailAlloc_922_;
goto v_reusejp_920_;
}
v_reusejp_920_:
{
return v___x_921_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__1(lean_object* v_00_u03b2_924_, lean_object* v_k_925_, lean_object* v_v_926_, lean_object* v_t_927_, lean_object* v_hl_928_){
_start:
{
lean_object* v___x_929_; 
v___x_929_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__1___redArg(v_k_925_, v_v_926_, v_t_927_);
return v___x_929_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2(lean_object* v_00_u03b2_930_, lean_object* v_m_931_, lean_object* v_a_932_){
_start:
{
uint8_t v___x_933_; 
v___x_933_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_m_931_, v_a_932_);
return v___x_933_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___boxed(lean_object* v_00_u03b2_934_, lean_object* v_m_935_, lean_object* v_a_936_){
_start:
{
uint8_t v_res_937_; lean_object* v_r_938_; 
v_res_937_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2(v_00_u03b2_934_, v_m_935_, v_a_936_);
lean_dec(v_a_936_);
lean_dec_ref(v_m_935_);
v_r_938_ = lean_box(v_res_937_);
return v_r_938_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addUnconditionalBorrow(lean_object* v_ctx_939_, lean_object* v_fvarId_940_){
_start:
{
lean_object* v_resetTargets_941_; lean_object* v_unconditionalBorrows_942_; lean_object* v_derivedValMap_943_; lean_object* v_varMap_944_; lean_object* v_jpLiveVarMap_945_; lean_object* v_idx_946_; lean_object* v___x_948_; uint8_t v_isShared_949_; uint8_t v_isSharedCheck_954_; 
v_resetTargets_941_ = lean_ctor_get(v_ctx_939_, 0);
v_unconditionalBorrows_942_ = lean_ctor_get(v_ctx_939_, 1);
v_derivedValMap_943_ = lean_ctor_get(v_ctx_939_, 2);
v_varMap_944_ = lean_ctor_get(v_ctx_939_, 3);
v_jpLiveVarMap_945_ = lean_ctor_get(v_ctx_939_, 4);
v_idx_946_ = lean_ctor_get(v_ctx_939_, 5);
v_isSharedCheck_954_ = !lean_is_exclusive(v_ctx_939_);
if (v_isSharedCheck_954_ == 0)
{
v___x_948_ = v_ctx_939_;
v_isShared_949_ = v_isSharedCheck_954_;
goto v_resetjp_947_;
}
else
{
lean_inc(v_idx_946_);
lean_inc(v_jpLiveVarMap_945_);
lean_inc(v_varMap_944_);
lean_inc(v_derivedValMap_943_);
lean_inc(v_unconditionalBorrows_942_);
lean_inc(v_resetTargets_941_);
lean_dec(v_ctx_939_);
v___x_948_ = lean_box(0);
v_isShared_949_ = v_isSharedCheck_954_;
goto v_resetjp_947_;
}
v_resetjp_947_:
{
lean_object* v___x_950_; lean_object* v___x_952_; 
v___x_950_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_950_, 0, v_fvarId_940_);
lean_ctor_set(v___x_950_, 1, v_unconditionalBorrows_942_);
if (v_isShared_949_ == 0)
{
lean_ctor_set(v___x_948_, 1, v___x_950_);
v___x_952_ = v___x_948_;
goto v_reusejp_951_;
}
else
{
lean_object* v_reuseFailAlloc_953_; 
v_reuseFailAlloc_953_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_953_, 0, v_resetTargets_941_);
lean_ctor_set(v_reuseFailAlloc_953_, 1, v___x_950_);
lean_ctor_set(v_reuseFailAlloc_953_, 2, v_derivedValMap_943_);
lean_ctor_set(v_reuseFailAlloc_953_, 3, v_varMap_944_);
lean_ctor_set(v_reuseFailAlloc_953_, 4, v_jpLiveVarMap_945_);
lean_ctor_set(v_reuseFailAlloc_953_, 5, v_idx_946_);
v___x_952_ = v_reuseFailAlloc_953_;
goto v_reusejp_951_;
}
v_reusejp_951_:
{
return v___x_952_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__0___redArg(lean_object* v_t_955_, lean_object* v_k_956_){
_start:
{
if (lean_obj_tag(v_t_955_) == 0)
{
lean_object* v_k_957_; lean_object* v_v_958_; lean_object* v_l_959_; lean_object* v_r_960_; uint8_t v___x_961_; 
v_k_957_ = lean_ctor_get(v_t_955_, 1);
v_v_958_ = lean_ctor_get(v_t_955_, 2);
v_l_959_ = lean_ctor_get(v_t_955_, 3);
v_r_960_ = lean_ctor_get(v_t_955_, 4);
v___x_961_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_956_, v_k_957_);
switch(v___x_961_)
{
case 0:
{
v_t_955_ = v_l_959_;
goto _start;
}
case 1:
{
lean_object* v___x_963_; 
lean_inc(v_v_958_);
v___x_963_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_963_, 0, v_v_958_);
return v___x_963_;
}
default: 
{
v_t_955_ = v_r_960_;
goto _start;
}
}
}
else
{
lean_object* v___x_965_; 
v___x_965_ = lean_box(0);
return v___x_965_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__0___redArg___boxed(lean_object* v_t_966_, lean_object* v_k_967_){
_start:
{
lean_object* v_res_968_; 
v_res_968_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__0___redArg(v_t_966_, v_k_967_);
lean_dec(v_k_967_);
lean_dec(v_t_966_);
return v_res_968_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__1(lean_object* v_ctx_969_, lean_object* v_as_970_, size_t v_i_971_, size_t v_stop_972_, lean_object* v_b_973_){
_start:
{
lean_object* v___y_975_; uint8_t v___x_979_; 
v___x_979_ = lean_usize_dec_eq(v_i_971_, v_stop_972_);
if (v___x_979_ == 0)
{
lean_object* v_varMap_980_; lean_object* v___x_981_; lean_object* v___x_982_; 
v_varMap_980_ = lean_ctor_get(v_ctx_969_, 3);
v___x_981_ = lean_array_uget_borrowed(v_as_970_, v_i_971_);
v___x_982_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__0___redArg(v_varMap_980_, v___x_981_);
if (lean_obj_tag(v___x_982_) == 0)
{
v___y_975_ = v_b_973_;
goto v___jp_974_;
}
else
{
lean_object* v_val_983_; uint8_t v_isPossibleRef_984_; 
v_val_983_ = lean_ctor_get(v___x_982_, 0);
lean_inc(v_val_983_);
lean_dec_ref_known(v___x_982_, 1);
v_isPossibleRef_984_ = lean_ctor_get_uint8(v_val_983_, sizeof(void*)*2);
lean_dec(v_val_983_);
if (v_isPossibleRef_984_ == 0)
{
v___y_975_ = v_b_973_;
goto v___jp_974_;
}
else
{
lean_object* v___x_985_; 
lean_inc(v___x_981_);
v___x_985_ = lean_array_push(v_b_973_, v___x_981_);
v___y_975_ = v___x_985_;
goto v___jp_974_;
}
}
}
else
{
return v_b_973_;
}
v___jp_974_:
{
size_t v___x_976_; size_t v___x_977_; 
v___x_976_ = ((size_t)1ULL);
v___x_977_ = lean_usize_add(v_i_971_, v___x_976_);
v_i_971_ = v___x_977_;
v_b_973_ = v___y_975_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__1___boxed(lean_object* v_ctx_986_, lean_object* v_as_987_, lean_object* v_i_988_, lean_object* v_stop_989_, lean_object* v_b_990_){
_start:
{
size_t v_i_boxed_991_; size_t v_stop_boxed_992_; lean_object* v_res_993_; 
v_i_boxed_991_ = lean_unbox_usize(v_i_988_);
lean_dec(v_i_988_);
v_stop_boxed_992_ = lean_unbox_usize(v_stop_989_);
lean_dec(v_stop_989_);
v_res_993_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__1(v_ctx_986_, v_as_987_, v_i_boxed_991_, v_stop_boxed_992_, v_b_990_);
lean_dec_ref(v_as_987_);
lean_dec_ref(v_ctx_986_);
return v_res_993_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue(lean_object* v_ctx_996_, lean_object* v_parents_997_, lean_object* v_decl_998_){
_start:
{
lean_object* v_fvarId_999_; lean_object* v_type_1000_; uint8_t v___x_1001_; 
v_fvarId_999_ = lean_ctor_get(v_decl_998_, 0);
lean_inc(v_fvarId_999_);
v_type_1000_ = lean_ctor_get(v_decl_998_, 2);
lean_inc_ref(v_type_1000_);
lean_dec_ref(v_decl_998_);
v___x_1001_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isPossibleRef(v_type_1000_);
lean_dec_ref(v_type_1000_);
if (v___x_1001_ == 0)
{
lean_dec(v_fvarId_999_);
return v_ctx_996_;
}
else
{
lean_object* v___x_1002_; lean_object* v___x_1003_; lean_object* v___x_1004_; uint8_t v___x_1005_; 
v___x_1002_ = lean_unsigned_to_nat(0u);
v___x_1003_ = lean_array_get_size(v_parents_997_);
v___x_1004_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue___closed__0));
v___x_1005_ = lean_nat_dec_lt(v___x_1002_, v___x_1003_);
if (v___x_1005_ == 0)
{
lean_object* v___x_1006_; 
v___x_1006_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue(v_ctx_996_, v___x_1004_, v_fvarId_999_);
return v___x_1006_;
}
else
{
size_t v___x_1007_; size_t v___x_1008_; lean_object* v___x_1009_; lean_object* v___x_1010_; 
v___x_1007_ = ((size_t)0ULL);
v___x_1008_ = lean_usize_of_nat(v___x_1003_);
v___x_1009_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__1(v_ctx_996_, v_parents_997_, v___x_1007_, v___x_1008_, v___x_1004_);
v___x_1010_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue(v_ctx_996_, v___x_1009_, v_fvarId_999_);
return v___x_1010_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue___boxed(lean_object* v_ctx_1011_, lean_object* v_parents_1012_, lean_object* v_decl_1013_){
_start:
{
lean_object* v_res_1014_; 
v_res_1014_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue(v_ctx_1011_, v_parents_1012_, v_decl_1013_);
lean_dec_ref(v_parents_1012_);
return v_res_1014_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__0(lean_object* v_00_u03b4_1015_, lean_object* v_t_1016_, lean_object* v_k_1017_){
_start:
{
lean_object* v___x_1018_; 
v___x_1018_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__0___redArg(v_t_1016_, v_k_1017_);
return v___x_1018_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__0___boxed(lean_object* v_00_u03b4_1019_, lean_object* v_t_1020_, lean_object* v_k_1021_){
_start:
{
lean_object* v_res_1022_; 
v_res_1022_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__0(v_00_u03b4_1019_, v_t_1020_, v_k_1021_);
lean_dec(v_k_1021_);
lean_dec(v_t_1020_);
return v_res_1022_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl_spec__0_spec__0(lean_object* v_as_1023_, size_t v_i_1024_, size_t v_stop_1025_, lean_object* v_b_1026_){
_start:
{
lean_object* v___y_1028_; uint8_t v___x_1032_; 
v___x_1032_ = lean_usize_dec_eq(v_i_1024_, v_stop_1025_);
if (v___x_1032_ == 0)
{
lean_object* v___x_1033_; 
v___x_1033_ = lean_array_uget_borrowed(v_as_1023_, v_i_1024_);
if (lean_obj_tag(v___x_1033_) == 0)
{
v___y_1028_ = v_b_1026_;
goto v___jp_1027_;
}
else
{
lean_object* v_fvarId_1034_; lean_object* v___x_1035_; 
v_fvarId_1034_ = lean_ctor_get(v___x_1033_, 0);
lean_inc(v_fvarId_1034_);
v___x_1035_ = lean_array_push(v_b_1026_, v_fvarId_1034_);
v___y_1028_ = v___x_1035_;
goto v___jp_1027_;
}
}
else
{
return v_b_1026_;
}
v___jp_1027_:
{
size_t v___x_1029_; size_t v___x_1030_; 
v___x_1029_ = ((size_t)1ULL);
v___x_1030_ = lean_usize_add(v_i_1024_, v___x_1029_);
v_i_1024_ = v___x_1030_;
v_b_1026_ = v___y_1028_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl_spec__0_spec__0___boxed(lean_object* v_as_1036_, lean_object* v_i_1037_, lean_object* v_stop_1038_, lean_object* v_b_1039_){
_start:
{
size_t v_i_boxed_1040_; size_t v_stop_boxed_1041_; lean_object* v_res_1042_; 
v_i_boxed_1040_ = lean_unbox_usize(v_i_1037_);
lean_dec(v_i_1037_);
v_stop_boxed_1041_ = lean_unbox_usize(v_stop_1038_);
lean_dec(v_stop_1038_);
v_res_1042_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl_spec__0_spec__0(v_as_1036_, v_i_boxed_1040_, v_stop_boxed_1041_, v_b_1039_);
lean_dec_ref(v_as_1036_);
return v_res_1042_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl_spec__0(lean_object* v_as_1043_, lean_object* v_start_1044_, lean_object* v_stop_1045_){
_start:
{
lean_object* v___x_1046_; uint8_t v___x_1047_; 
v___x_1046_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue___closed__0));
v___x_1047_ = lean_nat_dec_lt(v_start_1044_, v_stop_1045_);
if (v___x_1047_ == 0)
{
return v___x_1046_;
}
else
{
lean_object* v___x_1048_; uint8_t v___x_1049_; 
v___x_1048_ = lean_array_get_size(v_as_1043_);
v___x_1049_ = lean_nat_dec_le(v_stop_1045_, v___x_1048_);
if (v___x_1049_ == 0)
{
uint8_t v___x_1050_; 
v___x_1050_ = lean_nat_dec_lt(v_start_1044_, v___x_1048_);
if (v___x_1050_ == 0)
{
return v___x_1046_;
}
else
{
size_t v___x_1051_; size_t v___x_1052_; lean_object* v___x_1053_; 
v___x_1051_ = lean_usize_of_nat(v_start_1044_);
v___x_1052_ = lean_usize_of_nat(v___x_1048_);
v___x_1053_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl_spec__0_spec__0(v_as_1043_, v___x_1051_, v___x_1052_, v___x_1046_);
return v___x_1053_;
}
}
else
{
size_t v___x_1054_; size_t v___x_1055_; lean_object* v___x_1056_; 
v___x_1054_ = lean_usize_of_nat(v_start_1044_);
v___x_1055_ = lean_usize_of_nat(v_stop_1045_);
v___x_1056_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl_spec__0_spec__0(v_as_1043_, v___x_1054_, v___x_1055_, v___x_1046_);
return v___x_1056_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl_spec__0___boxed(lean_object* v_as_1057_, lean_object* v_start_1058_, lean_object* v_stop_1059_){
_start:
{
lean_object* v_res_1060_; 
v_res_1060_ = l_Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl_spec__0(v_as_1057_, v_start_1058_, v_stop_1059_);
lean_dec(v_stop_1059_);
lean_dec(v_start_1058_);
lean_dec_ref(v_as_1057_);
return v_res_1060_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl(lean_object* v_ctx_1065_, lean_object* v_decl_1066_){
_start:
{
lean_object* v_args_1068_; lean_object* v_fvarId_1079_; lean_object* v_value_1080_; 
v_fvarId_1079_ = lean_ctor_get(v_decl_1066_, 0);
v_value_1080_ = lean_ctor_get(v_decl_1066_, 3);
switch(lean_obj_tag(v_value_1080_))
{
case 5:
{
lean_object* v___x_1085_; lean_object* v___x_1086_; 
v___x_1085_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue___closed__0));
v___x_1086_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue(v_ctx_1065_, v___x_1085_, v_decl_1066_);
return v___x_1086_;
}
case 6:
{
lean_object* v_var_1087_; lean_object* v___x_1088_; lean_object* v___x_1089_; lean_object* v___x_1090_; lean_object* v___x_1091_; 
v_var_1087_ = lean_ctor_get(v_value_1080_, 1);
v___x_1088_ = lean_unsigned_to_nat(1u);
v___x_1089_ = lean_mk_empty_array_with_capacity(v___x_1088_);
lean_inc(v_var_1087_);
v___x_1090_ = lean_array_push(v___x_1089_, v_var_1087_);
v___x_1091_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue(v_ctx_1065_, v___x_1090_, v_decl_1066_);
lean_dec_ref(v___x_1090_);
return v___x_1091_;
}
case 9:
{
lean_object* v_fn_1092_; 
v_fn_1092_ = lean_ctor_get(v_value_1080_, 0);
if (lean_obj_tag(v_fn_1092_) == 1)
{
lean_object* v_pre_1093_; 
v_pre_1093_ = lean_ctor_get(v_fn_1092_, 0);
if (lean_obj_tag(v_pre_1093_) == 1)
{
lean_object* v_pre_1094_; 
v_pre_1094_ = lean_ctor_get(v_pre_1093_, 0);
if (lean_obj_tag(v_pre_1094_) == 0)
{
lean_object* v_args_1095_; lean_object* v_str_1096_; lean_object* v_str_1097_; lean_object* v___x_1098_; uint8_t v___x_1099_; 
v_args_1095_ = lean_ctor_get(v_value_1080_, 1);
v_str_1096_ = lean_ctor_get(v_fn_1092_, 1);
v_str_1097_ = lean_ctor_get(v_pre_1093_, 1);
v___x_1098_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl___closed__0));
v___x_1099_ = lean_string_dec_eq(v_str_1097_, v___x_1098_);
if (v___x_1099_ == 0)
{
lean_object* v___x_1100_; lean_object* v___x_1101_; uint8_t v___x_1102_; 
v___x_1100_ = lean_array_get_size(v_args_1095_);
v___x_1101_ = lean_unsigned_to_nat(0u);
v___x_1102_ = lean_nat_dec_eq(v___x_1100_, v___x_1101_);
if (v___x_1102_ == 0)
{
goto v___jp_1076_;
}
else
{
lean_inc(v_fvarId_1079_);
goto v___jp_1081_;
}
}
else
{
lean_object* v___x_1103_; uint8_t v___x_1104_; 
v___x_1103_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl___closed__1));
v___x_1104_ = lean_string_dec_eq(v_str_1096_, v___x_1103_);
if (v___x_1104_ == 0)
{
lean_object* v___x_1105_; uint8_t v___x_1106_; 
v___x_1105_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl___closed__2));
v___x_1106_ = lean_string_dec_eq(v_str_1096_, v___x_1105_);
if (v___x_1106_ == 0)
{
lean_object* v___x_1107_; uint8_t v___x_1108_; 
v___x_1107_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl___closed__3));
v___x_1108_ = lean_string_dec_eq(v_str_1096_, v___x_1107_);
if (v___x_1108_ == 0)
{
lean_object* v___x_1109_; lean_object* v___x_1110_; uint8_t v___x_1111_; 
v___x_1109_ = lean_array_get_size(v_args_1095_);
v___x_1110_ = lean_unsigned_to_nat(0u);
v___x_1111_ = lean_nat_dec_eq(v___x_1109_, v___x_1110_);
if (v___x_1111_ == 0)
{
goto v___jp_1076_;
}
else
{
lean_inc(v_fvarId_1079_);
goto v___jp_1081_;
}
}
else
{
lean_inc_ref(v_args_1095_);
v_args_1068_ = v_args_1095_;
goto v___jp_1067_;
}
}
else
{
lean_object* v___x_1112_; lean_object* v___x_1113_; lean_object* v___x_1114_; lean_object* v___x_1115_; lean_object* v___x_1116_; lean_object* v___x_1117_; lean_object* v___x_1118_; lean_object* v___x_1119_; lean_object* v___x_1120_; lean_object* v___x_1121_; lean_object* v_parents_1122_; lean_object* v___x_1123_; 
v___x_1112_ = lean_box(0);
v___x_1113_ = lean_unsigned_to_nat(1u);
v___x_1114_ = lean_array_get_borrowed(v___x_1112_, v_args_1095_, v___x_1113_);
v___x_1115_ = lean_unsigned_to_nat(2u);
v___x_1116_ = lean_array_get_borrowed(v___x_1112_, v_args_1095_, v___x_1115_);
v___x_1117_ = lean_mk_empty_array_with_capacity(v___x_1115_);
lean_inc(v___x_1114_);
v___x_1118_ = lean_array_push(v___x_1117_, v___x_1114_);
lean_inc(v___x_1116_);
v___x_1119_ = lean_array_push(v___x_1118_, v___x_1116_);
v___x_1120_ = lean_unsigned_to_nat(0u);
v___x_1121_ = lean_array_get_size(v___x_1119_);
v_parents_1122_ = l_Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl_spec__0(v___x_1119_, v___x_1120_, v___x_1121_);
lean_dec_ref(v___x_1119_);
v___x_1123_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue(v_ctx_1065_, v_parents_1122_, v_decl_1066_);
lean_dec_ref(v_parents_1122_);
return v___x_1123_;
}
}
else
{
lean_inc_ref(v_args_1095_);
v_args_1068_ = v_args_1095_;
goto v___jp_1067_;
}
}
}
else
{
lean_object* v_args_1124_; lean_object* v___x_1125_; lean_object* v___x_1126_; uint8_t v___x_1127_; 
v_args_1124_ = lean_ctor_get(v_value_1080_, 1);
v___x_1125_ = lean_array_get_size(v_args_1124_);
v___x_1126_ = lean_unsigned_to_nat(0u);
v___x_1127_ = lean_nat_dec_eq(v___x_1125_, v___x_1126_);
if (v___x_1127_ == 0)
{
goto v___jp_1076_;
}
else
{
lean_inc(v_fvarId_1079_);
goto v___jp_1081_;
}
}
}
else
{
lean_object* v_args_1128_; lean_object* v___x_1129_; lean_object* v___x_1130_; uint8_t v___x_1131_; 
v_args_1128_ = lean_ctor_get(v_value_1080_, 1);
v___x_1129_ = lean_array_get_size(v_args_1128_);
v___x_1130_ = lean_unsigned_to_nat(0u);
v___x_1131_ = lean_nat_dec_eq(v___x_1129_, v___x_1130_);
if (v___x_1131_ == 0)
{
goto v___jp_1076_;
}
else
{
lean_inc(v_fvarId_1079_);
goto v___jp_1081_;
}
}
}
else
{
lean_object* v_args_1132_; lean_object* v___x_1133_; lean_object* v___x_1134_; uint8_t v___x_1135_; 
v_args_1132_ = lean_ctor_get(v_value_1080_, 1);
v___x_1133_ = lean_array_get_size(v_args_1132_);
v___x_1134_ = lean_unsigned_to_nat(0u);
v___x_1135_ = lean_nat_dec_eq(v___x_1133_, v___x_1134_);
if (v___x_1135_ == 0)
{
goto v___jp_1076_;
}
else
{
lean_inc(v_fvarId_1079_);
goto v___jp_1081_;
}
}
}
case 12:
{
lean_object* v___x_1136_; lean_object* v___x_1137_; 
v___x_1136_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue___closed__0));
v___x_1137_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue(v_ctx_1065_, v___x_1136_, v_decl_1066_);
return v___x_1137_;
}
default: 
{
lean_dec_ref(v_decl_1066_);
return v_ctx_1065_;
}
}
v___jp_1067_:
{
lean_object* v___x_1069_; lean_object* v___x_1070_; lean_object* v___x_1071_; 
v___x_1069_ = lean_box(0);
v___x_1070_ = lean_unsigned_to_nat(1u);
v___x_1071_ = lean_array_get(v___x_1069_, v_args_1068_, v___x_1070_);
lean_dec_ref(v_args_1068_);
if (lean_obj_tag(v___x_1071_) == 1)
{
lean_object* v_fvarId_1072_; lean_object* v___x_1073_; lean_object* v___x_1074_; lean_object* v___x_1075_; 
v_fvarId_1072_ = lean_ctor_get(v___x_1071_, 0);
lean_inc(v_fvarId_1072_);
lean_dec_ref_known(v___x_1071_, 1);
v___x_1073_ = lean_mk_empty_array_with_capacity(v___x_1070_);
v___x_1074_ = lean_array_push(v___x_1073_, v_fvarId_1072_);
v___x_1075_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue(v_ctx_1065_, v___x_1074_, v_decl_1066_);
lean_dec_ref(v___x_1074_);
return v___x_1075_;
}
else
{
lean_dec(v___x_1071_);
lean_dec_ref(v_decl_1066_);
return v_ctx_1065_;
}
}
v___jp_1076_:
{
lean_object* v___x_1077_; lean_object* v___x_1078_; 
v___x_1077_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue___closed__0));
v___x_1078_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue(v_ctx_1065_, v___x_1077_, v_decl_1066_);
return v___x_1078_;
}
v___jp_1081_:
{
lean_object* v___x_1082_; lean_object* v___x_1083_; lean_object* v___x_1084_; 
v___x_1082_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue___closed__0));
v___x_1083_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue(v_ctx_1065_, v___x_1082_, v_decl_1066_);
v___x_1084_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addUnconditionalBorrow(v___x_1083_, v_fvarId_1079_);
return v___x_1084_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withParams___redArg___lam__0(lean_object* v_x1_1138_, lean_object* v_x2_1139_){
_start:
{
lean_object* v_resetTargets_1140_; lean_object* v_unconditionalBorrows_1141_; lean_object* v_derivedValMap_1142_; lean_object* v_varMap_1143_; lean_object* v_jpLiveVarMap_1144_; lean_object* v_idx_1145_; lean_object* v___x_1147_; uint8_t v_isShared_1148_; uint8_t v_isSharedCheck_1166_; 
v_resetTargets_1140_ = lean_ctor_get(v_x1_1138_, 0);
v_unconditionalBorrows_1141_ = lean_ctor_get(v_x1_1138_, 1);
v_derivedValMap_1142_ = lean_ctor_get(v_x1_1138_, 2);
v_varMap_1143_ = lean_ctor_get(v_x1_1138_, 3);
v_jpLiveVarMap_1144_ = lean_ctor_get(v_x1_1138_, 4);
v_idx_1145_ = lean_ctor_get(v_x1_1138_, 5);
v_isSharedCheck_1166_ = !lean_is_exclusive(v_x1_1138_);
if (v_isSharedCheck_1166_ == 0)
{
v___x_1147_ = v_x1_1138_;
v_isShared_1148_ = v_isSharedCheck_1166_;
goto v_resetjp_1146_;
}
else
{
lean_inc(v_idx_1145_);
lean_inc(v_jpLiveVarMap_1144_);
lean_inc(v_varMap_1143_);
lean_inc(v_derivedValMap_1142_);
lean_inc(v_unconditionalBorrows_1141_);
lean_inc(v_resetTargets_1140_);
lean_dec(v_x1_1138_);
v___x_1147_ = lean_box(0);
v_isShared_1148_ = v_isSharedCheck_1166_;
goto v_resetjp_1146_;
}
v_resetjp_1146_:
{
lean_object* v_fvarId_1149_; lean_object* v_type_1150_; uint8_t v_borrow_1151_; uint8_t v___x_1152_; uint8_t v___x_1153_; uint8_t v___x_1154_; lean_object* v___x_1155_; lean_object* v___x_1156_; lean_object* v_varMap_1157_; lean_object* v___x_1158_; lean_object* v___x_1159_; lean_object* v_ctx_1161_; 
v_fvarId_1149_ = lean_ctor_get(v_x2_1139_, 0);
lean_inc_n(v_fvarId_1149_, 2);
v_type_1150_ = lean_ctor_get(v_x2_1139_, 2);
lean_inc_ref(v_type_1150_);
v_borrow_1151_ = lean_ctor_get_uint8(v_x2_1139_, sizeof(void*)*3);
lean_dec_ref(v_x2_1139_);
v___x_1152_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isPossibleRef(v_type_1150_);
v___x_1153_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isDefiniteRef(v_type_1150_);
lean_dec_ref(v_type_1150_);
v___x_1154_ = 0;
v___x_1155_ = lean_box(0);
lean_inc(v_idx_1145_);
v___x_1156_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v___x_1156_, 0, v_idx_1145_);
lean_ctor_set(v___x_1156_, 1, v___x_1155_);
lean_ctor_set_uint8(v___x_1156_, sizeof(void*)*2, v___x_1152_);
lean_ctor_set_uint8(v___x_1156_, sizeof(void*)*2 + 1, v___x_1153_);
lean_ctor_set_uint8(v___x_1156_, sizeof(void*)*2 + 2, v___x_1154_);
v_varMap_1157_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_fvarId_1149_, v___x_1156_, v_varMap_1143_);
v___x_1158_ = lean_unsigned_to_nat(1u);
v___x_1159_ = lean_nat_add(v_idx_1145_, v___x_1158_);
lean_dec(v_idx_1145_);
if (v_isShared_1148_ == 0)
{
lean_ctor_set(v___x_1147_, 5, v___x_1159_);
lean_ctor_set(v___x_1147_, 3, v_varMap_1157_);
v_ctx_1161_ = v___x_1147_;
goto v_reusejp_1160_;
}
else
{
lean_object* v_reuseFailAlloc_1165_; 
v_reuseFailAlloc_1165_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1165_, 0, v_resetTargets_1140_);
lean_ctor_set(v_reuseFailAlloc_1165_, 1, v_unconditionalBorrows_1141_);
lean_ctor_set(v_reuseFailAlloc_1165_, 2, v_derivedValMap_1142_);
lean_ctor_set(v_reuseFailAlloc_1165_, 3, v_varMap_1157_);
lean_ctor_set(v_reuseFailAlloc_1165_, 4, v_jpLiveVarMap_1144_);
lean_ctor_set(v_reuseFailAlloc_1165_, 5, v___x_1159_);
v_ctx_1161_ = v_reuseFailAlloc_1165_;
goto v_reusejp_1160_;
}
v_reusejp_1160_:
{
lean_object* v___x_1162_; lean_object* v_ctx_1163_; 
v___x_1162_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue___closed__0));
lean_inc(v_fvarId_1149_);
v_ctx_1163_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue(v_ctx_1161_, v___x_1162_, v_fvarId_1149_);
if (v_borrow_1151_ == 0)
{
lean_dec(v_fvarId_1149_);
return v_ctx_1163_;
}
else
{
if (v___x_1152_ == 0)
{
lean_dec(v_fvarId_1149_);
return v_ctx_1163_;
}
else
{
lean_object* v___x_1164_; 
v___x_1164_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addUnconditionalBorrow(v_ctx_1163_, v_fvarId_1149_);
return v___x_1164_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withParams___redArg(lean_object* v_ps_1168_, lean_object* v_x_1169_, lean_object* v_a_1170_, lean_object* v_a_1171_, lean_object* v_a_1172_, lean_object* v_a_1173_, lean_object* v_a_1174_, lean_object* v_a_1175_){
_start:
{
lean_object* v___x_1177_; lean_object* v___x_1178_; lean_object* v___x_1179_; uint8_t v___x_1180_; 
v___x_1177_ = lean_unsigned_to_nat(0u);
v___x_1178_ = lean_array_get_size(v_ps_1168_);
v___x_1179_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__9));
v___x_1180_ = lean_nat_dec_lt(v___x_1177_, v___x_1178_);
if (v___x_1180_ == 0)
{
lean_object* v___x_1181_; 
lean_dec_ref(v_ps_1168_);
lean_inc(v_a_1175_);
lean_inc_ref(v_a_1174_);
lean_inc(v_a_1173_);
lean_inc_ref(v_a_1172_);
lean_inc(v_a_1171_);
lean_inc_ref(v_a_1170_);
v___x_1181_ = lean_apply_7(v_x_1169_, v_a_1170_, v_a_1171_, v_a_1172_, v_a_1173_, v_a_1174_, v_a_1175_, lean_box(0));
return v___x_1181_;
}
else
{
lean_object* v___f_1182_; size_t v___x_1183_; size_t v___x_1184_; lean_object* v___x_1185_; lean_object* v___x_1186_; 
v___f_1182_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withParams___redArg___closed__0));
v___x_1183_ = ((size_t)0ULL);
v___x_1184_ = lean_usize_of_nat(v___x_1178_);
lean_inc_ref(v_a_1170_);
v___x_1185_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_1179_, v___f_1182_, v_ps_1168_, v___x_1183_, v___x_1184_, v_a_1170_);
lean_inc(v_a_1175_);
lean_inc_ref(v_a_1174_);
lean_inc(v_a_1173_);
lean_inc_ref(v_a_1172_);
lean_inc(v_a_1171_);
v___x_1186_ = lean_apply_7(v_x_1169_, v___x_1185_, v_a_1171_, v_a_1172_, v_a_1173_, v_a_1174_, v_a_1175_, lean_box(0));
return v___x_1186_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withParams___redArg___boxed(lean_object* v_ps_1187_, lean_object* v_x_1188_, lean_object* v_a_1189_, lean_object* v_a_1190_, lean_object* v_a_1191_, lean_object* v_a_1192_, lean_object* v_a_1193_, lean_object* v_a_1194_, lean_object* v_a_1195_){
_start:
{
lean_object* v_res_1196_; 
v_res_1196_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withParams___redArg(v_ps_1187_, v_x_1188_, v_a_1189_, v_a_1190_, v_a_1191_, v_a_1192_, v_a_1193_, v_a_1194_);
lean_dec(v_a_1194_);
lean_dec_ref(v_a_1193_);
lean_dec(v_a_1192_);
lean_dec_ref(v_a_1191_);
lean_dec(v_a_1190_);
lean_dec_ref(v_a_1189_);
return v_res_1196_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withParams(lean_object* v_00_u03b1_1197_, lean_object* v_ps_1198_, lean_object* v_x_1199_, lean_object* v_a_1200_, lean_object* v_a_1201_, lean_object* v_a_1202_, lean_object* v_a_1203_, lean_object* v_a_1204_, lean_object* v_a_1205_){
_start:
{
lean_object* v___x_1207_; lean_object* v___x_1208_; lean_object* v___x_1209_; uint8_t v___x_1210_; 
v___x_1207_ = lean_unsigned_to_nat(0u);
v___x_1208_ = lean_array_get_size(v_ps_1198_);
v___x_1209_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__9));
v___x_1210_ = lean_nat_dec_lt(v___x_1207_, v___x_1208_);
if (v___x_1210_ == 0)
{
lean_object* v___x_1211_; 
lean_dec_ref(v_ps_1198_);
lean_inc(v_a_1205_);
lean_inc_ref(v_a_1204_);
lean_inc(v_a_1203_);
lean_inc_ref(v_a_1202_);
lean_inc(v_a_1201_);
lean_inc_ref(v_a_1200_);
v___x_1211_ = lean_apply_7(v_x_1199_, v_a_1200_, v_a_1201_, v_a_1202_, v_a_1203_, v_a_1204_, v_a_1205_, lean_box(0));
return v___x_1211_;
}
else
{
lean_object* v___f_1212_; size_t v___x_1213_; size_t v___x_1214_; lean_object* v___x_1215_; lean_object* v___x_1216_; 
v___f_1212_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withParams___redArg___closed__0));
v___x_1213_ = ((size_t)0ULL);
v___x_1214_ = lean_usize_of_nat(v___x_1208_);
lean_inc_ref(v_a_1200_);
v___x_1215_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_1209_, v___f_1212_, v_ps_1198_, v___x_1213_, v___x_1214_, v_a_1200_);
lean_inc(v_a_1205_);
lean_inc_ref(v_a_1204_);
lean_inc(v_a_1203_);
lean_inc_ref(v_a_1202_);
lean_inc(v_a_1201_);
v___x_1216_ = lean_apply_7(v_x_1199_, v___x_1215_, v_a_1201_, v_a_1202_, v_a_1203_, v_a_1204_, v_a_1205_, lean_box(0));
return v___x_1216_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withParams___boxed(lean_object* v_00_u03b1_1217_, lean_object* v_ps_1218_, lean_object* v_x_1219_, lean_object* v_a_1220_, lean_object* v_a_1221_, lean_object* v_a_1222_, lean_object* v_a_1223_, lean_object* v_a_1224_, lean_object* v_a_1225_, lean_object* v_a_1226_){
_start:
{
lean_object* v_res_1227_; 
v_res_1227_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withParams(v_00_u03b1_1217_, v_ps_1218_, v_x_1219_, v_a_1220_, v_a_1221_, v_a_1222_, v_a_1223_, v_a_1224_, v_a_1225_);
lean_dec(v_a_1225_);
lean_dec_ref(v_a_1224_);
lean_dec(v_a_1223_);
lean_dec_ref(v_a_1222_);
lean_dec(v_a_1221_);
lean_dec_ref(v_a_1220_);
return v_res_1227_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withLetDecl___redArg(lean_object* v_decl_1228_, lean_object* v_x_1229_, lean_object* v_a_1230_, lean_object* v_a_1231_, lean_object* v_a_1232_, lean_object* v_a_1233_, lean_object* v_a_1234_, lean_object* v_a_1235_){
_start:
{
lean_object* v_fvarId_1237_; lean_object* v_type_1238_; lean_object* v_value_1239_; lean_object* v___y_1241_; 
v_fvarId_1237_ = lean_ctor_get(v_decl_1228_, 0);
v_type_1238_ = lean_ctor_get(v_decl_1228_, 2);
v_value_1239_ = lean_ctor_get(v_decl_1228_, 3);
if (lean_obj_tag(v_value_1239_) == 5)
{
lean_object* v_i_1258_; lean_object* v___x_1259_; 
v_i_1258_ = lean_ctor_get(v_value_1239_, 0);
lean_inc_ref(v_i_1258_);
v___x_1259_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1259_, 0, v_i_1258_);
v___y_1241_ = v___x_1259_;
goto v___jp_1240_;
}
else
{
lean_object* v___x_1260_; 
v___x_1260_ = lean_box(0);
v___y_1241_ = v___x_1260_;
goto v___jp_1240_;
}
v___jp_1240_:
{
lean_object* v_resetTargets_1242_; lean_object* v_unconditionalBorrows_1243_; lean_object* v_derivedValMap_1244_; lean_object* v_varMap_1245_; lean_object* v_jpLiveVarMap_1246_; lean_object* v_idx_1247_; uint8_t v___x_1248_; uint8_t v___x_1249_; uint8_t v___x_1250_; lean_object* v_varInfo_1251_; lean_object* v___x_1252_; lean_object* v___x_1253_; lean_object* v___x_1254_; lean_object* v_ctx_1255_; lean_object* v___x_1256_; lean_object* v___x_1257_; 
v_resetTargets_1242_ = lean_ctor_get(v_a_1230_, 0);
v_unconditionalBorrows_1243_ = lean_ctor_get(v_a_1230_, 1);
v_derivedValMap_1244_ = lean_ctor_get(v_a_1230_, 2);
v_varMap_1245_ = lean_ctor_get(v_a_1230_, 3);
v_jpLiveVarMap_1246_ = lean_ctor_get(v_a_1230_, 4);
v_idx_1247_ = lean_ctor_get(v_a_1230_, 5);
v___x_1248_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isPossibleRef(v_type_1238_);
v___x_1249_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isDefiniteRef(v_type_1238_);
v___x_1250_ = l_Lean_Compiler_LCNF_LetValue_isPersistent(v_value_1239_);
lean_inc(v_idx_1247_);
v_varInfo_1251_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v_varInfo_1251_, 0, v_idx_1247_);
lean_ctor_set(v_varInfo_1251_, 1, v___y_1241_);
lean_ctor_set_uint8(v_varInfo_1251_, sizeof(void*)*2, v___x_1248_);
lean_ctor_set_uint8(v_varInfo_1251_, sizeof(void*)*2 + 1, v___x_1249_);
lean_ctor_set_uint8(v_varInfo_1251_, sizeof(void*)*2 + 2, v___x_1250_);
lean_inc(v_varMap_1245_);
lean_inc(v_fvarId_1237_);
v___x_1252_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_fvarId_1237_, v_varInfo_1251_, v_varMap_1245_);
v___x_1253_ = lean_unsigned_to_nat(1u);
v___x_1254_ = lean_nat_add(v_idx_1247_, v___x_1253_);
lean_inc(v_jpLiveVarMap_1246_);
lean_inc(v_derivedValMap_1244_);
lean_inc(v_unconditionalBorrows_1243_);
lean_inc_ref(v_resetTargets_1242_);
v_ctx_1255_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_ctx_1255_, 0, v_resetTargets_1242_);
lean_ctor_set(v_ctx_1255_, 1, v_unconditionalBorrows_1243_);
lean_ctor_set(v_ctx_1255_, 2, v_derivedValMap_1244_);
lean_ctor_set(v_ctx_1255_, 3, v___x_1252_);
lean_ctor_set(v_ctx_1255_, 4, v_jpLiveVarMap_1246_);
lean_ctor_set(v_ctx_1255_, 5, v___x_1254_);
v___x_1256_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl(v_ctx_1255_, v_decl_1228_);
lean_inc(v_a_1235_);
lean_inc_ref(v_a_1234_);
lean_inc(v_a_1233_);
lean_inc_ref(v_a_1232_);
lean_inc(v_a_1231_);
v___x_1257_ = lean_apply_7(v_x_1229_, v___x_1256_, v_a_1231_, v_a_1232_, v_a_1233_, v_a_1234_, v_a_1235_, lean_box(0));
return v___x_1257_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withLetDecl___redArg___boxed(lean_object* v_decl_1261_, lean_object* v_x_1262_, lean_object* v_a_1263_, lean_object* v_a_1264_, lean_object* v_a_1265_, lean_object* v_a_1266_, lean_object* v_a_1267_, lean_object* v_a_1268_, lean_object* v_a_1269_){
_start:
{
lean_object* v_res_1270_; 
v_res_1270_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withLetDecl___redArg(v_decl_1261_, v_x_1262_, v_a_1263_, v_a_1264_, v_a_1265_, v_a_1266_, v_a_1267_, v_a_1268_);
lean_dec(v_a_1268_);
lean_dec_ref(v_a_1267_);
lean_dec(v_a_1266_);
lean_dec_ref(v_a_1265_);
lean_dec(v_a_1264_);
lean_dec_ref(v_a_1263_);
return v_res_1270_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withLetDecl(lean_object* v_00_u03b1_1271_, lean_object* v_decl_1272_, lean_object* v_x_1273_, lean_object* v_a_1274_, lean_object* v_a_1275_, lean_object* v_a_1276_, lean_object* v_a_1277_, lean_object* v_a_1278_, lean_object* v_a_1279_){
_start:
{
lean_object* v_fvarId_1281_; lean_object* v_type_1282_; lean_object* v_value_1283_; lean_object* v___y_1285_; 
v_fvarId_1281_ = lean_ctor_get(v_decl_1272_, 0);
v_type_1282_ = lean_ctor_get(v_decl_1272_, 2);
v_value_1283_ = lean_ctor_get(v_decl_1272_, 3);
if (lean_obj_tag(v_value_1283_) == 5)
{
lean_object* v_i_1302_; lean_object* v___x_1303_; 
v_i_1302_ = lean_ctor_get(v_value_1283_, 0);
lean_inc_ref(v_i_1302_);
v___x_1303_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1303_, 0, v_i_1302_);
v___y_1285_ = v___x_1303_;
goto v___jp_1284_;
}
else
{
lean_object* v___x_1304_; 
v___x_1304_ = lean_box(0);
v___y_1285_ = v___x_1304_;
goto v___jp_1284_;
}
v___jp_1284_:
{
lean_object* v_resetTargets_1286_; lean_object* v_unconditionalBorrows_1287_; lean_object* v_derivedValMap_1288_; lean_object* v_varMap_1289_; lean_object* v_jpLiveVarMap_1290_; lean_object* v_idx_1291_; uint8_t v___x_1292_; uint8_t v___x_1293_; uint8_t v___x_1294_; lean_object* v_varInfo_1295_; lean_object* v___x_1296_; lean_object* v___x_1297_; lean_object* v___x_1298_; lean_object* v_ctx_1299_; lean_object* v___x_1300_; lean_object* v___x_1301_; 
v_resetTargets_1286_ = lean_ctor_get(v_a_1274_, 0);
v_unconditionalBorrows_1287_ = lean_ctor_get(v_a_1274_, 1);
v_derivedValMap_1288_ = lean_ctor_get(v_a_1274_, 2);
v_varMap_1289_ = lean_ctor_get(v_a_1274_, 3);
v_jpLiveVarMap_1290_ = lean_ctor_get(v_a_1274_, 4);
v_idx_1291_ = lean_ctor_get(v_a_1274_, 5);
v___x_1292_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isPossibleRef(v_type_1282_);
v___x_1293_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isDefiniteRef(v_type_1282_);
v___x_1294_ = l_Lean_Compiler_LCNF_LetValue_isPersistent(v_value_1283_);
lean_inc(v_idx_1291_);
v_varInfo_1295_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v_varInfo_1295_, 0, v_idx_1291_);
lean_ctor_set(v_varInfo_1295_, 1, v___y_1285_);
lean_ctor_set_uint8(v_varInfo_1295_, sizeof(void*)*2, v___x_1292_);
lean_ctor_set_uint8(v_varInfo_1295_, sizeof(void*)*2 + 1, v___x_1293_);
lean_ctor_set_uint8(v_varInfo_1295_, sizeof(void*)*2 + 2, v___x_1294_);
lean_inc(v_varMap_1289_);
lean_inc(v_fvarId_1281_);
v___x_1296_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_fvarId_1281_, v_varInfo_1295_, v_varMap_1289_);
v___x_1297_ = lean_unsigned_to_nat(1u);
v___x_1298_ = lean_nat_add(v_idx_1291_, v___x_1297_);
lean_inc(v_jpLiveVarMap_1290_);
lean_inc(v_derivedValMap_1288_);
lean_inc(v_unconditionalBorrows_1287_);
lean_inc_ref(v_resetTargets_1286_);
v_ctx_1299_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_ctx_1299_, 0, v_resetTargets_1286_);
lean_ctor_set(v_ctx_1299_, 1, v_unconditionalBorrows_1287_);
lean_ctor_set(v_ctx_1299_, 2, v_derivedValMap_1288_);
lean_ctor_set(v_ctx_1299_, 3, v___x_1296_);
lean_ctor_set(v_ctx_1299_, 4, v_jpLiveVarMap_1290_);
lean_ctor_set(v_ctx_1299_, 5, v___x_1298_);
v___x_1300_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl(v_ctx_1299_, v_decl_1272_);
lean_inc(v_a_1279_);
lean_inc_ref(v_a_1278_);
lean_inc(v_a_1277_);
lean_inc_ref(v_a_1276_);
lean_inc(v_a_1275_);
v___x_1301_ = lean_apply_7(v_x_1273_, v___x_1300_, v_a_1275_, v_a_1276_, v_a_1277_, v_a_1278_, v_a_1279_, lean_box(0));
return v___x_1301_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withLetDecl___boxed(lean_object* v_00_u03b1_1305_, lean_object* v_decl_1306_, lean_object* v_x_1307_, lean_object* v_a_1308_, lean_object* v_a_1309_, lean_object* v_a_1310_, lean_object* v_a_1311_, lean_object* v_a_1312_, lean_object* v_a_1313_, lean_object* v_a_1314_){
_start:
{
lean_object* v_res_1315_; 
v_res_1315_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withLetDecl(v_00_u03b1_1305_, v_decl_1306_, v_x_1307_, v_a_1308_, v_a_1309_, v_a_1310_, v_a_1311_, v_a_1312_, v_a_1313_);
lean_dec(v_a_1313_);
lean_dec_ref(v_a_1312_);
lean_dec(v_a_1311_);
lean_dec_ref(v_a_1310_);
lean_dec(v_a_1309_);
lean_dec_ref(v_a_1308_);
return v_res_1315_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCtorAlt___redArg(lean_object* v_discr_1316_, lean_object* v_c_1317_, lean_object* v_x_1318_, lean_object* v_a_1319_, lean_object* v_a_1320_, lean_object* v_a_1321_, lean_object* v_a_1322_, lean_object* v_a_1323_, lean_object* v_a_1324_){
_start:
{
lean_object* v_resetTargets_1326_; lean_object* v_unconditionalBorrows_1327_; lean_object* v_derivedValMap_1328_; lean_object* v_varMap_1329_; lean_object* v_jpLiveVarMap_1330_; lean_object* v_idx_1331_; lean_object* v___y_1333_; lean_object* v___f_1338_; lean_object* v___x_1339_; 
v_resetTargets_1326_ = lean_ctor_get(v_a_1319_, 0);
v_unconditionalBorrows_1327_ = lean_ctor_get(v_a_1319_, 1);
v_derivedValMap_1328_ = lean_ctor_get(v_a_1319_, 2);
v_varMap_1329_ = lean_ctor_get(v_a_1319_, 3);
v_jpLiveVarMap_1330_ = lean_ctor_get(v_a_1319_, 4);
v_idx_1331_ = lean_ctor_get(v_a_1319_, 5);
v___f_1338_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo___redArg___closed__0));
lean_inc(v_discr_1316_);
lean_inc(v_varMap_1329_);
v___x_1339_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___redArg(v___f_1338_, v_varMap_1329_, v_discr_1316_);
if (lean_obj_tag(v___x_1339_) == 0)
{
lean_dec_ref(v_c_1317_);
lean_dec(v_discr_1316_);
lean_inc(v_varMap_1329_);
v___y_1333_ = v_varMap_1329_;
goto v___jp_1332_;
}
else
{
lean_object* v_val_1340_; lean_object* v___x_1342_; uint8_t v_isShared_1343_; uint8_t v_isSharedCheck_1361_; 
v_val_1340_ = lean_ctor_get(v___x_1339_, 0);
v_isSharedCheck_1361_ = !lean_is_exclusive(v___x_1339_);
if (v_isSharedCheck_1361_ == 0)
{
v___x_1342_ = v___x_1339_;
v_isShared_1343_ = v_isSharedCheck_1361_;
goto v_resetjp_1341_;
}
else
{
lean_inc(v_val_1340_);
lean_dec(v___x_1339_);
v___x_1342_ = lean_box(0);
v_isShared_1343_ = v_isSharedCheck_1361_;
goto v_resetjp_1341_;
}
v_resetjp_1341_:
{
uint8_t v_persistent_1344_; lean_object* v___x_1346_; uint8_t v_isShared_1347_; uint8_t v_isSharedCheck_1358_; 
v_persistent_1344_ = lean_ctor_get_uint8(v_val_1340_, sizeof(void*)*2 + 2);
v_isSharedCheck_1358_ = !lean_is_exclusive(v_val_1340_);
if (v_isSharedCheck_1358_ == 0)
{
lean_object* v_unused_1359_; lean_object* v_unused_1360_; 
v_unused_1359_ = lean_ctor_get(v_val_1340_, 1);
lean_dec(v_unused_1359_);
v_unused_1360_ = lean_ctor_get(v_val_1340_, 0);
lean_dec(v_unused_1360_);
v___x_1346_ = v_val_1340_;
v_isShared_1347_ = v_isSharedCheck_1358_;
goto v_resetjp_1345_;
}
else
{
lean_dec(v_val_1340_);
v___x_1346_ = lean_box(0);
v_isShared_1347_ = v_isSharedCheck_1358_;
goto v_resetjp_1345_;
}
v_resetjp_1345_:
{
uint8_t v___x_1348_; lean_object* v___x_1349_; lean_object* v___x_1350_; lean_object* v___x_1352_; 
v___x_1348_ = l_Lean_Compiler_LCNF_CtorInfo_isRef(v_c_1317_);
v___x_1349_ = lean_unsigned_to_nat(1u);
v___x_1350_ = lean_nat_add(v_idx_1331_, v___x_1349_);
if (v_isShared_1343_ == 0)
{
lean_ctor_set(v___x_1342_, 0, v_c_1317_);
v___x_1352_ = v___x_1342_;
goto v_reusejp_1351_;
}
else
{
lean_object* v_reuseFailAlloc_1357_; 
v_reuseFailAlloc_1357_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1357_, 0, v_c_1317_);
v___x_1352_ = v_reuseFailAlloc_1357_;
goto v_reusejp_1351_;
}
v_reusejp_1351_:
{
lean_object* v___x_1354_; 
if (v_isShared_1347_ == 0)
{
lean_ctor_set(v___x_1346_, 1, v___x_1352_);
lean_ctor_set(v___x_1346_, 0, v___x_1350_);
v___x_1354_ = v___x_1346_;
goto v_reusejp_1353_;
}
else
{
lean_object* v_reuseFailAlloc_1356_; 
v_reuseFailAlloc_1356_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v_reuseFailAlloc_1356_, 0, v___x_1350_);
lean_ctor_set(v_reuseFailAlloc_1356_, 1, v___x_1352_);
lean_ctor_set_uint8(v_reuseFailAlloc_1356_, sizeof(void*)*2 + 2, v_persistent_1344_);
v___x_1354_ = v_reuseFailAlloc_1356_;
goto v_reusejp_1353_;
}
v_reusejp_1353_:
{
lean_object* v___x_1355_; 
lean_ctor_set_uint8(v___x_1354_, sizeof(void*)*2, v___x_1348_);
lean_ctor_set_uint8(v___x_1354_, sizeof(void*)*2 + 1, v___x_1348_);
lean_inc(v_varMap_1329_);
v___x_1355_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_discr_1316_, v___x_1354_, v_varMap_1329_);
v___y_1333_ = v___x_1355_;
goto v___jp_1332_;
}
}
}
}
}
v___jp_1332_:
{
lean_object* v___x_1334_; lean_object* v___x_1335_; lean_object* v___x_1336_; lean_object* v___x_1337_; 
v___x_1334_ = lean_unsigned_to_nat(1u);
v___x_1335_ = lean_nat_add(v_idx_1331_, v___x_1334_);
lean_inc(v_jpLiveVarMap_1330_);
lean_inc(v_derivedValMap_1328_);
lean_inc(v_unconditionalBorrows_1327_);
lean_inc_ref(v_resetTargets_1326_);
v___x_1336_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1336_, 0, v_resetTargets_1326_);
lean_ctor_set(v___x_1336_, 1, v_unconditionalBorrows_1327_);
lean_ctor_set(v___x_1336_, 2, v_derivedValMap_1328_);
lean_ctor_set(v___x_1336_, 3, v___y_1333_);
lean_ctor_set(v___x_1336_, 4, v_jpLiveVarMap_1330_);
lean_ctor_set(v___x_1336_, 5, v___x_1335_);
lean_inc(v_a_1324_);
lean_inc_ref(v_a_1323_);
lean_inc(v_a_1322_);
lean_inc_ref(v_a_1321_);
lean_inc(v_a_1320_);
v___x_1337_ = lean_apply_7(v_x_1318_, v___x_1336_, v_a_1320_, v_a_1321_, v_a_1322_, v_a_1323_, v_a_1324_, lean_box(0));
return v___x_1337_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCtorAlt___redArg___boxed(lean_object* v_discr_1362_, lean_object* v_c_1363_, lean_object* v_x_1364_, lean_object* v_a_1365_, lean_object* v_a_1366_, lean_object* v_a_1367_, lean_object* v_a_1368_, lean_object* v_a_1369_, lean_object* v_a_1370_, lean_object* v_a_1371_){
_start:
{
lean_object* v_res_1372_; 
v_res_1372_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCtorAlt___redArg(v_discr_1362_, v_c_1363_, v_x_1364_, v_a_1365_, v_a_1366_, v_a_1367_, v_a_1368_, v_a_1369_, v_a_1370_);
lean_dec(v_a_1370_);
lean_dec_ref(v_a_1369_);
lean_dec(v_a_1368_);
lean_dec_ref(v_a_1367_);
lean_dec(v_a_1366_);
lean_dec_ref(v_a_1365_);
return v_res_1372_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCtorAlt(lean_object* v_00_u03b1_1373_, lean_object* v_discr_1374_, lean_object* v_c_1375_, lean_object* v_x_1376_, lean_object* v_a_1377_, lean_object* v_a_1378_, lean_object* v_a_1379_, lean_object* v_a_1380_, lean_object* v_a_1381_, lean_object* v_a_1382_){
_start:
{
lean_object* v_resetTargets_1384_; lean_object* v_unconditionalBorrows_1385_; lean_object* v_derivedValMap_1386_; lean_object* v_varMap_1387_; lean_object* v_jpLiveVarMap_1388_; lean_object* v_idx_1389_; lean_object* v___y_1391_; lean_object* v___f_1396_; lean_object* v___x_1397_; 
v_resetTargets_1384_ = lean_ctor_get(v_a_1377_, 0);
v_unconditionalBorrows_1385_ = lean_ctor_get(v_a_1377_, 1);
v_derivedValMap_1386_ = lean_ctor_get(v_a_1377_, 2);
v_varMap_1387_ = lean_ctor_get(v_a_1377_, 3);
v_jpLiveVarMap_1388_ = lean_ctor_get(v_a_1377_, 4);
v_idx_1389_ = lean_ctor_get(v_a_1377_, 5);
v___f_1396_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo___redArg___closed__0));
lean_inc(v_discr_1374_);
lean_inc(v_varMap_1387_);
v___x_1397_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___redArg(v___f_1396_, v_varMap_1387_, v_discr_1374_);
if (lean_obj_tag(v___x_1397_) == 0)
{
lean_dec_ref(v_c_1375_);
lean_dec(v_discr_1374_);
lean_inc(v_varMap_1387_);
v___y_1391_ = v_varMap_1387_;
goto v___jp_1390_;
}
else
{
lean_object* v_val_1398_; lean_object* v___x_1400_; uint8_t v_isShared_1401_; uint8_t v_isSharedCheck_1419_; 
v_val_1398_ = lean_ctor_get(v___x_1397_, 0);
v_isSharedCheck_1419_ = !lean_is_exclusive(v___x_1397_);
if (v_isSharedCheck_1419_ == 0)
{
v___x_1400_ = v___x_1397_;
v_isShared_1401_ = v_isSharedCheck_1419_;
goto v_resetjp_1399_;
}
else
{
lean_inc(v_val_1398_);
lean_dec(v___x_1397_);
v___x_1400_ = lean_box(0);
v_isShared_1401_ = v_isSharedCheck_1419_;
goto v_resetjp_1399_;
}
v_resetjp_1399_:
{
uint8_t v_persistent_1402_; lean_object* v___x_1404_; uint8_t v_isShared_1405_; uint8_t v_isSharedCheck_1416_; 
v_persistent_1402_ = lean_ctor_get_uint8(v_val_1398_, sizeof(void*)*2 + 2);
v_isSharedCheck_1416_ = !lean_is_exclusive(v_val_1398_);
if (v_isSharedCheck_1416_ == 0)
{
lean_object* v_unused_1417_; lean_object* v_unused_1418_; 
v_unused_1417_ = lean_ctor_get(v_val_1398_, 1);
lean_dec(v_unused_1417_);
v_unused_1418_ = lean_ctor_get(v_val_1398_, 0);
lean_dec(v_unused_1418_);
v___x_1404_ = v_val_1398_;
v_isShared_1405_ = v_isSharedCheck_1416_;
goto v_resetjp_1403_;
}
else
{
lean_dec(v_val_1398_);
v___x_1404_ = lean_box(0);
v_isShared_1405_ = v_isSharedCheck_1416_;
goto v_resetjp_1403_;
}
v_resetjp_1403_:
{
uint8_t v___x_1406_; lean_object* v___x_1407_; lean_object* v___x_1408_; lean_object* v___x_1410_; 
v___x_1406_ = l_Lean_Compiler_LCNF_CtorInfo_isRef(v_c_1375_);
v___x_1407_ = lean_unsigned_to_nat(1u);
v___x_1408_ = lean_nat_add(v_idx_1389_, v___x_1407_);
if (v_isShared_1401_ == 0)
{
lean_ctor_set(v___x_1400_, 0, v_c_1375_);
v___x_1410_ = v___x_1400_;
goto v_reusejp_1409_;
}
else
{
lean_object* v_reuseFailAlloc_1415_; 
v_reuseFailAlloc_1415_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1415_, 0, v_c_1375_);
v___x_1410_ = v_reuseFailAlloc_1415_;
goto v_reusejp_1409_;
}
v_reusejp_1409_:
{
lean_object* v___x_1412_; 
if (v_isShared_1405_ == 0)
{
lean_ctor_set(v___x_1404_, 1, v___x_1410_);
lean_ctor_set(v___x_1404_, 0, v___x_1408_);
v___x_1412_ = v___x_1404_;
goto v_reusejp_1411_;
}
else
{
lean_object* v_reuseFailAlloc_1414_; 
v_reuseFailAlloc_1414_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v_reuseFailAlloc_1414_, 0, v___x_1408_);
lean_ctor_set(v_reuseFailAlloc_1414_, 1, v___x_1410_);
lean_ctor_set_uint8(v_reuseFailAlloc_1414_, sizeof(void*)*2 + 2, v_persistent_1402_);
v___x_1412_ = v_reuseFailAlloc_1414_;
goto v_reusejp_1411_;
}
v_reusejp_1411_:
{
lean_object* v___x_1413_; 
lean_ctor_set_uint8(v___x_1412_, sizeof(void*)*2, v___x_1406_);
lean_ctor_set_uint8(v___x_1412_, sizeof(void*)*2 + 1, v___x_1406_);
lean_inc(v_varMap_1387_);
v___x_1413_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_discr_1374_, v___x_1412_, v_varMap_1387_);
v___y_1391_ = v___x_1413_;
goto v___jp_1390_;
}
}
}
}
}
v___jp_1390_:
{
lean_object* v___x_1392_; lean_object* v___x_1393_; lean_object* v___x_1394_; lean_object* v___x_1395_; 
v___x_1392_ = lean_unsigned_to_nat(1u);
v___x_1393_ = lean_nat_add(v_idx_1389_, v___x_1392_);
lean_inc(v_jpLiveVarMap_1388_);
lean_inc(v_derivedValMap_1386_);
lean_inc(v_unconditionalBorrows_1385_);
lean_inc_ref(v_resetTargets_1384_);
v___x_1394_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1394_, 0, v_resetTargets_1384_);
lean_ctor_set(v___x_1394_, 1, v_unconditionalBorrows_1385_);
lean_ctor_set(v___x_1394_, 2, v_derivedValMap_1386_);
lean_ctor_set(v___x_1394_, 3, v___y_1391_);
lean_ctor_set(v___x_1394_, 4, v_jpLiveVarMap_1388_);
lean_ctor_set(v___x_1394_, 5, v___x_1393_);
lean_inc(v_a_1382_);
lean_inc_ref(v_a_1381_);
lean_inc(v_a_1380_);
lean_inc_ref(v_a_1379_);
lean_inc(v_a_1378_);
v___x_1395_ = lean_apply_7(v_x_1376_, v___x_1394_, v_a_1378_, v_a_1379_, v_a_1380_, v_a_1381_, v_a_1382_, lean_box(0));
return v___x_1395_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCtorAlt___boxed(lean_object* v_00_u03b1_1420_, lean_object* v_discr_1421_, lean_object* v_c_1422_, lean_object* v_x_1423_, lean_object* v_a_1424_, lean_object* v_a_1425_, lean_object* v_a_1426_, lean_object* v_a_1427_, lean_object* v_a_1428_, lean_object* v_a_1429_, lean_object* v_a_1430_){
_start:
{
lean_object* v_res_1431_; 
v_res_1431_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCtorAlt(v_00_u03b1_1420_, v_discr_1421_, v_c_1422_, v_x_1423_, v_a_1424_, v_a_1425_, v_a_1426_, v_a_1427_, v_a_1428_, v_a_1429_);
lean_dec(v_a_1429_);
lean_dec_ref(v_a_1428_);
lean_dec(v_a_1427_);
lean_dec_ref(v_a_1426_);
lean_dec(v_a_1425_);
lean_dec_ref(v_a_1424_);
return v_res_1431_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCollectLiveVars___redArg(lean_object* v_x_1432_, lean_object* v_a_1433_, lean_object* v_a_1434_, lean_object* v_a_1435_, lean_object* v_a_1436_, lean_object* v_a_1437_, lean_object* v_a_1438_){
_start:
{
lean_object* v___x_1440_; lean_object* v___x_1441_; lean_object* v___x_1442_; lean_object* v___x_1443_; lean_object* v___x_1444_; 
v___x_1440_ = lean_st_ref_get(v_a_1434_);
v___x_1441_ = lean_st_ref_take(v_a_1434_);
lean_dec(v___x_1441_);
v___x_1442_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2, &l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2_once, _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2);
v___x_1443_ = lean_st_ref_put(v_a_1434_, v___x_1442_);
lean_inc(v_a_1438_);
lean_inc_ref(v_a_1437_);
lean_inc(v_a_1436_);
lean_inc_ref(v_a_1435_);
lean_inc(v_a_1434_);
lean_inc_ref(v_a_1433_);
v___x_1444_ = lean_apply_7(v_x_1432_, v_a_1433_, v_a_1434_, v_a_1435_, v_a_1436_, v_a_1437_, v_a_1438_, lean_box(0));
if (lean_obj_tag(v___x_1444_) == 0)
{
lean_object* v_a_1445_; lean_object* v___x_1447_; uint8_t v_isShared_1448_; uint8_t v_isSharedCheck_1456_; 
v_a_1445_ = lean_ctor_get(v___x_1444_, 0);
v_isSharedCheck_1456_ = !lean_is_exclusive(v___x_1444_);
if (v_isSharedCheck_1456_ == 0)
{
v___x_1447_ = v___x_1444_;
v_isShared_1448_ = v_isSharedCheck_1456_;
goto v_resetjp_1446_;
}
else
{
lean_inc(v_a_1445_);
lean_dec(v___x_1444_);
v___x_1447_ = lean_box(0);
v_isShared_1448_ = v_isSharedCheck_1456_;
goto v_resetjp_1446_;
}
v_resetjp_1446_:
{
lean_object* v___x_1449_; lean_object* v___x_1450_; lean_object* v___x_1451_; lean_object* v___x_1452_; lean_object* v___x_1454_; 
v___x_1449_ = lean_st_ref_get(v_a_1434_);
v___x_1450_ = lean_st_ref_take(v_a_1434_);
lean_dec(v___x_1450_);
v___x_1451_ = lean_st_ref_put(v_a_1434_, v___x_1440_);
v___x_1452_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1452_, 0, v_a_1445_);
lean_ctor_set(v___x_1452_, 1, v___x_1449_);
if (v_isShared_1448_ == 0)
{
lean_ctor_set(v___x_1447_, 0, v___x_1452_);
v___x_1454_ = v___x_1447_;
goto v_reusejp_1453_;
}
else
{
lean_object* v_reuseFailAlloc_1455_; 
v_reuseFailAlloc_1455_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1455_, 0, v___x_1452_);
v___x_1454_ = v_reuseFailAlloc_1455_;
goto v_reusejp_1453_;
}
v_reusejp_1453_:
{
return v___x_1454_;
}
}
}
else
{
lean_object* v_a_1457_; lean_object* v___x_1459_; uint8_t v_isShared_1460_; uint8_t v_isSharedCheck_1464_; 
lean_dec(v___x_1440_);
v_a_1457_ = lean_ctor_get(v___x_1444_, 0);
v_isSharedCheck_1464_ = !lean_is_exclusive(v___x_1444_);
if (v_isSharedCheck_1464_ == 0)
{
v___x_1459_ = v___x_1444_;
v_isShared_1460_ = v_isSharedCheck_1464_;
goto v_resetjp_1458_;
}
else
{
lean_inc(v_a_1457_);
lean_dec(v___x_1444_);
v___x_1459_ = lean_box(0);
v_isShared_1460_ = v_isSharedCheck_1464_;
goto v_resetjp_1458_;
}
v_resetjp_1458_:
{
lean_object* v___x_1462_; 
if (v_isShared_1460_ == 0)
{
v___x_1462_ = v___x_1459_;
goto v_reusejp_1461_;
}
else
{
lean_object* v_reuseFailAlloc_1463_; 
v_reuseFailAlloc_1463_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1463_, 0, v_a_1457_);
v___x_1462_ = v_reuseFailAlloc_1463_;
goto v_reusejp_1461_;
}
v_reusejp_1461_:
{
return v___x_1462_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCollectLiveVars___redArg___boxed(lean_object* v_x_1465_, lean_object* v_a_1466_, lean_object* v_a_1467_, lean_object* v_a_1468_, lean_object* v_a_1469_, lean_object* v_a_1470_, lean_object* v_a_1471_, lean_object* v_a_1472_){
_start:
{
lean_object* v_res_1473_; 
v_res_1473_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCollectLiveVars___redArg(v_x_1465_, v_a_1466_, v_a_1467_, v_a_1468_, v_a_1469_, v_a_1470_, v_a_1471_);
lean_dec(v_a_1471_);
lean_dec_ref(v_a_1470_);
lean_dec(v_a_1469_);
lean_dec_ref(v_a_1468_);
lean_dec(v_a_1467_);
lean_dec_ref(v_a_1466_);
return v_res_1473_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCollectLiveVars(lean_object* v_00_u03b1_1474_, lean_object* v_x_1475_, lean_object* v_a_1476_, lean_object* v_a_1477_, lean_object* v_a_1478_, lean_object* v_a_1479_, lean_object* v_a_1480_, lean_object* v_a_1481_){
_start:
{
lean_object* v___x_1483_; lean_object* v___x_1484_; lean_object* v___x_1485_; lean_object* v___x_1486_; lean_object* v___x_1487_; 
v___x_1483_ = lean_st_ref_get(v_a_1477_);
v___x_1484_ = lean_st_ref_take(v_a_1477_);
lean_dec(v___x_1484_);
v___x_1485_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2, &l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2_once, _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2);
v___x_1486_ = lean_st_ref_put(v_a_1477_, v___x_1485_);
lean_inc(v_a_1481_);
lean_inc_ref(v_a_1480_);
lean_inc(v_a_1479_);
lean_inc_ref(v_a_1478_);
lean_inc(v_a_1477_);
lean_inc_ref(v_a_1476_);
v___x_1487_ = lean_apply_7(v_x_1475_, v_a_1476_, v_a_1477_, v_a_1478_, v_a_1479_, v_a_1480_, v_a_1481_, lean_box(0));
if (lean_obj_tag(v___x_1487_) == 0)
{
lean_object* v_a_1488_; lean_object* v___x_1490_; uint8_t v_isShared_1491_; uint8_t v_isSharedCheck_1499_; 
v_a_1488_ = lean_ctor_get(v___x_1487_, 0);
v_isSharedCheck_1499_ = !lean_is_exclusive(v___x_1487_);
if (v_isSharedCheck_1499_ == 0)
{
v___x_1490_ = v___x_1487_;
v_isShared_1491_ = v_isSharedCheck_1499_;
goto v_resetjp_1489_;
}
else
{
lean_inc(v_a_1488_);
lean_dec(v___x_1487_);
v___x_1490_ = lean_box(0);
v_isShared_1491_ = v_isSharedCheck_1499_;
goto v_resetjp_1489_;
}
v_resetjp_1489_:
{
lean_object* v___x_1492_; lean_object* v___x_1493_; lean_object* v___x_1494_; lean_object* v___x_1495_; lean_object* v___x_1497_; 
v___x_1492_ = lean_st_ref_get(v_a_1477_);
v___x_1493_ = lean_st_ref_take(v_a_1477_);
lean_dec(v___x_1493_);
v___x_1494_ = lean_st_ref_put(v_a_1477_, v___x_1483_);
v___x_1495_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1495_, 0, v_a_1488_);
lean_ctor_set(v___x_1495_, 1, v___x_1492_);
if (v_isShared_1491_ == 0)
{
lean_ctor_set(v___x_1490_, 0, v___x_1495_);
v___x_1497_ = v___x_1490_;
goto v_reusejp_1496_;
}
else
{
lean_object* v_reuseFailAlloc_1498_; 
v_reuseFailAlloc_1498_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1498_, 0, v___x_1495_);
v___x_1497_ = v_reuseFailAlloc_1498_;
goto v_reusejp_1496_;
}
v_reusejp_1496_:
{
return v___x_1497_;
}
}
}
else
{
lean_object* v_a_1500_; lean_object* v___x_1502_; uint8_t v_isShared_1503_; uint8_t v_isSharedCheck_1507_; 
lean_dec(v___x_1483_);
v_a_1500_ = lean_ctor_get(v___x_1487_, 0);
v_isSharedCheck_1507_ = !lean_is_exclusive(v___x_1487_);
if (v_isSharedCheck_1507_ == 0)
{
v___x_1502_ = v___x_1487_;
v_isShared_1503_ = v_isSharedCheck_1507_;
goto v_resetjp_1501_;
}
else
{
lean_inc(v_a_1500_);
lean_dec(v___x_1487_);
v___x_1502_ = lean_box(0);
v_isShared_1503_ = v_isSharedCheck_1507_;
goto v_resetjp_1501_;
}
v_resetjp_1501_:
{
lean_object* v___x_1505_; 
if (v_isShared_1503_ == 0)
{
v___x_1505_ = v___x_1502_;
goto v_reusejp_1504_;
}
else
{
lean_object* v_reuseFailAlloc_1506_; 
v_reuseFailAlloc_1506_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1506_, 0, v_a_1500_);
v___x_1505_ = v_reuseFailAlloc_1506_;
goto v_reusejp_1504_;
}
v_reusejp_1504_:
{
return v___x_1505_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCollectLiveVars___boxed(lean_object* v_00_u03b1_1508_, lean_object* v_x_1509_, lean_object* v_a_1510_, lean_object* v_a_1511_, lean_object* v_a_1512_, lean_object* v_a_1513_, lean_object* v_a_1514_, lean_object* v_a_1515_, lean_object* v_a_1516_){
_start:
{
lean_object* v_res_1517_; 
v_res_1517_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_withCollectLiveVars(v_00_u03b1_1508_, v_x_1509_, v_a_1510_, v_a_1511_, v_a_1512_, v_a_1513_, v_a_1514_, v_a_1515_);
lean_dec(v_a_1515_);
lean_dec_ref(v_a_1514_);
lean_dec(v_a_1513_);
lean_dec_ref(v_a_1512_);
lean_dec(v_a_1511_);
lean_dec_ref(v_a_1510_);
return v_res_1517_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___lam__0(lean_object* v_liveVars_1518_, lean_object* v___x_1519_, lean_object* v___x_1520_, uint8_t v___x_1521_, lean_object* v_v_1522_){
_start:
{
lean_object* v_vars_1523_; lean_object* v_borrows_1524_; uint8_t v___x_1525_; 
v_vars_1523_ = lean_ctor_get(v_liveVars_1518_, 0);
v_borrows_1524_ = lean_ctor_get(v_liveVars_1518_, 1);
lean_inc(v_v_1522_);
lean_inc_ref(v___x_1520_);
lean_inc_ref(v___x_1519_);
v___x_1525_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v___x_1519_, v___x_1520_, v_vars_1523_, v_v_1522_);
if (v___x_1525_ == 0)
{
uint8_t v___x_1526_; 
v___x_1526_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v___x_1519_, v___x_1520_, v_borrows_1524_, v_v_1522_);
if (v___x_1526_ == 0)
{
return v___x_1521_;
}
else
{
return v___x_1525_;
}
}
else
{
uint8_t v___x_1527_; 
lean_dec(v_v_1522_);
lean_dec_ref(v___x_1520_);
lean_dec_ref(v___x_1519_);
v___x_1527_ = 0;
return v___x_1527_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___lam__0___boxed(lean_object* v_liveVars_1528_, lean_object* v___x_1529_, lean_object* v___x_1530_, lean_object* v___x_1531_, lean_object* v_v_1532_){
_start:
{
uint8_t v___x_368__boxed_1533_; uint8_t v_res_1534_; lean_object* v_r_1535_; 
v___x_368__boxed_1533_ = lean_unbox(v___x_1531_);
v_res_1534_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___lam__0(v_liveVars_1528_, v___x_1529_, v___x_1530_, v___x_368__boxed_1533_, v_v_1532_);
lean_dec_ref(v_liveVars_1528_);
v_r_1535_ = lean_box(v_res_1534_);
return v_r_1535_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___lam__1(lean_object* v___f_1536_, lean_object* v___x_1537_, lean_object* v_derivedValMap_1538_, lean_object* v_shouldAdd_1539_, lean_object* v___x_1540_, lean_object* v___x_1541_, lean_object* v_liveVars_1542_, lean_object* v_child_1543_){
_start:
{
lean_object* v_cinfo_1560_; lean_object* v_parents_1561_; lean_object* v___x_1562_; lean_object* v___x_1563_; lean_object* v___x_1564_; uint8_t v___x_1565_; 
lean_inc(v_child_1543_);
lean_inc(v_derivedValMap_1538_);
v_cinfo_1560_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___redArg(v___f_1536_, v___x_1537_, v_derivedValMap_1538_, v_child_1543_);
v_parents_1561_ = lean_ctor_get(v_cinfo_1560_, 0);
lean_inc_ref(v_parents_1561_);
lean_dec(v_cinfo_1560_);
v___x_1562_ = lean_unsigned_to_nat(0u);
v___x_1563_ = lean_array_get_size(v_parents_1561_);
v___x_1564_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__9));
v___x_1565_ = lean_nat_dec_lt(v___x_1562_, v___x_1563_);
if (v___x_1565_ == 0)
{
lean_dec_ref(v_parents_1561_);
goto v___jp_1544_;
}
else
{
if (v___x_1565_ == 0)
{
lean_dec_ref(v_parents_1561_);
goto v___jp_1544_;
}
else
{
lean_object* v___x_1566_; lean_object* v___f_1567_; size_t v___x_1568_; size_t v___x_1569_; lean_object* v___x_1570_; uint8_t v___x_1571_; 
v___x_1566_ = lean_box(v___x_1565_);
lean_inc_ref(v___x_1541_);
lean_inc_ref(v___x_1540_);
lean_inc_ref(v_liveVars_1542_);
v___f_1567_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___lam__0___boxed), 5, 4);
lean_closure_set(v___f_1567_, 0, v_liveVars_1542_);
lean_closure_set(v___f_1567_, 1, v___x_1540_);
lean_closure_set(v___f_1567_, 2, v___x_1541_);
lean_closure_set(v___f_1567_, 3, v___x_1566_);
v___x_1568_ = ((size_t)0ULL);
v___x_1569_ = lean_usize_of_nat(v___x_1563_);
v___x_1570_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any(lean_box(0), lean_box(0), v___x_1564_, v___f_1567_, v_parents_1561_, v___x_1568_, v___x_1569_);
v___x_1571_ = lean_unbox(v___x_1570_);
lean_dec(v___x_1570_);
if (v___x_1571_ == 0)
{
goto v___jp_1544_;
}
else
{
lean_object* v___x_1572_; 
lean_dec_ref(v___x_1541_);
lean_dec_ref(v___x_1540_);
v___x_1572_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants(v_child_1543_, v_derivedValMap_1538_, v_liveVars_1542_, v_shouldAdd_1539_);
return v___x_1572_;
}
}
}
v___jp_1544_:
{
lean_object* v___x_1545_; uint8_t v___x_1546_; 
lean_inc_ref(v_shouldAdd_1539_);
lean_inc(v_child_1543_);
v___x_1545_ = lean_apply_1(v_shouldAdd_1539_, v_child_1543_);
v___x_1546_ = lean_unbox(v___x_1545_);
if (v___x_1546_ == 0)
{
lean_object* v___x_1547_; 
lean_dec_ref(v___x_1541_);
lean_dec_ref(v___x_1540_);
v___x_1547_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants(v_child_1543_, v_derivedValMap_1538_, v_liveVars_1542_, v_shouldAdd_1539_);
return v___x_1547_;
}
else
{
lean_object* v_vars_1548_; lean_object* v_borrows_1549_; lean_object* v___x_1551_; uint8_t v_isShared_1552_; uint8_t v_isSharedCheck_1559_; 
v_vars_1548_ = lean_ctor_get(v_liveVars_1542_, 0);
v_borrows_1549_ = lean_ctor_get(v_liveVars_1542_, 1);
v_isSharedCheck_1559_ = !lean_is_exclusive(v_liveVars_1542_);
if (v_isSharedCheck_1559_ == 0)
{
v___x_1551_ = v_liveVars_1542_;
v_isShared_1552_ = v_isSharedCheck_1559_;
goto v_resetjp_1550_;
}
else
{
lean_inc(v_borrows_1549_);
lean_inc(v_vars_1548_);
lean_dec(v_liveVars_1542_);
v___x_1551_ = lean_box(0);
v_isShared_1552_ = v_isSharedCheck_1559_;
goto v_resetjp_1550_;
}
v_resetjp_1550_:
{
lean_object* v___x_1553_; lean_object* v___x_1554_; lean_object* v___x_1556_; 
v___x_1553_ = lean_box(0);
lean_inc(v_child_1543_);
v___x_1554_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___redArg(v___x_1540_, v___x_1541_, v_borrows_1549_, v_child_1543_, v___x_1553_);
if (v_isShared_1552_ == 0)
{
lean_ctor_set(v___x_1551_, 1, v___x_1554_);
v___x_1556_ = v___x_1551_;
goto v_reusejp_1555_;
}
else
{
lean_object* v_reuseFailAlloc_1558_; 
v_reuseFailAlloc_1558_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1558_, 0, v_vars_1548_);
lean_ctor_set(v_reuseFailAlloc_1558_, 1, v___x_1554_);
v___x_1556_ = v_reuseFailAlloc_1558_;
goto v_reusejp_1555_;
}
v_reusejp_1555_:
{
lean_object* v___x_1557_; 
v___x_1557_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants(v_child_1543_, v_derivedValMap_1538_, v___x_1556_, v_shouldAdd_1539_);
return v___x_1557_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___lam__1___boxed(lean_object* v___f_1573_, lean_object* v___x_1574_, lean_object* v_derivedValMap_1575_, lean_object* v_shouldAdd_1576_, lean_object* v___x_1577_, lean_object* v___x_1578_, lean_object* v_liveVars_1579_, lean_object* v_child_1580_){
_start:
{
lean_object* v_res_1581_; 
v_res_1581_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___lam__1(v___f_1573_, v___x_1574_, v_derivedValMap_1575_, v_shouldAdd_1576_, v___x_1577_, v___x_1578_, v_liveVars_1579_, v_child_1580_);
lean_dec_ref(v___x_1574_);
return v_res_1581_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants(lean_object* v_fvarId_1582_, lean_object* v_derivedValMap_1583_, lean_object* v_liveVars_1584_, lean_object* v_shouldAdd_1585_){
_start:
{
lean_object* v___f_1586_; lean_object* v___x_1587_; 
v___f_1586_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo___redArg___closed__0));
lean_inc(v_derivedValMap_1583_);
v___x_1587_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___redArg(v___f_1586_, v_derivedValMap_1583_, v_fvarId_1582_);
if (lean_obj_tag(v___x_1587_) == 0)
{
lean_dec_ref(v_shouldAdd_1585_);
lean_dec(v_derivedValMap_1583_);
return v_liveVars_1584_;
}
else
{
lean_object* v_val_1588_; lean_object* v_children_1589_; lean_object* v___x_1590_; lean_object* v___x_1591_; lean_object* v___x_1592_; lean_object* v___f_1593_; lean_object* v___x_1594_; 
v_val_1588_ = lean_ctor_get(v___x_1587_, 0);
lean_inc(v_val_1588_);
lean_dec_ref_known(v___x_1587_, 1);
v_children_1589_ = lean_ctor_get(v_val_1588_, 1);
lean_inc(v_children_1589_);
lean_dec(v_val_1588_);
v___x_1590_ = ((lean_object*)(l_Lean_Compiler_LCNF_instInhabitedDerivedValInfo_default));
v___x_1591_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__10));
v___x_1592_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__11));
v___f_1593_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___lam__1___boxed), 8, 6);
lean_closure_set(v___f_1593_, 0, v___f_1586_);
lean_closure_set(v___f_1593_, 1, v___x_1590_);
lean_closure_set(v___f_1593_, 2, v_derivedValMap_1583_);
lean_closure_set(v___f_1593_, 3, v_shouldAdd_1585_);
lean_closure_set(v___f_1593_, 4, v___x_1591_);
lean_closure_set(v___f_1593_, 5, v___x_1592_);
v___x_1594_ = l_List_foldl___redArg(v___f_1593_, v_liveVars_1584_, v_children_1589_);
return v___x_1594_;
}
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___redArg___lam__0(lean_object* v_val_1595_, lean_object* v___x_1596_, lean_object* v___x_1597_, lean_object* v_shouldBorrow_1598_, uint8_t v___x_1599_, lean_object* v_y_1600_){
_start:
{
lean_object* v_vars_1601_; uint8_t v___x_1602_; 
v_vars_1601_ = lean_ctor_get(v_val_1595_, 0);
lean_inc(v_y_1600_);
v___x_1602_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v___x_1596_, v___x_1597_, v_vars_1601_, v_y_1600_);
if (v___x_1602_ == 0)
{
lean_object* v___x_1603_; uint8_t v___x_1604_; 
v___x_1603_ = lean_apply_1(v_shouldBorrow_1598_, v_y_1600_);
v___x_1604_ = lean_unbox(v___x_1603_);
return v___x_1604_;
}
else
{
lean_dec(v_y_1600_);
lean_dec_ref(v_shouldBorrow_1598_);
return v___x_1599_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___redArg___lam__0___boxed(lean_object* v_val_1605_, lean_object* v___x_1606_, lean_object* v___x_1607_, lean_object* v_shouldBorrow_1608_, lean_object* v___x_1609_, lean_object* v_y_1610_){
_start:
{
uint8_t v___x_1972__boxed_1611_; uint8_t v_res_1612_; lean_object* v_r_1613_; 
v___x_1972__boxed_1611_ = lean_unbox(v___x_1609_);
v_res_1612_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___redArg___lam__0(v_val_1605_, v___x_1606_, v___x_1607_, v_shouldBorrow_1608_, v___x_1972__boxed_1611_, v_y_1610_);
lean_dec_ref(v_val_1605_);
v_r_1613_ = lean_box(v_res_1612_);
return v_r_1613_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___redArg(lean_object* v_fvarId_1614_, lean_object* v_shouldBorrow_1615_, lean_object* v_a_1616_, lean_object* v_a_1617_){
_start:
{
lean_object* v___x_1619_; lean_object* v___x_1620_; lean_object* v___x_1621_; lean_object* v_vars_1622_; uint8_t v___x_1623_; 
v___x_1619_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__10));
v___x_1620_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__11));
v___x_1621_ = lean_st_ref_get(v_a_1617_);
v_vars_1622_ = lean_ctor_get(v___x_1621_, 0);
lean_inc_ref(v_vars_1622_);
lean_dec(v___x_1621_);
lean_inc(v_fvarId_1614_);
v___x_1623_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v___x_1619_, v___x_1620_, v_vars_1622_, v_fvarId_1614_);
lean_dec_ref(v_vars_1622_);
if (v___x_1623_ == 0)
{
lean_object* v_derivedValMap_1624_; lean_object* v___x_1625_; lean_object* v_vars_1626_; lean_object* v_borrows_1627_; lean_object* v___x_1629_; uint8_t v_isShared_1630_; uint8_t v_isSharedCheck_1643_; 
v_derivedValMap_1624_ = lean_ctor_get(v_a_1616_, 2);
v___x_1625_ = lean_st_ref_take(v_a_1617_);
v_vars_1626_ = lean_ctor_get(v___x_1625_, 0);
v_borrows_1627_ = lean_ctor_get(v___x_1625_, 1);
v_isSharedCheck_1643_ = !lean_is_exclusive(v___x_1625_);
if (v_isSharedCheck_1643_ == 0)
{
v___x_1629_ = v___x_1625_;
v_isShared_1630_ = v_isSharedCheck_1643_;
goto v_resetjp_1628_;
}
else
{
lean_inc(v_borrows_1627_);
lean_inc(v_vars_1626_);
lean_dec(v___x_1625_);
v___x_1629_ = lean_box(0);
v_isShared_1630_ = v_isSharedCheck_1643_;
goto v_resetjp_1628_;
}
v_resetjp_1628_:
{
lean_object* v___x_1631_; lean_object* v___x_1632_; lean_object* v___x_1634_; 
v___x_1631_ = lean_box(0);
lean_inc(v_fvarId_1614_);
v___x_1632_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___redArg(v___x_1619_, v___x_1620_, v_vars_1626_, v_fvarId_1614_, v___x_1631_);
if (v_isShared_1630_ == 0)
{
lean_ctor_set(v___x_1629_, 0, v___x_1632_);
v___x_1634_ = v___x_1629_;
goto v_reusejp_1633_;
}
else
{
lean_object* v_reuseFailAlloc_1642_; 
v_reuseFailAlloc_1642_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1642_, 0, v___x_1632_);
lean_ctor_set(v_reuseFailAlloc_1642_, 1, v_borrows_1627_);
v___x_1634_ = v_reuseFailAlloc_1642_;
goto v_reusejp_1633_;
}
v_reusejp_1633_:
{
lean_object* v___x_1635_; lean_object* v___x_1636_; lean_object* v___x_1637_; lean_object* v___f_1638_; lean_object* v___x_1639_; lean_object* v___x_1640_; lean_object* v___x_1641_; 
v___x_1635_ = lean_st_ref_put(v_a_1617_, v___x_1634_);
v___x_1636_ = lean_st_ref_take(v_a_1617_);
v___x_1637_ = lean_box(v___x_1623_);
lean_inc(v___x_1636_);
v___f_1638_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_1638_, 0, v___x_1636_);
lean_closure_set(v___f_1638_, 1, v___x_1619_);
lean_closure_set(v___f_1638_, 2, v___x_1620_);
lean_closure_set(v___f_1638_, 3, v_shouldBorrow_1615_);
lean_closure_set(v___f_1638_, 4, v___x_1637_);
lean_inc(v_derivedValMap_1624_);
v___x_1639_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants(v_fvarId_1614_, v_derivedValMap_1624_, v___x_1636_, v___f_1638_);
v___x_1640_ = lean_st_ref_put(v_a_1617_, v___x_1639_);
v___x_1641_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1641_, 0, v___x_1631_);
return v___x_1641_;
}
}
}
else
{
lean_object* v___x_1644_; lean_object* v___x_1645_; 
lean_dec_ref(v_shouldBorrow_1615_);
lean_dec(v_fvarId_1614_);
v___x_1644_ = lean_box(0);
v___x_1645_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1645_, 0, v___x_1644_);
return v___x_1645_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___redArg___boxed(lean_object* v_fvarId_1646_, lean_object* v_shouldBorrow_1647_, lean_object* v_a_1648_, lean_object* v_a_1649_, lean_object* v_a_1650_){
_start:
{
lean_object* v_res_1651_; 
v_res_1651_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___redArg(v_fvarId_1646_, v_shouldBorrow_1647_, v_a_1648_, v_a_1649_);
lean_dec(v_a_1649_);
lean_dec_ref(v_a_1648_);
return v_res_1651_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar(lean_object* v_fvarId_1652_, lean_object* v_shouldBorrow_1653_, lean_object* v_a_1654_, lean_object* v_a_1655_, lean_object* v_a_1656_, lean_object* v_a_1657_, lean_object* v_a_1658_, lean_object* v_a_1659_){
_start:
{
lean_object* v___x_1661_; 
v___x_1661_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___redArg(v_fvarId_1652_, v_shouldBorrow_1653_, v_a_1654_, v_a_1655_);
return v___x_1661_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___boxed(lean_object* v_fvarId_1662_, lean_object* v_shouldBorrow_1663_, lean_object* v_a_1664_, lean_object* v_a_1665_, lean_object* v_a_1666_, lean_object* v_a_1667_, lean_object* v_a_1668_, lean_object* v_a_1669_, lean_object* v_a_1670_){
_start:
{
lean_object* v_res_1671_; 
v_res_1671_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar(v_fvarId_1662_, v_shouldBorrow_1663_, v_a_1664_, v_a_1665_, v_a_1666_, v_a_1667_, v_a_1668_, v_a_1669_);
lean_dec(v_a_1669_);
lean_dec_ref(v_a_1668_);
lean_dec(v_a_1667_);
lean_dec_ref(v_a_1666_);
lean_dec(v_a_1665_);
lean_dec_ref(v_a_1664_);
return v_res_1671_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__3(lean_object* v_liveVars_1672_, lean_object* v_as_1673_, size_t v_i_1674_, size_t v_stop_1675_){
_start:
{
uint8_t v___x_1680_; 
v___x_1680_ = lean_usize_dec_eq(v_i_1674_, v_stop_1675_);
if (v___x_1680_ == 0)
{
lean_object* v_vars_1681_; lean_object* v_borrows_1682_; lean_object* v___x_1683_; uint8_t v___x_1684_; 
v_vars_1681_ = lean_ctor_get(v_liveVars_1672_, 0);
v_borrows_1682_ = lean_ctor_get(v_liveVars_1672_, 1);
v___x_1683_ = lean_array_uget_borrowed(v_as_1673_, v_i_1674_);
v___x_1684_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_vars_1681_, v___x_1683_);
if (v___x_1684_ == 0)
{
uint8_t v___x_1685_; 
v___x_1685_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_borrows_1682_, v___x_1683_);
if (v___x_1685_ == 0)
{
uint8_t v___x_1686_; 
v___x_1686_ = 1;
return v___x_1686_;
}
else
{
goto v___jp_1676_;
}
}
else
{
goto v___jp_1676_;
}
}
else
{
uint8_t v___x_1687_; 
v___x_1687_ = 0;
return v___x_1687_;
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__3___boxed(lean_object* v_liveVars_1688_, lean_object* v_as_1689_, lean_object* v_i_1690_, lean_object* v_stop_1691_){
_start:
{
size_t v_i_boxed_1692_; size_t v_stop_boxed_1693_; uint8_t v_res_1694_; lean_object* v_r_1695_; 
v_i_boxed_1692_ = lean_unbox_usize(v_i_1690_);
lean_dec(v_i_1690_);
v_stop_boxed_1693_ = lean_unbox_usize(v_stop_1691_);
lean_dec(v_stop_1691_);
v_res_1694_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__3(v_liveVars_1688_, v_as_1689_, v_i_boxed_1692_, v_stop_boxed_1693_);
lean_dec_ref(v_as_1689_);
lean_dec_ref(v_liveVars_1688_);
v_r_1695_ = lean_box(v_res_1694_);
return v_r_1695_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__0(lean_object* v_y_1696_, lean_object* v_as_1697_, size_t v_i_1698_, size_t v_stop_1699_){
_start:
{
uint8_t v___x_1704_; 
v___x_1704_ = lean_usize_dec_eq(v_i_1698_, v_stop_1699_);
if (v___x_1704_ == 0)
{
lean_object* v___x_1705_; 
v___x_1705_ = lean_array_uget_borrowed(v_as_1697_, v_i_1698_);
if (lean_obj_tag(v___x_1705_) == 0)
{
goto v___jp_1700_;
}
else
{
lean_object* v_fvarId_1706_; uint8_t v___x_1707_; 
v_fvarId_1706_ = lean_ctor_get(v___x_1705_, 0);
v___x_1707_ = l_Lean_instBEqFVarId_beq(v_y_1696_, v_fvarId_1706_);
if (v___x_1707_ == 0)
{
goto v___jp_1700_;
}
else
{
return v___x_1707_;
}
}
}
else
{
uint8_t v___x_1708_; 
v___x_1708_ = 0;
return v___x_1708_;
}
v___jp_1700_:
{
size_t v___x_1701_; size_t v___x_1702_; 
v___x_1701_ = ((size_t)1ULL);
v___x_1702_ = lean_usize_add(v_i_1698_, v___x_1701_);
v_i_1698_ = v___x_1702_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__0___boxed(lean_object* v_y_1709_, lean_object* v_as_1710_, lean_object* v_i_1711_, lean_object* v_stop_1712_){
_start:
{
size_t v_i_boxed_1713_; size_t v_stop_boxed_1714_; uint8_t v_res_1715_; lean_object* v_r_1716_; 
v_i_boxed_1713_ = lean_unbox_usize(v_i_1711_);
lean_dec(v_i_1711_);
v_stop_boxed_1714_ = lean_unbox_usize(v_stop_1712_);
lean_dec(v_stop_1712_);
v_res_1715_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__0(v_y_1709_, v_as_1710_, v_i_boxed_1713_, v_stop_boxed_1714_);
lean_dec_ref(v_as_1710_);
lean_dec(v_y_1709_);
v_r_1716_ = lean_box(v_res_1715_);
return v_r_1716_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2_spec__4(lean_object* v_msg_1717_){
_start:
{
lean_object* v___x_1718_; lean_object* v___x_1719_; 
v___x_1718_ = ((lean_object*)(l_Lean_Compiler_LCNF_instInhabitedDerivedValInfo_default));
v___x_1719_ = lean_panic_fn_borrowed(v___x_1718_, v_msg_1717_);
return v___x_1719_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__3(void){
_start:
{
lean_object* v___x_1723_; lean_object* v___x_1724_; lean_object* v___x_1725_; lean_object* v___x_1726_; lean_object* v___x_1727_; lean_object* v___x_1728_; 
v___x_1723_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__2));
v___x_1724_ = lean_unsigned_to_nat(13u);
v___x_1725_ = lean_unsigned_to_nat(227u);
v___x_1726_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__1));
v___x_1727_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__0));
v___x_1728_ = l_mkPanicMessageWithDecl(v___x_1727_, v___x_1726_, v___x_1725_, v___x_1724_, v___x_1723_);
return v___x_1728_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2(lean_object* v_t_1729_, lean_object* v_k_1730_){
_start:
{
if (lean_obj_tag(v_t_1729_) == 0)
{
lean_object* v_k_1731_; lean_object* v_v_1732_; lean_object* v_l_1733_; lean_object* v_r_1734_; uint8_t v___x_1735_; 
v_k_1731_ = lean_ctor_get(v_t_1729_, 1);
v_v_1732_ = lean_ctor_get(v_t_1729_, 2);
v_l_1733_ = lean_ctor_get(v_t_1729_, 3);
v_r_1734_ = lean_ctor_get(v_t_1729_, 4);
v___x_1735_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_1730_, v_k_1731_);
switch(v___x_1735_)
{
case 0:
{
v_t_1729_ = v_l_1733_;
goto _start;
}
case 1:
{
lean_inc(v_v_1732_);
return v_v_1732_;
}
default: 
{
v_t_1729_ = v_r_1734_;
goto _start;
}
}
}
else
{
lean_object* v___x_1738_; lean_object* v___x_1739_; 
v___x_1738_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__3, &l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__3);
v___x_1739_ = l_panic___at___00Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2_spec__4(v___x_1738_);
return v___x_1739_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___boxed(lean_object* v_t_1740_, lean_object* v_k_1741_){
_start:
{
lean_object* v_res_1742_; 
v_res_1742_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2(v_t_1740_, v_k_1741_);
lean_dec(v_k_1741_);
lean_dec(v_t_1740_);
return v_res_1742_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__4_spec__7(lean_object* v___x_1743_, lean_object* v_args_1744_, uint8_t v___x_1745_, lean_object* v_derivedValMap_1746_, lean_object* v_x_1747_, lean_object* v_x_1748_){
_start:
{
if (lean_obj_tag(v_x_1748_) == 0)
{
return v_x_1747_;
}
else
{
lean_object* v_head_1749_; lean_object* v_tail_1750_; lean_object* v_cinfo_1778_; lean_object* v_parents_1779_; lean_object* v___x_1780_; lean_object* v___x_1781_; uint8_t v___x_1782_; 
v_head_1749_ = lean_ctor_get(v_x_1748_, 0);
lean_inc(v_head_1749_);
v_tail_1750_ = lean_ctor_get(v_x_1748_, 1);
lean_inc(v_tail_1750_);
lean_dec_ref_known(v_x_1748_, 2);
v_cinfo_1778_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2(v_derivedValMap_1746_, v_head_1749_);
v_parents_1779_ = lean_ctor_get(v_cinfo_1778_, 0);
lean_inc_ref(v_parents_1779_);
lean_dec_ref(v_cinfo_1778_);
v___x_1780_ = lean_unsigned_to_nat(0u);
v___x_1781_ = lean_array_get_size(v_parents_1779_);
v___x_1782_ = lean_nat_dec_lt(v___x_1780_, v___x_1781_);
if (v___x_1782_ == 0)
{
lean_dec_ref(v_parents_1779_);
goto v___jp_1765_;
}
else
{
size_t v___x_1783_; size_t v___x_1784_; uint8_t v___x_1785_; 
v___x_1783_ = ((size_t)0ULL);
v___x_1784_ = lean_usize_of_nat(v___x_1781_);
v___x_1785_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__3(v_x_1747_, v_parents_1779_, v___x_1783_, v___x_1784_);
lean_dec_ref(v_parents_1779_);
if (v___x_1785_ == 0)
{
goto v___jp_1765_;
}
else
{
lean_object* v___x_1786_; 
v___x_1786_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1(v___x_1743_, v_args_1744_, v___x_1745_, v_head_1749_, v_derivedValMap_1746_, v_x_1747_);
lean_dec(v_head_1749_);
v_x_1747_ = v___x_1786_;
v_x_1748_ = v_tail_1750_;
goto _start;
}
}
v___jp_1751_:
{
lean_object* v_vars_1752_; lean_object* v_borrows_1753_; lean_object* v___x_1755_; uint8_t v_isShared_1756_; uint8_t v_isSharedCheck_1764_; 
v_vars_1752_ = lean_ctor_get(v_x_1747_, 0);
v_borrows_1753_ = lean_ctor_get(v_x_1747_, 1);
v_isSharedCheck_1764_ = !lean_is_exclusive(v_x_1747_);
if (v_isSharedCheck_1764_ == 0)
{
v___x_1755_ = v_x_1747_;
v_isShared_1756_ = v_isSharedCheck_1764_;
goto v_resetjp_1754_;
}
else
{
lean_inc(v_borrows_1753_);
lean_inc(v_vars_1752_);
lean_dec(v_x_1747_);
v___x_1755_ = lean_box(0);
v_isShared_1756_ = v_isSharedCheck_1764_;
goto v_resetjp_1754_;
}
v_resetjp_1754_:
{
lean_object* v___x_1757_; lean_object* v___x_1758_; lean_object* v___x_1760_; 
v___x_1757_ = lean_box(0);
lean_inc(v_head_1749_);
v___x_1758_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0___redArg(v_borrows_1753_, v_head_1749_, v___x_1757_);
if (v_isShared_1756_ == 0)
{
lean_ctor_set(v___x_1755_, 1, v___x_1758_);
v___x_1760_ = v___x_1755_;
goto v_reusejp_1759_;
}
else
{
lean_object* v_reuseFailAlloc_1763_; 
v_reuseFailAlloc_1763_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1763_, 0, v_vars_1752_);
lean_ctor_set(v_reuseFailAlloc_1763_, 1, v___x_1758_);
v___x_1760_ = v_reuseFailAlloc_1763_;
goto v_reusejp_1759_;
}
v_reusejp_1759_:
{
lean_object* v___x_1761_; 
v___x_1761_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1(v___x_1743_, v_args_1744_, v___x_1745_, v_head_1749_, v_derivedValMap_1746_, v___x_1760_);
lean_dec(v_head_1749_);
v_x_1747_ = v___x_1761_;
v_x_1748_ = v_tail_1750_;
goto _start;
}
}
}
v___jp_1765_:
{
lean_object* v_vars_1766_; uint8_t v___x_1767_; 
v_vars_1766_ = lean_ctor_get(v___x_1743_, 0);
v___x_1767_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_vars_1766_, v_head_1749_);
if (v___x_1767_ == 0)
{
lean_object* v___x_1768_; lean_object* v___x_1769_; uint8_t v___x_1770_; 
v___x_1768_ = lean_unsigned_to_nat(0u);
v___x_1769_ = lean_array_get_size(v_args_1744_);
v___x_1770_ = lean_nat_dec_lt(v___x_1768_, v___x_1769_);
if (v___x_1770_ == 0)
{
goto v___jp_1751_;
}
else
{
if (v___x_1770_ == 0)
{
goto v___jp_1751_;
}
else
{
size_t v___x_1771_; size_t v___x_1772_; uint8_t v___x_1773_; 
v___x_1771_ = ((size_t)0ULL);
v___x_1772_ = lean_usize_of_nat(v___x_1769_);
v___x_1773_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__0(v_head_1749_, v_args_1744_, v___x_1771_, v___x_1772_);
if (v___x_1773_ == 0)
{
goto v___jp_1751_;
}
else
{
lean_object* v___x_1774_; 
v___x_1774_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1(v___x_1743_, v_args_1744_, v___x_1745_, v_head_1749_, v_derivedValMap_1746_, v_x_1747_);
lean_dec(v_head_1749_);
v_x_1747_ = v___x_1774_;
v_x_1748_ = v_tail_1750_;
goto _start;
}
}
}
}
else
{
if (v___x_1745_ == 0)
{
lean_object* v___x_1776_; 
v___x_1776_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1(v___x_1743_, v_args_1744_, v___x_1745_, v_head_1749_, v_derivedValMap_1746_, v_x_1747_);
lean_dec(v_head_1749_);
v_x_1747_ = v___x_1776_;
v_x_1748_ = v_tail_1750_;
goto _start;
}
else
{
goto v___jp_1751_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__4(lean_object* v___x_1788_, lean_object* v_args_1789_, uint8_t v___x_1790_, lean_object* v_derivedValMap_1791_, lean_object* v_x_1792_, lean_object* v_x_1793_){
_start:
{
if (lean_obj_tag(v_x_1793_) == 0)
{
return v_x_1792_;
}
else
{
lean_object* v_head_1794_; lean_object* v_tail_1795_; lean_object* v_cinfo_1823_; lean_object* v_parents_1824_; lean_object* v___x_1825_; lean_object* v___x_1826_; uint8_t v___x_1827_; 
v_head_1794_ = lean_ctor_get(v_x_1793_, 0);
lean_inc(v_head_1794_);
v_tail_1795_ = lean_ctor_get(v_x_1793_, 1);
lean_inc(v_tail_1795_);
lean_dec_ref_known(v_x_1793_, 2);
v_cinfo_1823_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2(v_derivedValMap_1791_, v_head_1794_);
v_parents_1824_ = lean_ctor_get(v_cinfo_1823_, 0);
lean_inc_ref(v_parents_1824_);
lean_dec_ref(v_cinfo_1823_);
v___x_1825_ = lean_unsigned_to_nat(0u);
v___x_1826_ = lean_array_get_size(v_parents_1824_);
v___x_1827_ = lean_nat_dec_lt(v___x_1825_, v___x_1826_);
if (v___x_1827_ == 0)
{
lean_dec_ref(v_parents_1824_);
goto v___jp_1810_;
}
else
{
size_t v___x_1828_; size_t v___x_1829_; uint8_t v___x_1830_; 
v___x_1828_ = ((size_t)0ULL);
v___x_1829_ = lean_usize_of_nat(v___x_1826_);
v___x_1830_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__3(v_x_1792_, v_parents_1824_, v___x_1828_, v___x_1829_);
lean_dec_ref(v_parents_1824_);
if (v___x_1830_ == 0)
{
goto v___jp_1810_;
}
else
{
lean_object* v___x_1831_; lean_object* v___x_1832_; 
v___x_1831_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1(v___x_1788_, v_args_1789_, v___x_1790_, v_head_1794_, v_derivedValMap_1791_, v_x_1792_);
lean_dec(v_head_1794_);
v___x_1832_ = l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__4_spec__7(v___x_1788_, v_args_1789_, v___x_1790_, v_derivedValMap_1791_, v___x_1831_, v_tail_1795_);
return v___x_1832_;
}
}
v___jp_1796_:
{
lean_object* v_vars_1797_; lean_object* v_borrows_1798_; lean_object* v___x_1800_; uint8_t v_isShared_1801_; uint8_t v_isSharedCheck_1809_; 
v_vars_1797_ = lean_ctor_get(v_x_1792_, 0);
v_borrows_1798_ = lean_ctor_get(v_x_1792_, 1);
v_isSharedCheck_1809_ = !lean_is_exclusive(v_x_1792_);
if (v_isSharedCheck_1809_ == 0)
{
v___x_1800_ = v_x_1792_;
v_isShared_1801_ = v_isSharedCheck_1809_;
goto v_resetjp_1799_;
}
else
{
lean_inc(v_borrows_1798_);
lean_inc(v_vars_1797_);
lean_dec(v_x_1792_);
v___x_1800_ = lean_box(0);
v_isShared_1801_ = v_isSharedCheck_1809_;
goto v_resetjp_1799_;
}
v_resetjp_1799_:
{
lean_object* v___x_1802_; lean_object* v___x_1803_; lean_object* v___x_1805_; 
v___x_1802_ = lean_box(0);
lean_inc(v_head_1794_);
v___x_1803_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0___redArg(v_borrows_1798_, v_head_1794_, v___x_1802_);
if (v_isShared_1801_ == 0)
{
lean_ctor_set(v___x_1800_, 1, v___x_1803_);
v___x_1805_ = v___x_1800_;
goto v_reusejp_1804_;
}
else
{
lean_object* v_reuseFailAlloc_1808_; 
v_reuseFailAlloc_1808_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1808_, 0, v_vars_1797_);
lean_ctor_set(v_reuseFailAlloc_1808_, 1, v___x_1803_);
v___x_1805_ = v_reuseFailAlloc_1808_;
goto v_reusejp_1804_;
}
v_reusejp_1804_:
{
lean_object* v___x_1806_; lean_object* v___x_1807_; 
v___x_1806_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1(v___x_1788_, v_args_1789_, v___x_1790_, v_head_1794_, v_derivedValMap_1791_, v___x_1805_);
lean_dec(v_head_1794_);
v___x_1807_ = l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__4_spec__7(v___x_1788_, v_args_1789_, v___x_1790_, v_derivedValMap_1791_, v___x_1806_, v_tail_1795_);
return v___x_1807_;
}
}
}
v___jp_1810_:
{
lean_object* v_vars_1811_; uint8_t v___x_1812_; 
v_vars_1811_ = lean_ctor_get(v___x_1788_, 0);
v___x_1812_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_vars_1811_, v_head_1794_);
if (v___x_1812_ == 0)
{
lean_object* v___x_1813_; lean_object* v___x_1814_; uint8_t v___x_1815_; 
v___x_1813_ = lean_unsigned_to_nat(0u);
v___x_1814_ = lean_array_get_size(v_args_1789_);
v___x_1815_ = lean_nat_dec_lt(v___x_1813_, v___x_1814_);
if (v___x_1815_ == 0)
{
goto v___jp_1796_;
}
else
{
if (v___x_1815_ == 0)
{
goto v___jp_1796_;
}
else
{
size_t v___x_1816_; size_t v___x_1817_; uint8_t v___x_1818_; 
v___x_1816_ = ((size_t)0ULL);
v___x_1817_ = lean_usize_of_nat(v___x_1814_);
v___x_1818_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__0(v_head_1794_, v_args_1789_, v___x_1816_, v___x_1817_);
if (v___x_1818_ == 0)
{
goto v___jp_1796_;
}
else
{
lean_object* v___x_1819_; lean_object* v___x_1820_; 
v___x_1819_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1(v___x_1788_, v_args_1789_, v___x_1790_, v_head_1794_, v_derivedValMap_1791_, v_x_1792_);
lean_dec(v_head_1794_);
v___x_1820_ = l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__4_spec__7(v___x_1788_, v_args_1789_, v___x_1790_, v_derivedValMap_1791_, v___x_1819_, v_tail_1795_);
return v___x_1820_;
}
}
}
}
else
{
if (v___x_1790_ == 0)
{
lean_object* v___x_1821_; lean_object* v___x_1822_; 
v___x_1821_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1(v___x_1788_, v_args_1789_, v___x_1790_, v_head_1794_, v_derivedValMap_1791_, v_x_1792_);
lean_dec(v_head_1794_);
v___x_1822_ = l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__4_spec__7(v___x_1788_, v_args_1789_, v___x_1790_, v_derivedValMap_1791_, v___x_1821_, v_tail_1795_);
return v___x_1822_;
}
else
{
goto v___jp_1796_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1(lean_object* v___x_1833_, lean_object* v_args_1834_, uint8_t v___x_1835_, lean_object* v_fvarId_1836_, lean_object* v_derivedValMap_1837_, lean_object* v_liveVars_1838_){
_start:
{
lean_object* v___x_1839_; 
v___x_1839_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__0___redArg(v_derivedValMap_1837_, v_fvarId_1836_);
if (lean_obj_tag(v___x_1839_) == 0)
{
return v_liveVars_1838_;
}
else
{
lean_object* v_val_1840_; lean_object* v_children_1841_; lean_object* v___x_1842_; 
v_val_1840_ = lean_ctor_get(v___x_1839_, 0);
lean_inc(v_val_1840_);
lean_dec_ref_known(v___x_1839_, 1);
v_children_1841_ = lean_ctor_get(v_val_1840_, 1);
lean_inc(v_children_1841_);
lean_dec(v_val_1840_);
v___x_1842_ = l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__4(v___x_1833_, v_args_1834_, v___x_1835_, v_derivedValMap_1837_, v_liveVars_1838_, v_children_1841_);
return v___x_1842_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1___boxed(lean_object* v___x_1843_, lean_object* v_args_1844_, lean_object* v___x_1845_, lean_object* v_fvarId_1846_, lean_object* v_derivedValMap_1847_, lean_object* v_liveVars_1848_){
_start:
{
uint8_t v___x_2261__boxed_1849_; lean_object* v_res_1850_; 
v___x_2261__boxed_1849_ = lean_unbox(v___x_1845_);
v_res_1850_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1(v___x_1843_, v_args_1844_, v___x_2261__boxed_1849_, v_fvarId_1846_, v_derivedValMap_1847_, v_liveVars_1848_);
lean_dec(v_derivedValMap_1847_);
lean_dec(v_fvarId_1846_);
lean_dec_ref(v_args_1844_);
lean_dec_ref(v___x_1843_);
return v_res_1850_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__4_spec__7___boxed(lean_object* v___x_1851_, lean_object* v_args_1852_, lean_object* v___x_1853_, lean_object* v_derivedValMap_1854_, lean_object* v_x_1855_, lean_object* v_x_1856_){
_start:
{
uint8_t v___x_2266__boxed_1857_; lean_object* v_res_1858_; 
v___x_2266__boxed_1857_ = lean_unbox(v___x_1853_);
v_res_1858_ = l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__4_spec__7(v___x_1851_, v_args_1852_, v___x_2266__boxed_1857_, v_derivedValMap_1854_, v_x_1855_, v_x_1856_);
lean_dec(v_derivedValMap_1854_);
lean_dec_ref(v_args_1852_);
lean_dec_ref(v___x_1851_);
return v_res_1858_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__4___boxed(lean_object* v___x_1859_, lean_object* v_args_1860_, lean_object* v___x_1861_, lean_object* v_derivedValMap_1862_, lean_object* v_x_1863_, lean_object* v_x_1864_){
_start:
{
uint8_t v___x_2298__boxed_1865_; lean_object* v_res_1866_; 
v___x_2298__boxed_1865_ = lean_unbox(v___x_1861_);
v_res_1866_ = l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__4(v___x_1859_, v_args_1860_, v___x_2298__boxed_1865_, v_derivedValMap_1862_, v_x_1863_, v_x_1864_);
lean_dec(v_derivedValMap_1862_);
lean_dec_ref(v_args_1860_);
lean_dec_ref(v___x_1859_);
return v_res_1866_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1___redArg(lean_object* v_args_1867_, lean_object* v_fvarId_1868_, lean_object* v_a_1869_, lean_object* v_a_1870_){
_start:
{
lean_object* v___x_1872_; lean_object* v_vars_1873_; uint8_t v___x_1874_; 
v___x_1872_ = lean_st_ref_get(v_a_1870_);
v_vars_1873_ = lean_ctor_get(v___x_1872_, 0);
lean_inc_ref(v_vars_1873_);
lean_dec(v___x_1872_);
v___x_1874_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_vars_1873_, v_fvarId_1868_);
lean_dec_ref(v_vars_1873_);
if (v___x_1874_ == 0)
{
lean_object* v_derivedValMap_1875_; lean_object* v___x_1876_; lean_object* v_vars_1877_; lean_object* v_borrows_1878_; lean_object* v___x_1880_; uint8_t v_isShared_1881_; uint8_t v_isSharedCheck_1892_; 
v_derivedValMap_1875_ = lean_ctor_get(v_a_1869_, 2);
v___x_1876_ = lean_st_ref_take(v_a_1870_);
v_vars_1877_ = lean_ctor_get(v___x_1876_, 0);
v_borrows_1878_ = lean_ctor_get(v___x_1876_, 1);
v_isSharedCheck_1892_ = !lean_is_exclusive(v___x_1876_);
if (v_isSharedCheck_1892_ == 0)
{
v___x_1880_ = v___x_1876_;
v_isShared_1881_ = v_isSharedCheck_1892_;
goto v_resetjp_1879_;
}
else
{
lean_inc(v_borrows_1878_);
lean_inc(v_vars_1877_);
lean_dec(v___x_1876_);
v___x_1880_ = lean_box(0);
v_isShared_1881_ = v_isSharedCheck_1892_;
goto v_resetjp_1879_;
}
v_resetjp_1879_:
{
lean_object* v___x_1882_; lean_object* v___x_1883_; lean_object* v___x_1885_; 
v___x_1882_ = lean_box(0);
lean_inc(v_fvarId_1868_);
v___x_1883_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0___redArg(v_vars_1877_, v_fvarId_1868_, v___x_1882_);
if (v_isShared_1881_ == 0)
{
lean_ctor_set(v___x_1880_, 0, v___x_1883_);
v___x_1885_ = v___x_1880_;
goto v_reusejp_1884_;
}
else
{
lean_object* v_reuseFailAlloc_1891_; 
v_reuseFailAlloc_1891_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1891_, 0, v___x_1883_);
lean_ctor_set(v_reuseFailAlloc_1891_, 1, v_borrows_1878_);
v___x_1885_ = v_reuseFailAlloc_1891_;
goto v_reusejp_1884_;
}
v_reusejp_1884_:
{
lean_object* v___x_1886_; lean_object* v___x_1887_; lean_object* v___x_1888_; lean_object* v___x_1889_; lean_object* v___x_1890_; 
v___x_1886_ = lean_st_ref_put(v_a_1870_, v___x_1885_);
v___x_1887_ = lean_st_ref_take(v_a_1870_);
lean_inc(v___x_1887_);
v___x_1888_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1(v___x_1887_, v_args_1867_, v___x_1874_, v_fvarId_1868_, v_derivedValMap_1875_, v___x_1887_);
lean_dec(v_fvarId_1868_);
lean_dec(v___x_1887_);
v___x_1889_ = lean_st_ref_put(v_a_1870_, v___x_1888_);
v___x_1890_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1890_, 0, v___x_1882_);
return v___x_1890_;
}
}
}
else
{
lean_object* v___x_1893_; lean_object* v___x_1894_; 
lean_dec(v_fvarId_1868_);
v___x_1893_ = lean_box(0);
v___x_1894_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1894_, 0, v___x_1893_);
return v___x_1894_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1___redArg___boxed(lean_object* v_args_1895_, lean_object* v_fvarId_1896_, lean_object* v_a_1897_, lean_object* v_a_1898_, lean_object* v_a_1899_){
_start:
{
lean_object* v_res_1900_; 
v_res_1900_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1___redArg(v_args_1895_, v_fvarId_1896_, v_a_1897_, v_a_1898_);
lean_dec(v_a_1898_);
lean_dec_ref(v_a_1897_);
lean_dec_ref(v_args_1895_);
return v_res_1900_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__2(lean_object* v_args_1901_, lean_object* v_as_1902_, size_t v_i_1903_, size_t v_stop_1904_, lean_object* v_b_1905_, lean_object* v___y_1906_, lean_object* v___y_1907_, lean_object* v___y_1908_, lean_object* v___y_1909_, lean_object* v___y_1910_, lean_object* v___y_1911_){
_start:
{
lean_object* v_a_1914_; uint8_t v___x_1918_; 
v___x_1918_ = lean_usize_dec_eq(v_i_1903_, v_stop_1904_);
if (v___x_1918_ == 0)
{
lean_object* v___x_1919_; 
v___x_1919_ = lean_array_uget_borrowed(v_as_1902_, v_i_1903_);
if (lean_obj_tag(v___x_1919_) == 0)
{
lean_object* v___x_1920_; 
v___x_1920_ = lean_box(0);
v_a_1914_ = v___x_1920_;
goto v___jp_1913_;
}
else
{
lean_object* v_fvarId_1921_; lean_object* v___x_1922_; 
v_fvarId_1921_ = lean_ctor_get(v___x_1919_, 0);
lean_inc(v_fvarId_1921_);
v___x_1922_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1___redArg(v_args_1901_, v_fvarId_1921_, v___y_1906_, v___y_1907_);
if (lean_obj_tag(v___x_1922_) == 0)
{
lean_object* v_a_1923_; 
v_a_1923_ = lean_ctor_get(v___x_1922_, 0);
lean_inc(v_a_1923_);
lean_dec_ref_known(v___x_1922_, 1);
v_a_1914_ = v_a_1923_;
goto v___jp_1913_;
}
else
{
return v___x_1922_;
}
}
}
else
{
lean_object* v___x_1924_; 
v___x_1924_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1924_, 0, v_b_1905_);
return v___x_1924_;
}
v___jp_1913_:
{
size_t v___x_1915_; size_t v___x_1916_; 
v___x_1915_ = ((size_t)1ULL);
v___x_1916_ = lean_usize_add(v_i_1903_, v___x_1915_);
v_i_1903_ = v___x_1916_;
v_b_1905_ = v_a_1914_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__2___boxed(lean_object* v_args_1925_, lean_object* v_as_1926_, lean_object* v_i_1927_, lean_object* v_stop_1928_, lean_object* v_b_1929_, lean_object* v___y_1930_, lean_object* v___y_1931_, lean_object* v___y_1932_, lean_object* v___y_1933_, lean_object* v___y_1934_, lean_object* v___y_1935_, lean_object* v___y_1936_){
_start:
{
size_t v_i_boxed_1937_; size_t v_stop_boxed_1938_; lean_object* v_res_1939_; 
v_i_boxed_1937_ = lean_unbox_usize(v_i_1927_);
lean_dec(v_i_1927_);
v_stop_boxed_1938_ = lean_unbox_usize(v_stop_1928_);
lean_dec(v_stop_1928_);
v_res_1939_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__2(v_args_1925_, v_as_1926_, v_i_boxed_1937_, v_stop_boxed_1938_, v_b_1929_, v___y_1930_, v___y_1931_, v___y_1932_, v___y_1933_, v___y_1934_, v___y_1935_);
lean_dec(v___y_1935_);
lean_dec_ref(v___y_1934_);
lean_dec(v___y_1933_);
lean_dec_ref(v___y_1932_);
lean_dec(v___y_1931_);
lean_dec_ref(v___y_1930_);
lean_dec_ref(v_as_1926_);
lean_dec_ref(v_args_1925_);
return v_res_1939_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs(lean_object* v_args_1940_, lean_object* v_a_1941_, lean_object* v_a_1942_, lean_object* v_a_1943_, lean_object* v_a_1944_, lean_object* v_a_1945_, lean_object* v_a_1946_){
_start:
{
lean_object* v___x_1948_; lean_object* v___x_1949_; lean_object* v___x_1950_; uint8_t v___x_1951_; 
v___x_1948_ = lean_unsigned_to_nat(0u);
v___x_1949_ = lean_array_get_size(v_args_1940_);
v___x_1950_ = lean_box(0);
v___x_1951_ = lean_nat_dec_lt(v___x_1948_, v___x_1949_);
if (v___x_1951_ == 0)
{
lean_object* v___x_1952_; 
v___x_1952_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1952_, 0, v___x_1950_);
return v___x_1952_;
}
else
{
size_t v___x_1953_; size_t v___x_1954_; lean_object* v___x_1955_; 
v___x_1953_ = ((size_t)0ULL);
v___x_1954_ = lean_usize_of_nat(v___x_1949_);
v___x_1955_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__2(v_args_1940_, v_args_1940_, v___x_1953_, v___x_1954_, v___x_1950_, v_a_1941_, v_a_1942_, v_a_1943_, v_a_1944_, v_a_1945_, v_a_1946_);
return v___x_1955_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs___boxed(lean_object* v_args_1956_, lean_object* v_a_1957_, lean_object* v_a_1958_, lean_object* v_a_1959_, lean_object* v_a_1960_, lean_object* v_a_1961_, lean_object* v_a_1962_, lean_object* v_a_1963_){
_start:
{
lean_object* v_res_1964_; 
v_res_1964_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs(v_args_1956_, v_a_1957_, v_a_1958_, v_a_1959_, v_a_1960_, v_a_1961_, v_a_1962_);
lean_dec(v_a_1962_);
lean_dec_ref(v_a_1961_);
lean_dec(v_a_1960_);
lean_dec_ref(v_a_1959_);
lean_dec(v_a_1958_);
lean_dec_ref(v_a_1957_);
lean_dec_ref(v_args_1956_);
return v_res_1964_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1(lean_object* v_args_1965_, lean_object* v_fvarId_1966_, lean_object* v_a_1967_, lean_object* v_a_1968_, lean_object* v_a_1969_, lean_object* v_a_1970_, lean_object* v_a_1971_, lean_object* v_a_1972_){
_start:
{
lean_object* v___x_1974_; 
v___x_1974_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1___redArg(v_args_1965_, v_fvarId_1966_, v_a_1967_, v_a_1968_);
return v___x_1974_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1___boxed(lean_object* v_args_1975_, lean_object* v_fvarId_1976_, lean_object* v_a_1977_, lean_object* v_a_1978_, lean_object* v_a_1979_, lean_object* v_a_1980_, lean_object* v_a_1981_, lean_object* v_a_1982_, lean_object* v_a_1983_){
_start:
{
lean_object* v_res_1984_; 
v_res_1984_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1(v_args_1975_, v_fvarId_1976_, v_a_1977_, v_a_1978_, v_a_1979_, v_a_1980_, v_a_1981_, v_a_1982_);
lean_dec(v_a_1982_);
lean_dec_ref(v_a_1981_);
lean_dec(v_a_1980_);
lean_dec_ref(v_a_1979_);
lean_dec(v_a_1978_);
lean_dec_ref(v_a_1977_);
lean_dec_ref(v_args_1975_);
return v_res_1984_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__0(void){
_start:
{
lean_object* v___x_1985_; 
v___x_1985_ = l_instMonadEIO___redArg();
return v___x_1985_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1(lean_object* v_msg_1990_, lean_object* v___y_1991_, lean_object* v___y_1992_, lean_object* v___y_1993_, lean_object* v___y_1994_, lean_object* v___y_1995_, lean_object* v___y_1996_){
_start:
{
lean_object* v___x_1998_; lean_object* v___x_1999_; lean_object* v_toApplicative_2000_; lean_object* v___x_2002_; uint8_t v_isShared_2003_; uint8_t v_isSharedCheck_2063_; 
v___x_1998_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__0);
v___x_1999_ = l_StateRefT_x27_instMonad___redArg(v___x_1998_);
v_toApplicative_2000_ = lean_ctor_get(v___x_1999_, 0);
v_isSharedCheck_2063_ = !lean_is_exclusive(v___x_1999_);
if (v_isSharedCheck_2063_ == 0)
{
lean_object* v_unused_2064_; 
v_unused_2064_ = lean_ctor_get(v___x_1999_, 1);
lean_dec(v_unused_2064_);
v___x_2002_ = v___x_1999_;
v_isShared_2003_ = v_isSharedCheck_2063_;
goto v_resetjp_2001_;
}
else
{
lean_inc(v_toApplicative_2000_);
lean_dec(v___x_1999_);
v___x_2002_ = lean_box(0);
v_isShared_2003_ = v_isSharedCheck_2063_;
goto v_resetjp_2001_;
}
v_resetjp_2001_:
{
lean_object* v_toFunctor_2004_; lean_object* v_toSeq_2005_; lean_object* v_toSeqLeft_2006_; lean_object* v_toSeqRight_2007_; lean_object* v___x_2009_; uint8_t v_isShared_2010_; uint8_t v_isSharedCheck_2061_; 
v_toFunctor_2004_ = lean_ctor_get(v_toApplicative_2000_, 0);
v_toSeq_2005_ = lean_ctor_get(v_toApplicative_2000_, 2);
v_toSeqLeft_2006_ = lean_ctor_get(v_toApplicative_2000_, 3);
v_toSeqRight_2007_ = lean_ctor_get(v_toApplicative_2000_, 4);
v_isSharedCheck_2061_ = !lean_is_exclusive(v_toApplicative_2000_);
if (v_isSharedCheck_2061_ == 0)
{
lean_object* v_unused_2062_; 
v_unused_2062_ = lean_ctor_get(v_toApplicative_2000_, 1);
lean_dec(v_unused_2062_);
v___x_2009_ = v_toApplicative_2000_;
v_isShared_2010_ = v_isSharedCheck_2061_;
goto v_resetjp_2008_;
}
else
{
lean_inc(v_toSeqRight_2007_);
lean_inc(v_toSeqLeft_2006_);
lean_inc(v_toSeq_2005_);
lean_inc(v_toFunctor_2004_);
lean_dec(v_toApplicative_2000_);
v___x_2009_ = lean_box(0);
v_isShared_2010_ = v_isSharedCheck_2061_;
goto v_resetjp_2008_;
}
v_resetjp_2008_:
{
lean_object* v___f_2011_; lean_object* v___f_2012_; lean_object* v___f_2013_; lean_object* v___f_2014_; lean_object* v___x_2015_; lean_object* v___f_2016_; lean_object* v___f_2017_; lean_object* v___f_2018_; lean_object* v___x_2020_; 
v___f_2011_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__1));
v___f_2012_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__2));
lean_inc_ref(v_toFunctor_2004_);
v___f_2013_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2013_, 0, v_toFunctor_2004_);
v___f_2014_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2014_, 0, v_toFunctor_2004_);
v___x_2015_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2015_, 0, v___f_2013_);
lean_ctor_set(v___x_2015_, 1, v___f_2014_);
v___f_2016_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2016_, 0, v_toSeqRight_2007_);
v___f_2017_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2017_, 0, v_toSeqLeft_2006_);
v___f_2018_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2018_, 0, v_toSeq_2005_);
if (v_isShared_2010_ == 0)
{
lean_ctor_set(v___x_2009_, 4, v___f_2016_);
lean_ctor_set(v___x_2009_, 3, v___f_2017_);
lean_ctor_set(v___x_2009_, 2, v___f_2018_);
lean_ctor_set(v___x_2009_, 1, v___f_2011_);
lean_ctor_set(v___x_2009_, 0, v___x_2015_);
v___x_2020_ = v___x_2009_;
goto v_reusejp_2019_;
}
else
{
lean_object* v_reuseFailAlloc_2060_; 
v_reuseFailAlloc_2060_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2060_, 0, v___x_2015_);
lean_ctor_set(v_reuseFailAlloc_2060_, 1, v___f_2011_);
lean_ctor_set(v_reuseFailAlloc_2060_, 2, v___f_2018_);
lean_ctor_set(v_reuseFailAlloc_2060_, 3, v___f_2017_);
lean_ctor_set(v_reuseFailAlloc_2060_, 4, v___f_2016_);
v___x_2020_ = v_reuseFailAlloc_2060_;
goto v_reusejp_2019_;
}
v_reusejp_2019_:
{
lean_object* v___x_2022_; 
if (v_isShared_2003_ == 0)
{
lean_ctor_set(v___x_2002_, 1, v___f_2012_);
lean_ctor_set(v___x_2002_, 0, v___x_2020_);
v___x_2022_ = v___x_2002_;
goto v_reusejp_2021_;
}
else
{
lean_object* v_reuseFailAlloc_2059_; 
v_reuseFailAlloc_2059_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2059_, 0, v___x_2020_);
lean_ctor_set(v_reuseFailAlloc_2059_, 1, v___f_2012_);
v___x_2022_ = v_reuseFailAlloc_2059_;
goto v_reusejp_2021_;
}
v_reusejp_2021_:
{
lean_object* v___x_2023_; lean_object* v_toApplicative_2024_; lean_object* v___x_2026_; uint8_t v_isShared_2027_; uint8_t v_isSharedCheck_2057_; 
v___x_2023_ = l_StateRefT_x27_instMonad___redArg(v___x_2022_);
v_toApplicative_2024_ = lean_ctor_get(v___x_2023_, 0);
v_isSharedCheck_2057_ = !lean_is_exclusive(v___x_2023_);
if (v_isSharedCheck_2057_ == 0)
{
lean_object* v_unused_2058_; 
v_unused_2058_ = lean_ctor_get(v___x_2023_, 1);
lean_dec(v_unused_2058_);
v___x_2026_ = v___x_2023_;
v_isShared_2027_ = v_isSharedCheck_2057_;
goto v_resetjp_2025_;
}
else
{
lean_inc(v_toApplicative_2024_);
lean_dec(v___x_2023_);
v___x_2026_ = lean_box(0);
v_isShared_2027_ = v_isSharedCheck_2057_;
goto v_resetjp_2025_;
}
v_resetjp_2025_:
{
lean_object* v_toFunctor_2028_; lean_object* v_toSeq_2029_; lean_object* v_toSeqLeft_2030_; lean_object* v_toSeqRight_2031_; lean_object* v___x_2033_; uint8_t v_isShared_2034_; uint8_t v_isSharedCheck_2055_; 
v_toFunctor_2028_ = lean_ctor_get(v_toApplicative_2024_, 0);
v_toSeq_2029_ = lean_ctor_get(v_toApplicative_2024_, 2);
v_toSeqLeft_2030_ = lean_ctor_get(v_toApplicative_2024_, 3);
v_toSeqRight_2031_ = lean_ctor_get(v_toApplicative_2024_, 4);
v_isSharedCheck_2055_ = !lean_is_exclusive(v_toApplicative_2024_);
if (v_isSharedCheck_2055_ == 0)
{
lean_object* v_unused_2056_; 
v_unused_2056_ = lean_ctor_get(v_toApplicative_2024_, 1);
lean_dec(v_unused_2056_);
v___x_2033_ = v_toApplicative_2024_;
v_isShared_2034_ = v_isSharedCheck_2055_;
goto v_resetjp_2032_;
}
else
{
lean_inc(v_toSeqRight_2031_);
lean_inc(v_toSeqLeft_2030_);
lean_inc(v_toSeq_2029_);
lean_inc(v_toFunctor_2028_);
lean_dec(v_toApplicative_2024_);
v___x_2033_ = lean_box(0);
v_isShared_2034_ = v_isSharedCheck_2055_;
goto v_resetjp_2032_;
}
v_resetjp_2032_:
{
lean_object* v___f_2035_; lean_object* v___f_2036_; lean_object* v___f_2037_; lean_object* v___f_2038_; lean_object* v___x_2039_; lean_object* v___f_2040_; lean_object* v___f_2041_; lean_object* v___f_2042_; lean_object* v___x_2044_; 
v___f_2035_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__3));
v___f_2036_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__4));
lean_inc_ref(v_toFunctor_2028_);
v___f_2037_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2037_, 0, v_toFunctor_2028_);
v___f_2038_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2038_, 0, v_toFunctor_2028_);
v___x_2039_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2039_, 0, v___f_2037_);
lean_ctor_set(v___x_2039_, 1, v___f_2038_);
v___f_2040_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2040_, 0, v_toSeqRight_2031_);
v___f_2041_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2041_, 0, v_toSeqLeft_2030_);
v___f_2042_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2042_, 0, v_toSeq_2029_);
if (v_isShared_2034_ == 0)
{
lean_ctor_set(v___x_2033_, 4, v___f_2040_);
lean_ctor_set(v___x_2033_, 3, v___f_2041_);
lean_ctor_set(v___x_2033_, 2, v___f_2042_);
lean_ctor_set(v___x_2033_, 1, v___f_2035_);
lean_ctor_set(v___x_2033_, 0, v___x_2039_);
v___x_2044_ = v___x_2033_;
goto v_reusejp_2043_;
}
else
{
lean_object* v_reuseFailAlloc_2054_; 
v_reuseFailAlloc_2054_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2054_, 0, v___x_2039_);
lean_ctor_set(v_reuseFailAlloc_2054_, 1, v___f_2035_);
lean_ctor_set(v_reuseFailAlloc_2054_, 2, v___f_2042_);
lean_ctor_set(v_reuseFailAlloc_2054_, 3, v___f_2041_);
lean_ctor_set(v_reuseFailAlloc_2054_, 4, v___f_2040_);
v___x_2044_ = v_reuseFailAlloc_2054_;
goto v_reusejp_2043_;
}
v_reusejp_2043_:
{
lean_object* v___x_2046_; 
if (v_isShared_2027_ == 0)
{
lean_ctor_set(v___x_2026_, 1, v___f_2036_);
lean_ctor_set(v___x_2026_, 0, v___x_2044_);
v___x_2046_ = v___x_2026_;
goto v_reusejp_2045_;
}
else
{
lean_object* v_reuseFailAlloc_2053_; 
v_reuseFailAlloc_2053_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2053_, 0, v___x_2044_);
lean_ctor_set(v_reuseFailAlloc_2053_, 1, v___f_2036_);
v___x_2046_ = v_reuseFailAlloc_2053_;
goto v_reusejp_2045_;
}
v_reusejp_2045_:
{
lean_object* v___x_2047_; lean_object* v___x_2048_; lean_object* v___x_2049_; lean_object* v___f_2050_; lean_object* v___x_1110__overap_2051_; lean_object* v___x_2052_; 
v___x_2047_ = l_StateRefT_x27_instMonad___redArg(v___x_2046_);
v___x_2048_ = lean_box(0);
v___x_2049_ = l_instInhabitedOfMonad___redArg(v___x_2047_, v___x_2048_);
v___f_2050_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2050_, 0, v___x_2049_);
v___x_1110__overap_2051_ = lean_panic_fn_borrowed(v___f_2050_, v_msg_1990_);
lean_dec_ref(v___f_2050_);
lean_inc(v___y_1996_);
lean_inc_ref(v___y_1995_);
lean_inc(v___y_1994_);
lean_inc_ref(v___y_1993_);
lean_inc(v___y_1992_);
lean_inc_ref(v___y_1991_);
v___x_2052_ = lean_apply_7(v___x_1110__overap_2051_, v___y_1991_, v___y_1992_, v___y_1993_, v___y_1994_, v___y_1995_, v___y_1996_, lean_box(0));
return v___x_2052_;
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
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___boxed(lean_object* v_msg_2065_, lean_object* v___y_2066_, lean_object* v___y_2067_, lean_object* v___y_2068_, lean_object* v___y_2069_, lean_object* v___y_2070_, lean_object* v___y_2071_, lean_object* v___y_2072_){
_start:
{
lean_object* v_res_2073_; 
v_res_2073_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1(v_msg_2065_, v___y_2066_, v___y_2067_, v___y_2068_, v___y_2069_, v___y_2070_, v___y_2071_);
lean_dec(v___y_2071_);
lean_dec_ref(v___y_2070_);
lean_dec(v___y_2069_);
lean_dec_ref(v___y_2068_);
lean_dec(v___y_2067_);
lean_dec_ref(v___y_2066_);
return v_res_2073_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0_spec__2_spec__3(lean_object* v___x_2074_, uint8_t v___x_2075_, lean_object* v_derivedValMap_2076_, lean_object* v_x_2077_, lean_object* v_x_2078_){
_start:
{
if (lean_obj_tag(v_x_2078_) == 0)
{
return v_x_2077_;
}
else
{
lean_object* v_head_2079_; lean_object* v_tail_2080_; lean_object* v_cinfo_2100_; lean_object* v_parents_2101_; lean_object* v___x_2102_; lean_object* v___x_2103_; uint8_t v___x_2104_; 
v_head_2079_ = lean_ctor_get(v_x_2078_, 0);
lean_inc(v_head_2079_);
v_tail_2080_ = lean_ctor_get(v_x_2078_, 1);
lean_inc(v_tail_2080_);
lean_dec_ref_known(v_x_2078_, 2);
v_cinfo_2100_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2(v_derivedValMap_2076_, v_head_2079_);
v_parents_2101_ = lean_ctor_get(v_cinfo_2100_, 0);
lean_inc_ref(v_parents_2101_);
lean_dec_ref(v_cinfo_2100_);
v___x_2102_ = lean_unsigned_to_nat(0u);
v___x_2103_ = lean_array_get_size(v_parents_2101_);
v___x_2104_ = lean_nat_dec_lt(v___x_2102_, v___x_2103_);
if (v___x_2104_ == 0)
{
lean_dec_ref(v_parents_2101_);
goto v___jp_2095_;
}
else
{
size_t v___x_2105_; size_t v___x_2106_; uint8_t v___x_2107_; 
v___x_2105_ = ((size_t)0ULL);
v___x_2106_ = lean_usize_of_nat(v___x_2103_);
v___x_2107_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__3(v_x_2077_, v_parents_2101_, v___x_2105_, v___x_2106_);
lean_dec_ref(v_parents_2101_);
if (v___x_2107_ == 0)
{
goto v___jp_2095_;
}
else
{
lean_object* v___x_2108_; 
v___x_2108_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0(v___x_2074_, v___x_2075_, v_head_2079_, v_derivedValMap_2076_, v_x_2077_);
lean_dec(v_head_2079_);
v_x_2077_ = v___x_2108_;
v_x_2078_ = v_tail_2080_;
goto _start;
}
}
v___jp_2081_:
{
lean_object* v_vars_2082_; lean_object* v_borrows_2083_; lean_object* v___x_2085_; uint8_t v_isShared_2086_; uint8_t v_isSharedCheck_2094_; 
v_vars_2082_ = lean_ctor_get(v_x_2077_, 0);
v_borrows_2083_ = lean_ctor_get(v_x_2077_, 1);
v_isSharedCheck_2094_ = !lean_is_exclusive(v_x_2077_);
if (v_isSharedCheck_2094_ == 0)
{
v___x_2085_ = v_x_2077_;
v_isShared_2086_ = v_isSharedCheck_2094_;
goto v_resetjp_2084_;
}
else
{
lean_inc(v_borrows_2083_);
lean_inc(v_vars_2082_);
lean_dec(v_x_2077_);
v___x_2085_ = lean_box(0);
v_isShared_2086_ = v_isSharedCheck_2094_;
goto v_resetjp_2084_;
}
v_resetjp_2084_:
{
lean_object* v___x_2087_; lean_object* v___x_2088_; lean_object* v___x_2090_; 
v___x_2087_ = lean_box(0);
lean_inc(v_head_2079_);
v___x_2088_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0___redArg(v_borrows_2083_, v_head_2079_, v___x_2087_);
if (v_isShared_2086_ == 0)
{
lean_ctor_set(v___x_2085_, 1, v___x_2088_);
v___x_2090_ = v___x_2085_;
goto v_reusejp_2089_;
}
else
{
lean_object* v_reuseFailAlloc_2093_; 
v_reuseFailAlloc_2093_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2093_, 0, v_vars_2082_);
lean_ctor_set(v_reuseFailAlloc_2093_, 1, v___x_2088_);
v___x_2090_ = v_reuseFailAlloc_2093_;
goto v_reusejp_2089_;
}
v_reusejp_2089_:
{
lean_object* v___x_2091_; 
v___x_2091_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0(v___x_2074_, v___x_2075_, v_head_2079_, v_derivedValMap_2076_, v___x_2090_);
lean_dec(v_head_2079_);
v_x_2077_ = v___x_2091_;
v_x_2078_ = v_tail_2080_;
goto _start;
}
}
}
v___jp_2095_:
{
lean_object* v_vars_2096_; uint8_t v___x_2097_; 
v_vars_2096_ = lean_ctor_get(v___x_2074_, 0);
v___x_2097_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_vars_2096_, v_head_2079_);
if (v___x_2097_ == 0)
{
goto v___jp_2081_;
}
else
{
if (v___x_2075_ == 0)
{
lean_object* v___x_2098_; 
v___x_2098_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0(v___x_2074_, v___x_2075_, v_head_2079_, v_derivedValMap_2076_, v_x_2077_);
lean_dec(v_head_2079_);
v_x_2077_ = v___x_2098_;
v_x_2078_ = v_tail_2080_;
goto _start;
}
else
{
goto v___jp_2081_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0_spec__2(lean_object* v___x_2110_, uint8_t v___x_2111_, lean_object* v_derivedValMap_2112_, lean_object* v_x_2113_, lean_object* v_x_2114_){
_start:
{
if (lean_obj_tag(v_x_2114_) == 0)
{
return v_x_2113_;
}
else
{
lean_object* v_head_2115_; lean_object* v_tail_2116_; lean_object* v_cinfo_2136_; lean_object* v_parents_2137_; lean_object* v___x_2138_; lean_object* v___x_2139_; uint8_t v___x_2140_; 
v_head_2115_ = lean_ctor_get(v_x_2114_, 0);
lean_inc(v_head_2115_);
v_tail_2116_ = lean_ctor_get(v_x_2114_, 1);
lean_inc(v_tail_2116_);
lean_dec_ref_known(v_x_2114_, 2);
v_cinfo_2136_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2(v_derivedValMap_2112_, v_head_2115_);
v_parents_2137_ = lean_ctor_get(v_cinfo_2136_, 0);
lean_inc_ref(v_parents_2137_);
lean_dec_ref(v_cinfo_2136_);
v___x_2138_ = lean_unsigned_to_nat(0u);
v___x_2139_ = lean_array_get_size(v_parents_2137_);
v___x_2140_ = lean_nat_dec_lt(v___x_2138_, v___x_2139_);
if (v___x_2140_ == 0)
{
lean_dec_ref(v_parents_2137_);
goto v___jp_2131_;
}
else
{
size_t v___x_2141_; size_t v___x_2142_; uint8_t v___x_2143_; 
v___x_2141_ = ((size_t)0ULL);
v___x_2142_ = lean_usize_of_nat(v___x_2139_);
v___x_2143_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__3(v_x_2113_, v_parents_2137_, v___x_2141_, v___x_2142_);
lean_dec_ref(v_parents_2137_);
if (v___x_2143_ == 0)
{
goto v___jp_2131_;
}
else
{
lean_object* v___x_2144_; lean_object* v___x_2145_; 
v___x_2144_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0(v___x_2110_, v___x_2111_, v_head_2115_, v_derivedValMap_2112_, v_x_2113_);
lean_dec(v_head_2115_);
v___x_2145_ = l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0_spec__2_spec__3(v___x_2110_, v___x_2111_, v_derivedValMap_2112_, v___x_2144_, v_tail_2116_);
return v___x_2145_;
}
}
v___jp_2117_:
{
lean_object* v_vars_2118_; lean_object* v_borrows_2119_; lean_object* v___x_2121_; uint8_t v_isShared_2122_; uint8_t v_isSharedCheck_2130_; 
v_vars_2118_ = lean_ctor_get(v_x_2113_, 0);
v_borrows_2119_ = lean_ctor_get(v_x_2113_, 1);
v_isSharedCheck_2130_ = !lean_is_exclusive(v_x_2113_);
if (v_isSharedCheck_2130_ == 0)
{
v___x_2121_ = v_x_2113_;
v_isShared_2122_ = v_isSharedCheck_2130_;
goto v_resetjp_2120_;
}
else
{
lean_inc(v_borrows_2119_);
lean_inc(v_vars_2118_);
lean_dec(v_x_2113_);
v___x_2121_ = lean_box(0);
v_isShared_2122_ = v_isSharedCheck_2130_;
goto v_resetjp_2120_;
}
v_resetjp_2120_:
{
lean_object* v___x_2123_; lean_object* v___x_2124_; lean_object* v___x_2126_; 
v___x_2123_ = lean_box(0);
lean_inc(v_head_2115_);
v___x_2124_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0___redArg(v_borrows_2119_, v_head_2115_, v___x_2123_);
if (v_isShared_2122_ == 0)
{
lean_ctor_set(v___x_2121_, 1, v___x_2124_);
v___x_2126_ = v___x_2121_;
goto v_reusejp_2125_;
}
else
{
lean_object* v_reuseFailAlloc_2129_; 
v_reuseFailAlloc_2129_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2129_, 0, v_vars_2118_);
lean_ctor_set(v_reuseFailAlloc_2129_, 1, v___x_2124_);
v___x_2126_ = v_reuseFailAlloc_2129_;
goto v_reusejp_2125_;
}
v_reusejp_2125_:
{
lean_object* v___x_2127_; lean_object* v___x_2128_; 
v___x_2127_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0(v___x_2110_, v___x_2111_, v_head_2115_, v_derivedValMap_2112_, v___x_2126_);
lean_dec(v_head_2115_);
v___x_2128_ = l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0_spec__2_spec__3(v___x_2110_, v___x_2111_, v_derivedValMap_2112_, v___x_2127_, v_tail_2116_);
return v___x_2128_;
}
}
}
v___jp_2131_:
{
lean_object* v_vars_2132_; uint8_t v___x_2133_; 
v_vars_2132_ = lean_ctor_get(v___x_2110_, 0);
v___x_2133_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_vars_2132_, v_head_2115_);
if (v___x_2133_ == 0)
{
goto v___jp_2117_;
}
else
{
if (v___x_2111_ == 0)
{
lean_object* v___x_2134_; lean_object* v___x_2135_; 
v___x_2134_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0(v___x_2110_, v___x_2111_, v_head_2115_, v_derivedValMap_2112_, v_x_2113_);
lean_dec(v_head_2115_);
v___x_2135_ = l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0_spec__2_spec__3(v___x_2110_, v___x_2111_, v_derivedValMap_2112_, v___x_2134_, v_tail_2116_);
return v___x_2135_;
}
else
{
goto v___jp_2117_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0(lean_object* v___x_2146_, uint8_t v___x_2147_, lean_object* v_fvarId_2148_, lean_object* v_derivedValMap_2149_, lean_object* v_liveVars_2150_){
_start:
{
lean_object* v___x_2151_; 
v___x_2151_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__0___redArg(v_derivedValMap_2149_, v_fvarId_2148_);
if (lean_obj_tag(v___x_2151_) == 0)
{
return v_liveVars_2150_;
}
else
{
lean_object* v_val_2152_; lean_object* v_children_2153_; lean_object* v___x_2154_; 
v_val_2152_ = lean_ctor_get(v___x_2151_, 0);
lean_inc(v_val_2152_);
lean_dec_ref_known(v___x_2151_, 1);
v_children_2153_ = lean_ctor_get(v_val_2152_, 1);
lean_inc(v_children_2153_);
lean_dec(v_val_2152_);
v___x_2154_ = l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0_spec__2(v___x_2146_, v___x_2147_, v_derivedValMap_2149_, v_liveVars_2150_, v_children_2153_);
return v___x_2154_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0___boxed(lean_object* v___x_2155_, lean_object* v___x_2156_, lean_object* v_fvarId_2157_, lean_object* v_derivedValMap_2158_, lean_object* v_liveVars_2159_){
_start:
{
uint8_t v___x_1721__boxed_2160_; lean_object* v_res_2161_; 
v___x_1721__boxed_2160_ = lean_unbox(v___x_2156_);
v_res_2161_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0(v___x_2155_, v___x_1721__boxed_2160_, v_fvarId_2157_, v_derivedValMap_2158_, v_liveVars_2159_);
lean_dec(v_derivedValMap_2158_);
lean_dec(v_fvarId_2157_);
lean_dec_ref(v___x_2155_);
return v_res_2161_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0_spec__2_spec__3___boxed(lean_object* v___x_2162_, lean_object* v___x_2163_, lean_object* v_derivedValMap_2164_, lean_object* v_x_2165_, lean_object* v_x_2166_){
_start:
{
uint8_t v___x_1726__boxed_2167_; lean_object* v_res_2168_; 
v___x_1726__boxed_2167_ = lean_unbox(v___x_2163_);
v_res_2168_ = l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0_spec__2_spec__3(v___x_2162_, v___x_1726__boxed_2167_, v_derivedValMap_2164_, v_x_2165_, v_x_2166_);
lean_dec(v_derivedValMap_2164_);
lean_dec_ref(v___x_2162_);
return v_res_2168_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0_spec__2___boxed(lean_object* v___x_2169_, lean_object* v___x_2170_, lean_object* v_derivedValMap_2171_, lean_object* v_x_2172_, lean_object* v_x_2173_){
_start:
{
uint8_t v___x_1750__boxed_2174_; lean_object* v_res_2175_; 
v___x_1750__boxed_2174_ = lean_unbox(v___x_2170_);
v_res_2175_ = l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0_spec__2(v___x_2169_, v___x_1750__boxed_2174_, v_derivedValMap_2171_, v_x_2172_, v_x_2173_);
lean_dec(v_derivedValMap_2171_);
lean_dec_ref(v___x_2169_);
return v_res_2175_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(lean_object* v_fvarId_2176_, lean_object* v_a_2177_, lean_object* v_a_2178_){
_start:
{
lean_object* v___x_2180_; lean_object* v_vars_2181_; uint8_t v___x_2182_; 
v___x_2180_ = lean_st_ref_get(v_a_2178_);
v_vars_2181_ = lean_ctor_get(v___x_2180_, 0);
lean_inc_ref(v_vars_2181_);
lean_dec(v___x_2180_);
v___x_2182_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_vars_2181_, v_fvarId_2176_);
lean_dec_ref(v_vars_2181_);
if (v___x_2182_ == 0)
{
lean_object* v_derivedValMap_2183_; lean_object* v___x_2184_; lean_object* v_vars_2185_; lean_object* v_borrows_2186_; lean_object* v___x_2188_; uint8_t v_isShared_2189_; uint8_t v_isSharedCheck_2200_; 
v_derivedValMap_2183_ = lean_ctor_get(v_a_2177_, 2);
v___x_2184_ = lean_st_ref_take(v_a_2178_);
v_vars_2185_ = lean_ctor_get(v___x_2184_, 0);
v_borrows_2186_ = lean_ctor_get(v___x_2184_, 1);
v_isSharedCheck_2200_ = !lean_is_exclusive(v___x_2184_);
if (v_isSharedCheck_2200_ == 0)
{
v___x_2188_ = v___x_2184_;
v_isShared_2189_ = v_isSharedCheck_2200_;
goto v_resetjp_2187_;
}
else
{
lean_inc(v_borrows_2186_);
lean_inc(v_vars_2185_);
lean_dec(v___x_2184_);
v___x_2188_ = lean_box(0);
v_isShared_2189_ = v_isSharedCheck_2200_;
goto v_resetjp_2187_;
}
v_resetjp_2187_:
{
lean_object* v___x_2190_; lean_object* v___x_2191_; lean_object* v___x_2193_; 
v___x_2190_ = lean_box(0);
lean_inc(v_fvarId_2176_);
v___x_2191_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0___redArg(v_vars_2185_, v_fvarId_2176_, v___x_2190_);
if (v_isShared_2189_ == 0)
{
lean_ctor_set(v___x_2188_, 0, v___x_2191_);
v___x_2193_ = v___x_2188_;
goto v_reusejp_2192_;
}
else
{
lean_object* v_reuseFailAlloc_2199_; 
v_reuseFailAlloc_2199_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2199_, 0, v___x_2191_);
lean_ctor_set(v_reuseFailAlloc_2199_, 1, v_borrows_2186_);
v___x_2193_ = v_reuseFailAlloc_2199_;
goto v_reusejp_2192_;
}
v_reusejp_2192_:
{
lean_object* v___x_2194_; lean_object* v___x_2195_; lean_object* v___x_2196_; lean_object* v___x_2197_; lean_object* v___x_2198_; 
v___x_2194_ = lean_st_ref_put(v_a_2178_, v___x_2193_);
v___x_2195_ = lean_st_ref_take(v_a_2178_);
lean_inc(v___x_2195_);
v___x_2196_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0_spec__0(v___x_2195_, v___x_2182_, v_fvarId_2176_, v_derivedValMap_2183_, v___x_2195_);
lean_dec(v_fvarId_2176_);
lean_dec(v___x_2195_);
v___x_2197_ = lean_st_ref_put(v_a_2178_, v___x_2196_);
v___x_2198_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2198_, 0, v___x_2190_);
return v___x_2198_;
}
}
}
else
{
lean_object* v___x_2201_; lean_object* v___x_2202_; 
lean_dec(v_fvarId_2176_);
v___x_2201_ = lean_box(0);
v___x_2202_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2202_, 0, v___x_2201_);
return v___x_2202_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg___boxed(lean_object* v_fvarId_2203_, lean_object* v_a_2204_, lean_object* v_a_2205_, lean_object* v_a_2206_){
_start:
{
lean_object* v_res_2207_; 
v_res_2207_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(v_fvarId_2203_, v_a_2204_, v_a_2205_);
lean_dec(v_a_2205_);
lean_dec_ref(v_a_2204_);
return v_res_2207_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue___closed__1(void){
_start:
{
lean_object* v___x_2209_; lean_object* v___x_2210_; lean_object* v___x_2211_; lean_object* v___x_2212_; lean_object* v___x_2213_; lean_object* v___x_2214_; 
v___x_2209_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go___closed__2));
v___x_2210_ = lean_unsigned_to_nat(20u);
v___x_2211_ = lean_unsigned_to_nat(343u);
v___x_2212_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue___closed__0));
v___x_2213_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go___closed__0));
v___x_2214_ = l_mkPanicMessageWithDecl(v___x_2213_, v___x_2212_, v___x_2211_, v___x_2210_, v___x_2209_);
return v___x_2214_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue(lean_object* v_value_2215_, lean_object* v_a_2216_, lean_object* v_a_2217_, lean_object* v_a_2218_, lean_object* v_a_2219_, lean_object* v_a_2220_, lean_object* v_a_2221_){
_start:
{
switch(lean_obj_tag(v_value_2215_))
{
case 4:
{
lean_object* v_fvarId_2223_; lean_object* v_args_2224_; lean_object* v___x_2225_; lean_object* v___x_2226_; 
v_fvarId_2223_ = lean_ctor_get(v_value_2215_, 0);
lean_inc(v_fvarId_2223_);
v_args_2224_ = lean_ctor_get(v_value_2215_, 1);
lean_inc_ref(v_args_2224_);
lean_dec_ref_known(v_value_2215_, 2);
v___x_2225_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(v_fvarId_2223_, v_a_2216_, v_a_2217_);
lean_dec_ref(v___x_2225_);
v___x_2226_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs(v_args_2224_, v_a_2216_, v_a_2217_, v_a_2218_, v_a_2219_, v_a_2220_, v_a_2221_);
lean_dec_ref(v_args_2224_);
return v___x_2226_;
}
case 5:
{
lean_object* v_args_2227_; lean_object* v___x_2228_; 
v_args_2227_ = lean_ctor_get(v_value_2215_, 1);
lean_inc_ref(v_args_2227_);
lean_dec_ref_known(v_value_2215_, 2);
v___x_2228_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs(v_args_2227_, v_a_2216_, v_a_2217_, v_a_2218_, v_a_2219_, v_a_2220_, v_a_2221_);
lean_dec_ref(v_args_2227_);
return v___x_2228_;
}
case 6:
{
lean_object* v_var_2229_; lean_object* v___x_2230_; 
v_var_2229_ = lean_ctor_get(v_value_2215_, 1);
lean_inc(v_var_2229_);
lean_dec_ref_known(v_value_2215_, 2);
v___x_2230_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(v_var_2229_, v_a_2216_, v_a_2217_);
return v___x_2230_;
}
case 7:
{
lean_object* v_var_2231_; lean_object* v___x_2232_; 
v_var_2231_ = lean_ctor_get(v_value_2215_, 1);
lean_inc(v_var_2231_);
lean_dec_ref_known(v_value_2215_, 2);
v___x_2232_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(v_var_2231_, v_a_2216_, v_a_2217_);
return v___x_2232_;
}
case 8:
{
lean_object* v_var_2233_; lean_object* v___x_2234_; 
v_var_2233_ = lean_ctor_get(v_value_2215_, 2);
lean_inc(v_var_2233_);
lean_dec_ref_known(v_value_2215_, 3);
v___x_2234_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(v_var_2233_, v_a_2216_, v_a_2217_);
return v___x_2234_;
}
case 9:
{
lean_object* v_args_2235_; lean_object* v___x_2236_; 
v_args_2235_ = lean_ctor_get(v_value_2215_, 1);
lean_inc_ref(v_args_2235_);
lean_dec_ref_known(v_value_2215_, 2);
v___x_2236_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs(v_args_2235_, v_a_2216_, v_a_2217_, v_a_2218_, v_a_2219_, v_a_2220_, v_a_2221_);
lean_dec_ref(v_args_2235_);
return v___x_2236_;
}
case 10:
{
lean_object* v_args_2237_; lean_object* v___x_2238_; 
v_args_2237_ = lean_ctor_get(v_value_2215_, 1);
lean_inc_ref(v_args_2237_);
lean_dec_ref_known(v_value_2215_, 2);
v___x_2238_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs(v_args_2237_, v_a_2216_, v_a_2217_, v_a_2218_, v_a_2219_, v_a_2220_, v_a_2221_);
lean_dec_ref(v_args_2237_);
return v___x_2238_;
}
case 11:
{
lean_object* v_var_2239_; lean_object* v___x_2240_; 
v_var_2239_ = lean_ctor_get(v_value_2215_, 1);
lean_inc(v_var_2239_);
lean_dec_ref_known(v_value_2215_, 2);
v___x_2240_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(v_var_2239_, v_a_2216_, v_a_2217_);
return v___x_2240_;
}
case 12:
{
lean_object* v_var_2241_; lean_object* v_args_2242_; lean_object* v___x_2243_; lean_object* v___x_2244_; 
v_var_2241_ = lean_ctor_get(v_value_2215_, 0);
lean_inc(v_var_2241_);
v_args_2242_ = lean_ctor_get(v_value_2215_, 2);
lean_inc_ref(v_args_2242_);
lean_dec_ref_known(v_value_2215_, 3);
v___x_2243_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(v_var_2241_, v_a_2216_, v_a_2217_);
lean_dec_ref(v___x_2243_);
v___x_2244_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs(v_args_2242_, v_a_2216_, v_a_2217_, v_a_2218_, v_a_2219_, v_a_2220_, v_a_2221_);
lean_dec_ref(v_args_2242_);
return v___x_2244_;
}
case 13:
{
lean_object* v_fvarId_2245_; lean_object* v___x_2246_; 
v_fvarId_2245_ = lean_ctor_get(v_value_2215_, 1);
lean_inc(v_fvarId_2245_);
lean_dec_ref_known(v_value_2215_, 2);
v___x_2246_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(v_fvarId_2245_, v_a_2216_, v_a_2217_);
return v___x_2246_;
}
case 14:
{
lean_object* v_fvarId_2247_; lean_object* v___x_2248_; 
v_fvarId_2247_ = lean_ctor_get(v_value_2215_, 0);
lean_inc(v_fvarId_2247_);
lean_dec_ref_known(v_value_2215_, 1);
v___x_2248_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(v_fvarId_2247_, v_a_2216_, v_a_2217_);
return v___x_2248_;
}
case 15:
{
lean_object* v___x_2249_; lean_object* v___x_2250_; 
lean_dec_ref_known(v_value_2215_, 1);
v___x_2249_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue___closed__1, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue___closed__1_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue___closed__1);
v___x_2250_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1(v___x_2249_, v_a_2216_, v_a_2217_, v_a_2218_, v_a_2219_, v_a_2220_, v_a_2221_);
return v___x_2250_;
}
default: 
{
lean_object* v___x_2251_; lean_object* v___x_2252_; 
lean_dec(v_value_2215_);
v___x_2251_ = lean_box(0);
v___x_2252_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2252_, 0, v___x_2251_);
return v___x_2252_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue___boxed(lean_object* v_value_2253_, lean_object* v_a_2254_, lean_object* v_a_2255_, lean_object* v_a_2256_, lean_object* v_a_2257_, lean_object* v_a_2258_, lean_object* v_a_2259_, lean_object* v_a_2260_){
_start:
{
lean_object* v_res_2261_; 
v_res_2261_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue(v_value_2253_, v_a_2254_, v_a_2255_, v_a_2256_, v_a_2257_, v_a_2258_, v_a_2259_);
lean_dec(v_a_2259_);
lean_dec_ref(v_a_2258_);
lean_dec(v_a_2257_);
lean_dec_ref(v_a_2256_);
lean_dec(v_a_2255_);
lean_dec_ref(v_a_2254_);
return v_res_2261_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0(lean_object* v_fvarId_2262_, lean_object* v_a_2263_, lean_object* v_a_2264_, lean_object* v_a_2265_, lean_object* v_a_2266_, lean_object* v_a_2267_, lean_object* v_a_2268_){
_start:
{
lean_object* v___x_2270_; 
v___x_2270_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(v_fvarId_2262_, v_a_2263_, v_a_2264_);
return v___x_2270_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___boxed(lean_object* v_fvarId_2271_, lean_object* v_a_2272_, lean_object* v_a_2273_, lean_object* v_a_2274_, lean_object* v_a_2275_, lean_object* v_a_2276_, lean_object* v_a_2277_, lean_object* v_a_2278_){
_start:
{
lean_object* v_res_2279_; 
v_res_2279_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0(v_fvarId_2271_, v_a_2272_, v_a_2273_, v_a_2274_, v_a_2275_, v_a_2276_, v_a_2277_);
lean_dec(v_a_2277_);
lean_dec_ref(v_a_2276_);
lean_dec(v_a_2275_);
lean_dec_ref(v_a_2274_);
lean_dec(v_a_2273_);
lean_dec_ref(v_a_2272_);
return v_res_2279_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_bindVar___redArg(lean_object* v_fvarId_2280_, lean_object* v_a_2281_){
_start:
{
lean_object* v___x_2283_; lean_object* v_vars_2284_; lean_object* v_borrows_2285_; lean_object* v___x_2287_; uint8_t v_isShared_2288_; uint8_t v_isSharedCheck_2299_; 
v___x_2283_ = lean_st_ref_take(v_a_2281_);
v_vars_2284_ = lean_ctor_get(v___x_2283_, 0);
v_borrows_2285_ = lean_ctor_get(v___x_2283_, 1);
v_isSharedCheck_2299_ = !lean_is_exclusive(v___x_2283_);
if (v_isSharedCheck_2299_ == 0)
{
v___x_2287_ = v___x_2283_;
v_isShared_2288_ = v_isSharedCheck_2299_;
goto v_resetjp_2286_;
}
else
{
lean_inc(v_borrows_2285_);
lean_inc(v_vars_2284_);
lean_dec(v___x_2283_);
v___x_2287_ = lean_box(0);
v_isShared_2288_ = v_isSharedCheck_2299_;
goto v_resetjp_2286_;
}
v_resetjp_2286_:
{
lean_object* v___x_2289_; lean_object* v___x_2290_; lean_object* v___x_2291_; lean_object* v_vars_2292_; lean_object* v_borrows_2293_; lean_object* v___x_2295_; 
v___x_2289_ = lean_box(0);
v___x_2290_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__10));
v___x_2291_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__11));
lean_inc(v_fvarId_2280_);
v_vars_2292_ = l_Std_DHashMap_Internal_Raw_u2080_erase___redArg(v___x_2290_, v___x_2291_, v_vars_2284_, v_fvarId_2280_);
v_borrows_2293_ = l_Std_DHashMap_Internal_Raw_u2080_erase___redArg(v___x_2290_, v___x_2291_, v_borrows_2285_, v_fvarId_2280_);
if (v_isShared_2288_ == 0)
{
lean_ctor_set(v___x_2287_, 1, v_borrows_2293_);
lean_ctor_set(v___x_2287_, 0, v_vars_2292_);
v___x_2295_ = v___x_2287_;
goto v_reusejp_2294_;
}
else
{
lean_object* v_reuseFailAlloc_2298_; 
v_reuseFailAlloc_2298_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2298_, 0, v_vars_2292_);
lean_ctor_set(v_reuseFailAlloc_2298_, 1, v_borrows_2293_);
v___x_2295_ = v_reuseFailAlloc_2298_;
goto v_reusejp_2294_;
}
v_reusejp_2294_:
{
lean_object* v___x_2296_; lean_object* v___x_2297_; 
v___x_2296_ = lean_st_ref_put(v_a_2281_, v___x_2295_);
v___x_2297_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2297_, 0, v___x_2289_);
return v___x_2297_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_bindVar___redArg___boxed(lean_object* v_fvarId_2300_, lean_object* v_a_2301_, lean_object* v_a_2302_){
_start:
{
lean_object* v_res_2303_; 
v_res_2303_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_bindVar___redArg(v_fvarId_2300_, v_a_2301_);
lean_dec(v_a_2301_);
return v_res_2303_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_bindVar(lean_object* v_fvarId_2304_, lean_object* v_a_2305_, lean_object* v_a_2306_, lean_object* v_a_2307_, lean_object* v_a_2308_, lean_object* v_a_2309_, lean_object* v_a_2310_){
_start:
{
lean_object* v___x_2312_; lean_object* v_vars_2313_; lean_object* v_borrows_2314_; lean_object* v___x_2316_; uint8_t v_isShared_2317_; uint8_t v_isSharedCheck_2328_; 
v___x_2312_ = lean_st_ref_take(v_a_2306_);
v_vars_2313_ = lean_ctor_get(v___x_2312_, 0);
v_borrows_2314_ = lean_ctor_get(v___x_2312_, 1);
v_isSharedCheck_2328_ = !lean_is_exclusive(v___x_2312_);
if (v_isSharedCheck_2328_ == 0)
{
v___x_2316_ = v___x_2312_;
v_isShared_2317_ = v_isSharedCheck_2328_;
goto v_resetjp_2315_;
}
else
{
lean_inc(v_borrows_2314_);
lean_inc(v_vars_2313_);
lean_dec(v___x_2312_);
v___x_2316_ = lean_box(0);
v_isShared_2317_ = v_isSharedCheck_2328_;
goto v_resetjp_2315_;
}
v_resetjp_2315_:
{
lean_object* v___x_2318_; lean_object* v___x_2319_; lean_object* v___x_2320_; lean_object* v_vars_2321_; lean_object* v_borrows_2322_; lean_object* v___x_2324_; 
v___x_2318_ = lean_box(0);
v___x_2319_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__10));
v___x_2320_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LiveVars_union___closed__11));
lean_inc(v_fvarId_2304_);
v_vars_2321_ = l_Std_DHashMap_Internal_Raw_u2080_erase___redArg(v___x_2319_, v___x_2320_, v_vars_2313_, v_fvarId_2304_);
v_borrows_2322_ = l_Std_DHashMap_Internal_Raw_u2080_erase___redArg(v___x_2319_, v___x_2320_, v_borrows_2314_, v_fvarId_2304_);
if (v_isShared_2317_ == 0)
{
lean_ctor_set(v___x_2316_, 1, v_borrows_2322_);
lean_ctor_set(v___x_2316_, 0, v_vars_2321_);
v___x_2324_ = v___x_2316_;
goto v_reusejp_2323_;
}
else
{
lean_object* v_reuseFailAlloc_2327_; 
v_reuseFailAlloc_2327_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2327_, 0, v_vars_2321_);
lean_ctor_set(v_reuseFailAlloc_2327_, 1, v_borrows_2322_);
v___x_2324_ = v_reuseFailAlloc_2327_;
goto v_reusejp_2323_;
}
v_reusejp_2323_:
{
lean_object* v___x_2325_; lean_object* v___x_2326_; 
v___x_2325_ = lean_st_ref_put(v_a_2306_, v___x_2324_);
v___x_2326_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2326_, 0, v___x_2318_);
return v___x_2326_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_bindVar___boxed(lean_object* v_fvarId_2329_, lean_object* v_a_2330_, lean_object* v_a_2331_, lean_object* v_a_2332_, lean_object* v_a_2333_, lean_object* v_a_2334_, lean_object* v_a_2335_, lean_object* v_a_2336_){
_start:
{
lean_object* v_res_2337_; 
v_res_2337_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_bindVar(v_fvarId_2329_, v_a_2330_, v_a_2331_, v_a_2332_, v_a_2333_, v_a_2334_, v_a_2335_);
lean_dec(v_a_2335_);
lean_dec_ref(v_a_2334_);
lean_dec(v_a_2333_);
lean_dec_ref(v_a_2332_);
lean_dec(v_a_2331_);
lean_dec_ref(v_a_2330_);
return v_res_2337_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0_spec__0_spec__1(lean_object* v_liveVars_2338_, lean_object* v_derivedValMap_2339_, lean_object* v_x_2340_, lean_object* v_x_2341_){
_start:
{
if (lean_obj_tag(v_x_2341_) == 0)
{
return v_x_2340_;
}
else
{
lean_object* v_head_2342_; lean_object* v_tail_2343_; lean_object* v_cinfo_2362_; lean_object* v_parents_2363_; lean_object* v___x_2364_; lean_object* v___x_2365_; uint8_t v___x_2366_; 
v_head_2342_ = lean_ctor_get(v_x_2341_, 0);
lean_inc(v_head_2342_);
v_tail_2343_ = lean_ctor_get(v_x_2341_, 1);
lean_inc(v_tail_2343_);
lean_dec_ref_known(v_x_2341_, 2);
v_cinfo_2362_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2(v_derivedValMap_2339_, v_head_2342_);
v_parents_2363_ = lean_ctor_get(v_cinfo_2362_, 0);
lean_inc_ref(v_parents_2363_);
lean_dec_ref(v_cinfo_2362_);
v___x_2364_ = lean_unsigned_to_nat(0u);
v___x_2365_ = lean_array_get_size(v_parents_2363_);
v___x_2366_ = lean_nat_dec_lt(v___x_2364_, v___x_2365_);
if (v___x_2366_ == 0)
{
lean_dec_ref(v_parents_2363_);
goto v___jp_2344_;
}
else
{
size_t v___x_2367_; size_t v___x_2368_; uint8_t v___x_2369_; 
v___x_2367_ = ((size_t)0ULL);
v___x_2368_ = lean_usize_of_nat(v___x_2365_);
v___x_2369_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__3(v_x_2340_, v_parents_2363_, v___x_2367_, v___x_2368_);
lean_dec_ref(v_parents_2363_);
if (v___x_2369_ == 0)
{
goto v___jp_2344_;
}
else
{
lean_object* v___x_2370_; 
v___x_2370_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0(v_liveVars_2338_, v_head_2342_, v_derivedValMap_2339_, v_x_2340_);
lean_dec(v_head_2342_);
v_x_2340_ = v___x_2370_;
v_x_2341_ = v_tail_2343_;
goto _start;
}
}
v___jp_2344_:
{
lean_object* v_vars_2345_; uint8_t v___x_2346_; 
v_vars_2345_ = lean_ctor_get(v_liveVars_2338_, 0);
v___x_2346_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_vars_2345_, v_head_2342_);
if (v___x_2346_ == 0)
{
lean_object* v_vars_2347_; lean_object* v_borrows_2348_; lean_object* v___x_2350_; uint8_t v_isShared_2351_; uint8_t v_isSharedCheck_2359_; 
v_vars_2347_ = lean_ctor_get(v_x_2340_, 0);
v_borrows_2348_ = lean_ctor_get(v_x_2340_, 1);
v_isSharedCheck_2359_ = !lean_is_exclusive(v_x_2340_);
if (v_isSharedCheck_2359_ == 0)
{
v___x_2350_ = v_x_2340_;
v_isShared_2351_ = v_isSharedCheck_2359_;
goto v_resetjp_2349_;
}
else
{
lean_inc(v_borrows_2348_);
lean_inc(v_vars_2347_);
lean_dec(v_x_2340_);
v___x_2350_ = lean_box(0);
v_isShared_2351_ = v_isSharedCheck_2359_;
goto v_resetjp_2349_;
}
v_resetjp_2349_:
{
lean_object* v___x_2352_; lean_object* v___x_2353_; lean_object* v___x_2355_; 
v___x_2352_ = lean_box(0);
lean_inc(v_head_2342_);
v___x_2353_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0___redArg(v_borrows_2348_, v_head_2342_, v___x_2352_);
if (v_isShared_2351_ == 0)
{
lean_ctor_set(v___x_2350_, 1, v___x_2353_);
v___x_2355_ = v___x_2350_;
goto v_reusejp_2354_;
}
else
{
lean_object* v_reuseFailAlloc_2358_; 
v_reuseFailAlloc_2358_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2358_, 0, v_vars_2347_);
lean_ctor_set(v_reuseFailAlloc_2358_, 1, v___x_2353_);
v___x_2355_ = v_reuseFailAlloc_2358_;
goto v_reusejp_2354_;
}
v_reusejp_2354_:
{
lean_object* v___x_2356_; 
v___x_2356_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0(v_liveVars_2338_, v_head_2342_, v_derivedValMap_2339_, v___x_2355_);
lean_dec(v_head_2342_);
v_x_2340_ = v___x_2356_;
v_x_2341_ = v_tail_2343_;
goto _start;
}
}
}
else
{
lean_object* v___x_2360_; 
v___x_2360_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0(v_liveVars_2338_, v_head_2342_, v_derivedValMap_2339_, v_x_2340_);
lean_dec(v_head_2342_);
v_x_2340_ = v___x_2360_;
v_x_2341_ = v_tail_2343_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0_spec__0(lean_object* v_liveVars_2372_, lean_object* v_derivedValMap_2373_, lean_object* v_x_2374_, lean_object* v_x_2375_){
_start:
{
if (lean_obj_tag(v_x_2375_) == 0)
{
return v_x_2374_;
}
else
{
lean_object* v_head_2376_; lean_object* v_tail_2377_; lean_object* v_cinfo_2396_; lean_object* v_parents_2397_; lean_object* v___x_2398_; lean_object* v___x_2399_; uint8_t v___x_2400_; 
v_head_2376_ = lean_ctor_get(v_x_2375_, 0);
lean_inc(v_head_2376_);
v_tail_2377_ = lean_ctor_get(v_x_2375_, 1);
lean_inc(v_tail_2377_);
lean_dec_ref_known(v_x_2375_, 2);
v_cinfo_2396_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2(v_derivedValMap_2373_, v_head_2376_);
v_parents_2397_ = lean_ctor_get(v_cinfo_2396_, 0);
lean_inc_ref(v_parents_2397_);
lean_dec_ref(v_cinfo_2396_);
v___x_2398_ = lean_unsigned_to_nat(0u);
v___x_2399_ = lean_array_get_size(v_parents_2397_);
v___x_2400_ = lean_nat_dec_lt(v___x_2398_, v___x_2399_);
if (v___x_2400_ == 0)
{
lean_dec_ref(v_parents_2397_);
goto v___jp_2378_;
}
else
{
size_t v___x_2401_; size_t v___x_2402_; uint8_t v___x_2403_; 
v___x_2401_ = ((size_t)0ULL);
v___x_2402_ = lean_usize_of_nat(v___x_2399_);
v___x_2403_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__3(v_x_2374_, v_parents_2397_, v___x_2401_, v___x_2402_);
lean_dec_ref(v_parents_2397_);
if (v___x_2403_ == 0)
{
goto v___jp_2378_;
}
else
{
lean_object* v___x_2404_; lean_object* v___x_2405_; 
v___x_2404_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0(v_liveVars_2372_, v_head_2376_, v_derivedValMap_2373_, v_x_2374_);
lean_dec(v_head_2376_);
v___x_2405_ = l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0_spec__0_spec__1(v_liveVars_2372_, v_derivedValMap_2373_, v___x_2404_, v_tail_2377_);
return v___x_2405_;
}
}
v___jp_2378_:
{
lean_object* v_vars_2379_; uint8_t v___x_2380_; 
v_vars_2379_ = lean_ctor_get(v_liveVars_2372_, 0);
v___x_2380_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_vars_2379_, v_head_2376_);
if (v___x_2380_ == 0)
{
lean_object* v_vars_2381_; lean_object* v_borrows_2382_; lean_object* v___x_2384_; uint8_t v_isShared_2385_; uint8_t v_isSharedCheck_2393_; 
v_vars_2381_ = lean_ctor_get(v_x_2374_, 0);
v_borrows_2382_ = lean_ctor_get(v_x_2374_, 1);
v_isSharedCheck_2393_ = !lean_is_exclusive(v_x_2374_);
if (v_isSharedCheck_2393_ == 0)
{
v___x_2384_ = v_x_2374_;
v_isShared_2385_ = v_isSharedCheck_2393_;
goto v_resetjp_2383_;
}
else
{
lean_inc(v_borrows_2382_);
lean_inc(v_vars_2381_);
lean_dec(v_x_2374_);
v___x_2384_ = lean_box(0);
v_isShared_2385_ = v_isSharedCheck_2393_;
goto v_resetjp_2383_;
}
v_resetjp_2383_:
{
lean_object* v___x_2386_; lean_object* v___x_2387_; lean_object* v___x_2389_; 
v___x_2386_ = lean_box(0);
lean_inc(v_head_2376_);
v___x_2387_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0___redArg(v_borrows_2382_, v_head_2376_, v___x_2386_);
if (v_isShared_2385_ == 0)
{
lean_ctor_set(v___x_2384_, 1, v___x_2387_);
v___x_2389_ = v___x_2384_;
goto v_reusejp_2388_;
}
else
{
lean_object* v_reuseFailAlloc_2392_; 
v_reuseFailAlloc_2392_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2392_, 0, v_vars_2381_);
lean_ctor_set(v_reuseFailAlloc_2392_, 1, v___x_2387_);
v___x_2389_ = v_reuseFailAlloc_2392_;
goto v_reusejp_2388_;
}
v_reusejp_2388_:
{
lean_object* v___x_2390_; lean_object* v___x_2391_; 
v___x_2390_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0(v_liveVars_2372_, v_head_2376_, v_derivedValMap_2373_, v___x_2389_);
lean_dec(v_head_2376_);
v___x_2391_ = l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0_spec__0_spec__1(v_liveVars_2372_, v_derivedValMap_2373_, v___x_2390_, v_tail_2377_);
return v___x_2391_;
}
}
}
else
{
lean_object* v___x_2394_; lean_object* v___x_2395_; 
v___x_2394_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0(v_liveVars_2372_, v_head_2376_, v_derivedValMap_2373_, v_x_2374_);
lean_dec(v_head_2376_);
v___x_2395_ = l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0_spec__0_spec__1(v_liveVars_2372_, v_derivedValMap_2373_, v___x_2394_, v_tail_2377_);
return v___x_2395_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0(lean_object* v_liveVars_2406_, lean_object* v_fvarId_2407_, lean_object* v_derivedValMap_2408_, lean_object* v_liveVars_2409_){
_start:
{
lean_object* v___x_2410_; 
v___x_2410_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__0___redArg(v_derivedValMap_2408_, v_fvarId_2407_);
if (lean_obj_tag(v___x_2410_) == 0)
{
return v_liveVars_2409_;
}
else
{
lean_object* v_val_2411_; lean_object* v_children_2412_; lean_object* v___x_2413_; 
v_val_2411_ = lean_ctor_get(v___x_2410_, 0);
lean_inc(v_val_2411_);
lean_dec_ref_known(v___x_2410_, 1);
v_children_2412_ = lean_ctor_get(v_val_2411_, 1);
lean_inc(v_children_2412_);
lean_dec(v_val_2411_);
v___x_2413_ = l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0_spec__0(v_liveVars_2406_, v_derivedValMap_2408_, v_liveVars_2409_, v_children_2412_);
return v___x_2413_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0___boxed(lean_object* v_liveVars_2414_, lean_object* v_fvarId_2415_, lean_object* v_derivedValMap_2416_, lean_object* v_liveVars_2417_){
_start:
{
lean_object* v_res_2418_; 
v_res_2418_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0(v_liveVars_2414_, v_fvarId_2415_, v_derivedValMap_2416_, v_liveVars_2417_);
lean_dec(v_derivedValMap_2416_);
lean_dec(v_fvarId_2415_);
lean_dec_ref(v_liveVars_2414_);
return v_res_2418_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0_spec__0_spec__1___boxed(lean_object* v_liveVars_2419_, lean_object* v_derivedValMap_2420_, lean_object* v_x_2421_, lean_object* v_x_2422_){
_start:
{
lean_object* v_res_2423_; 
v_res_2423_ = l_List_foldl___at___00List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0_spec__0_spec__1(v_liveVars_2419_, v_derivedValMap_2420_, v_x_2421_, v_x_2422_);
lean_dec(v_derivedValMap_2420_);
lean_dec_ref(v_liveVars_2419_);
return v_res_2423_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0_spec__0___boxed(lean_object* v_liveVars_2424_, lean_object* v_derivedValMap_2425_, lean_object* v_x_2426_, lean_object* v_x_2427_){
_start:
{
lean_object* v_res_2428_; 
v_res_2428_ = l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0_spec__0(v_liveVars_2424_, v_derivedValMap_2425_, v_x_2426_, v_x_2427_);
lean_dec(v_derivedValMap_2425_);
lean_dec_ref(v_liveVars_2424_);
return v_res_2428_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__1_spec__2(lean_object* v_a_2429_, lean_object* v_liveVars_2430_, lean_object* v_x_2431_, lean_object* v_x_2432_){
_start:
{
if (lean_obj_tag(v_x_2432_) == 0)
{
return v_x_2431_;
}
else
{
lean_object* v_key_2433_; lean_object* v_tail_2434_; lean_object* v_derivedValMap_2435_; lean_object* v___x_2436_; 
v_key_2433_ = lean_ctor_get(v_x_2432_, 0);
v_tail_2434_ = lean_ctor_get(v_x_2432_, 2);
v_derivedValMap_2435_ = lean_ctor_get(v_a_2429_, 2);
v___x_2436_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0(v_liveVars_2430_, v_key_2433_, v_derivedValMap_2435_, v_x_2431_);
v_x_2431_ = v___x_2436_;
v_x_2432_ = v_tail_2434_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__1_spec__2___boxed(lean_object* v_a_2438_, lean_object* v_liveVars_2439_, lean_object* v_x_2440_, lean_object* v_x_2441_){
_start:
{
lean_object* v_res_2442_; 
v_res_2442_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__1_spec__2(v_a_2438_, v_liveVars_2439_, v_x_2440_, v_x_2441_);
lean_dec(v_x_2441_);
lean_dec_ref(v_liveVars_2439_);
lean_dec_ref(v_a_2438_);
return v_res_2442_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__1(lean_object* v_a_2443_, lean_object* v_liveVars_2444_, lean_object* v_x_2445_, lean_object* v_x_2446_){
_start:
{
if (lean_obj_tag(v_x_2446_) == 0)
{
return v_x_2445_;
}
else
{
lean_object* v_key_2447_; lean_object* v_tail_2448_; lean_object* v_derivedValMap_2449_; lean_object* v___x_2450_; lean_object* v___x_2451_; 
v_key_2447_ = lean_ctor_get(v_x_2446_, 0);
v_tail_2448_ = lean_ctor_get(v_x_2446_, 2);
v_derivedValMap_2449_ = lean_ctor_get(v_a_2443_, 2);
v___x_2450_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0(v_liveVars_2444_, v_key_2447_, v_derivedValMap_2449_, v_x_2445_);
v___x_2451_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__1_spec__2(v_a_2443_, v_liveVars_2444_, v___x_2450_, v_tail_2448_);
return v___x_2451_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__1___boxed(lean_object* v_a_2452_, lean_object* v_liveVars_2453_, lean_object* v_x_2454_, lean_object* v_x_2455_){
_start:
{
lean_object* v_res_2456_; 
v_res_2456_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__1(v_a_2452_, v_liveVars_2453_, v_x_2454_, v_x_2455_);
lean_dec(v_x_2455_);
lean_dec_ref(v_liveVars_2453_);
lean_dec_ref(v_a_2452_);
return v_res_2456_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__2(lean_object* v_a_2457_, lean_object* v_liveVars_2458_, lean_object* v_as_2459_, size_t v_i_2460_, size_t v_stop_2461_, lean_object* v_b_2462_){
_start:
{
uint8_t v___x_2463_; 
v___x_2463_ = lean_usize_dec_eq(v_i_2460_, v_stop_2461_);
if (v___x_2463_ == 0)
{
lean_object* v___x_2464_; lean_object* v___x_2465_; size_t v___x_2466_; size_t v___x_2467_; 
v___x_2464_ = lean_array_uget_borrowed(v_as_2459_, v_i_2460_);
v___x_2465_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__1(v_a_2457_, v_liveVars_2458_, v_b_2462_, v___x_2464_);
v___x_2466_ = ((size_t)1ULL);
v___x_2467_ = lean_usize_add(v_i_2460_, v___x_2466_);
v_i_2460_ = v___x_2467_;
v_b_2462_ = v___x_2465_;
goto _start;
}
else
{
return v_b_2462_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__2___boxed(lean_object* v_a_2469_, lean_object* v_liveVars_2470_, lean_object* v_as_2471_, lean_object* v_i_2472_, lean_object* v_stop_2473_, lean_object* v_b_2474_){
_start:
{
size_t v_i_boxed_2475_; size_t v_stop_boxed_2476_; lean_object* v_res_2477_; 
v_i_boxed_2475_ = lean_unbox_usize(v_i_2472_);
lean_dec(v_i_2472_);
v_stop_boxed_2476_ = lean_unbox_usize(v_stop_2473_);
lean_dec(v_stop_2473_);
v_res_2477_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__2(v_a_2469_, v_liveVars_2470_, v_as_2471_, v_i_boxed_2475_, v_stop_boxed_2476_, v_b_2474_);
lean_dec_ref(v_as_2471_);
lean_dec_ref(v_liveVars_2470_);
lean_dec_ref(v_a_2469_);
return v_res_2477_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__3(lean_object* v_a_2478_, lean_object* v_liveVars_2479_, lean_object* v_x_2480_, lean_object* v_x_2481_){
_start:
{
if (lean_obj_tag(v_x_2481_) == 0)
{
return v_x_2480_;
}
else
{
lean_object* v_head_2482_; lean_object* v_tail_2483_; lean_object* v_derivedValMap_2484_; lean_object* v_vars_2485_; lean_object* v_borrows_2486_; lean_object* v___x_2488_; uint8_t v_isShared_2489_; uint8_t v_isSharedCheck_2497_; 
v_head_2482_ = lean_ctor_get(v_x_2481_, 0);
lean_inc(v_head_2482_);
v_tail_2483_ = lean_ctor_get(v_x_2481_, 1);
lean_inc(v_tail_2483_);
lean_dec_ref_known(v_x_2481_, 2);
v_derivedValMap_2484_ = lean_ctor_get(v_a_2478_, 2);
v_vars_2485_ = lean_ctor_get(v_x_2480_, 0);
v_borrows_2486_ = lean_ctor_get(v_x_2480_, 1);
v_isSharedCheck_2497_ = !lean_is_exclusive(v_x_2480_);
if (v_isSharedCheck_2497_ == 0)
{
v___x_2488_ = v_x_2480_;
v_isShared_2489_ = v_isSharedCheck_2497_;
goto v_resetjp_2487_;
}
else
{
lean_inc(v_borrows_2486_);
lean_inc(v_vars_2485_);
lean_dec(v_x_2480_);
v___x_2488_ = lean_box(0);
v_isShared_2489_ = v_isSharedCheck_2497_;
goto v_resetjp_2487_;
}
v_resetjp_2487_:
{
lean_object* v___x_2490_; lean_object* v___x_2491_; lean_object* v___x_2493_; 
v___x_2490_ = lean_box(0);
lean_inc(v_head_2482_);
v___x_2491_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0___redArg(v_borrows_2486_, v_head_2482_, v___x_2490_);
if (v_isShared_2489_ == 0)
{
lean_ctor_set(v___x_2488_, 1, v___x_2491_);
v___x_2493_ = v___x_2488_;
goto v_reusejp_2492_;
}
else
{
lean_object* v_reuseFailAlloc_2496_; 
v_reuseFailAlloc_2496_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2496_, 0, v_vars_2485_);
lean_ctor_set(v_reuseFailAlloc_2496_, 1, v___x_2491_);
v___x_2493_ = v_reuseFailAlloc_2496_;
goto v_reusejp_2492_;
}
v_reusejp_2492_:
{
lean_object* v___x_2494_; 
v___x_2494_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__0(v_liveVars_2479_, v_head_2482_, v_derivedValMap_2484_, v___x_2493_);
lean_dec(v_head_2482_);
v_x_2480_ = v___x_2494_;
v_x_2481_ = v_tail_2483_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__3___boxed(lean_object* v_a_2498_, lean_object* v_liveVars_2499_, lean_object* v_x_2500_, lean_object* v_x_2501_){
_start:
{
lean_object* v_res_2502_; 
v_res_2502_ = l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__3(v_a_2498_, v_liveVars_2499_, v_x_2500_, v_x_2501_);
lean_dec_ref(v_liveVars_2499_);
lean_dec_ref(v_a_2498_);
return v_res_2502_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows___redArg(lean_object* v_liveVars_2503_, lean_object* v_a_2504_){
_start:
{
lean_object* v___y_2507_; lean_object* v_unconditionalBorrows_2518_; lean_object* v___x_2519_; lean_object* v_vars_2520_; lean_object* v_buckets_2521_; lean_object* v___x_2522_; lean_object* v___x_2523_; uint8_t v___x_2524_; 
v_unconditionalBorrows_2518_ = lean_ctor_get(v_a_2504_, 1);
lean_inc(v_unconditionalBorrows_2518_);
lean_inc_ref(v_liveVars_2503_);
v___x_2519_ = l_List_foldl___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__3(v_a_2504_, v_liveVars_2503_, v_liveVars_2503_, v_unconditionalBorrows_2518_);
v_vars_2520_ = lean_ctor_get(v_liveVars_2503_, 0);
v_buckets_2521_ = lean_ctor_get(v_vars_2520_, 1);
v___x_2522_ = lean_unsigned_to_nat(0u);
v___x_2523_ = lean_array_get_size(v_buckets_2521_);
v___x_2524_ = lean_nat_dec_lt(v___x_2522_, v___x_2523_);
if (v___x_2524_ == 0)
{
v___y_2507_ = v___x_2519_;
goto v___jp_2506_;
}
else
{
size_t v___x_2525_; size_t v___x_2526_; lean_object* v___x_2527_; 
v___x_2525_ = ((size_t)0ULL);
v___x_2526_ = lean_usize_of_nat(v___x_2523_);
v___x_2527_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__2(v_a_2504_, v_liveVars_2503_, v_buckets_2521_, v___x_2525_, v___x_2526_, v___x_2519_);
v___y_2507_ = v___x_2527_;
goto v___jp_2506_;
}
v___jp_2506_:
{
lean_object* v_borrows_2508_; lean_object* v_buckets_2509_; lean_object* v___x_2510_; lean_object* v___x_2511_; uint8_t v___x_2512_; 
v_borrows_2508_ = lean_ctor_get(v___y_2507_, 1);
v_buckets_2509_ = lean_ctor_get(v_borrows_2508_, 1);
v___x_2510_ = lean_unsigned_to_nat(0u);
v___x_2511_ = lean_array_get_size(v_buckets_2509_);
v___x_2512_ = lean_nat_dec_lt(v___x_2510_, v___x_2511_);
if (v___x_2512_ == 0)
{
lean_object* v___x_2513_; 
lean_dec_ref(v_liveVars_2503_);
v___x_2513_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2513_, 0, v___y_2507_);
return v___x_2513_;
}
else
{
size_t v___x_2514_; size_t v___x_2515_; lean_object* v___x_2516_; lean_object* v___x_2517_; 
lean_inc_ref(v_buckets_2509_);
v___x_2514_ = ((size_t)0ULL);
v___x_2515_ = lean_usize_of_nat(v___x_2511_);
v___x_2516_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows_spec__2(v_a_2504_, v_liveVars_2503_, v_buckets_2509_, v___x_2514_, v___x_2515_, v___y_2507_);
lean_dec_ref(v_buckets_2509_);
lean_dec_ref(v_liveVars_2503_);
v___x_2517_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2517_, 0, v___x_2516_);
return v___x_2517_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows___redArg___boxed(lean_object* v_liveVars_2528_, lean_object* v_a_2529_, lean_object* v_a_2530_){
_start:
{
lean_object* v_res_2531_; 
v_res_2531_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows___redArg(v_liveVars_2528_, v_a_2529_);
lean_dec_ref(v_a_2529_);
return v_res_2531_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows(lean_object* v_liveVars_2532_, lean_object* v_a_2533_, lean_object* v_a_2534_, lean_object* v_a_2535_, lean_object* v_a_2536_, lean_object* v_a_2537_, lean_object* v_a_2538_){
_start:
{
lean_object* v___x_2540_; 
v___x_2540_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows___redArg(v_liveVars_2532_, v_a_2533_);
return v___x_2540_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows___boxed(lean_object* v_liveVars_2541_, lean_object* v_a_2542_, lean_object* v_a_2543_, lean_object* v_a_2544_, lean_object* v_a_2545_, lean_object* v_a_2546_, lean_object* v_a_2547_, lean_object* v_a_2548_){
_start:
{
lean_object* v_res_2549_; 
v_res_2549_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows(v_liveVars_2541_, v_a_2542_, v_a_2543_, v_a_2544_, v_a_2545_, v_a_2546_, v_a_2547_);
lean_dec(v_a_2547_);
lean_dec_ref(v_a_2546_);
lean_dec(v_a_2545_);
lean_dec_ref(v_a_2544_);
lean_dec(v_a_2543_);
lean_dec_ref(v_a_2542_);
return v_res_2549_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_setRetLiveVars___redArg(lean_object* v_a_2550_, lean_object* v_a_2551_){
_start:
{
lean_object* v___x_2553_; lean_object* v___x_2554_; lean_object* v_a_2555_; lean_object* v___x_2557_; uint8_t v_isShared_2558_; uint8_t v_isSharedCheck_2565_; 
v___x_2553_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2, &l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2_once, _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2);
v___x_2554_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows___redArg(v___x_2553_, v_a_2550_);
v_a_2555_ = lean_ctor_get(v___x_2554_, 0);
v_isSharedCheck_2565_ = !lean_is_exclusive(v___x_2554_);
if (v_isSharedCheck_2565_ == 0)
{
v___x_2557_ = v___x_2554_;
v_isShared_2558_ = v_isSharedCheck_2565_;
goto v_resetjp_2556_;
}
else
{
lean_inc(v_a_2555_);
lean_dec(v___x_2554_);
v___x_2557_ = lean_box(0);
v_isShared_2558_ = v_isSharedCheck_2565_;
goto v_resetjp_2556_;
}
v_resetjp_2556_:
{
lean_object* v___x_2559_; lean_object* v___x_2560_; lean_object* v___x_2561_; lean_object* v___x_2563_; 
v___x_2559_ = lean_st_ref_take(v_a_2551_);
lean_dec(v___x_2559_);
v___x_2560_ = lean_box(0);
v___x_2561_ = lean_st_ref_put(v_a_2551_, v_a_2555_);
if (v_isShared_2558_ == 0)
{
lean_ctor_set(v___x_2557_, 0, v___x_2560_);
v___x_2563_ = v___x_2557_;
goto v_reusejp_2562_;
}
else
{
lean_object* v_reuseFailAlloc_2564_; 
v_reuseFailAlloc_2564_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2564_, 0, v___x_2560_);
v___x_2563_ = v_reuseFailAlloc_2564_;
goto v_reusejp_2562_;
}
v_reusejp_2562_:
{
return v___x_2563_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_setRetLiveVars___redArg___boxed(lean_object* v_a_2566_, lean_object* v_a_2567_, lean_object* v_a_2568_){
_start:
{
lean_object* v_res_2569_; 
v_res_2569_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_setRetLiveVars___redArg(v_a_2566_, v_a_2567_);
lean_dec(v_a_2567_);
lean_dec_ref(v_a_2566_);
return v_res_2569_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_setRetLiveVars(lean_object* v_a_2570_, lean_object* v_a_2571_, lean_object* v_a_2572_, lean_object* v_a_2573_, lean_object* v_a_2574_, lean_object* v_a_2575_){
_start:
{
lean_object* v___x_2577_; lean_object* v___x_2578_; lean_object* v_a_2579_; lean_object* v___x_2581_; uint8_t v_isShared_2582_; uint8_t v_isSharedCheck_2589_; 
v___x_2577_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2, &l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2_once, _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2);
v___x_2578_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows___redArg(v___x_2577_, v_a_2570_);
v_a_2579_ = lean_ctor_get(v___x_2578_, 0);
v_isSharedCheck_2589_ = !lean_is_exclusive(v___x_2578_);
if (v_isSharedCheck_2589_ == 0)
{
v___x_2581_ = v___x_2578_;
v_isShared_2582_ = v_isSharedCheck_2589_;
goto v_resetjp_2580_;
}
else
{
lean_inc(v_a_2579_);
lean_dec(v___x_2578_);
v___x_2581_ = lean_box(0);
v_isShared_2582_ = v_isSharedCheck_2589_;
goto v_resetjp_2580_;
}
v_resetjp_2580_:
{
lean_object* v___x_2583_; lean_object* v___x_2584_; lean_object* v___x_2585_; lean_object* v___x_2587_; 
v___x_2583_ = lean_st_ref_take(v_a_2571_);
lean_dec(v___x_2583_);
v___x_2584_ = lean_box(0);
v___x_2585_ = lean_st_ref_put(v_a_2571_, v_a_2579_);
if (v_isShared_2582_ == 0)
{
lean_ctor_set(v___x_2581_, 0, v___x_2584_);
v___x_2587_ = v___x_2581_;
goto v_reusejp_2586_;
}
else
{
lean_object* v_reuseFailAlloc_2588_; 
v_reuseFailAlloc_2588_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2588_, 0, v___x_2584_);
v___x_2587_ = v_reuseFailAlloc_2588_;
goto v_reusejp_2586_;
}
v_reusejp_2586_:
{
return v___x_2587_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_setRetLiveVars___boxed(lean_object* v_a_2590_, lean_object* v_a_2591_, lean_object* v_a_2592_, lean_object* v_a_2593_, lean_object* v_a_2594_, lean_object* v_a_2595_, lean_object* v_a_2596_){
_start:
{
lean_object* v_res_2597_; 
v_res_2597_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_setRetLiveVars(v_a_2590_, v_a_2591_, v_a_2592_, v_a_2593_, v_a_2594_, v_a_2595_);
lean_dec(v_a_2595_);
lean_dec_ref(v_a_2594_);
lean_dec(v_a_2593_);
lean_dec_ref(v_a_2592_);
lean_dec(v_a_2591_);
lean_dec_ref(v_a_2590_);
return v_res_2597_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addInc___redArg(lean_object* v_fvarId_2598_, lean_object* v_k_2599_, lean_object* v_n_2600_, lean_object* v_a_2601_){
_start:
{
lean_object* v___x_2603_; uint8_t v___x_2604_; 
v___x_2603_ = lean_unsigned_to_nat(0u);
v___x_2604_ = lean_nat_dec_eq(v_n_2600_, v___x_2603_);
if (v___x_2604_ == 0)
{
lean_object* v_varMap_2605_; lean_object* v___f_2606_; lean_object* v___x_2607_; lean_object* v___x_2608_; uint8_t v_isDefiniteRef_2609_; uint8_t v_persistent_2610_; uint8_t v___y_2612_; 
v_varMap_2605_ = lean_ctor_get(v_a_2601_, 3);
v___f_2606_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo___redArg___closed__0));
v___x_2607_ = ((lean_object*)(l_Lean_Compiler_LCNF_instInhabitedVarInfo_default));
lean_inc(v_fvarId_2598_);
lean_inc(v_varMap_2605_);
v___x_2608_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___redArg(v___f_2606_, v___x_2607_, v_varMap_2605_, v_fvarId_2598_);
v_isDefiniteRef_2609_ = lean_ctor_get_uint8(v___x_2608_, sizeof(void*)*2 + 1);
v_persistent_2610_ = lean_ctor_get_uint8(v___x_2608_, sizeof(void*)*2 + 2);
lean_dec(v___x_2608_);
if (v_isDefiniteRef_2609_ == 0)
{
uint8_t v___x_2615_; 
v___x_2615_ = 1;
v___y_2612_ = v___x_2615_;
goto v___jp_2611_;
}
else
{
v___y_2612_ = v___x_2604_;
goto v___jp_2611_;
}
v___jp_2611_:
{
lean_object* v___x_2613_; lean_object* v___x_2614_; 
v___x_2613_ = lean_alloc_ctor(11, 3, 2);
lean_ctor_set(v___x_2613_, 0, v_fvarId_2598_);
lean_ctor_set(v___x_2613_, 1, v_n_2600_);
lean_ctor_set(v___x_2613_, 2, v_k_2599_);
lean_ctor_set_uint8(v___x_2613_, sizeof(void*)*3, v___y_2612_);
lean_ctor_set_uint8(v___x_2613_, sizeof(void*)*3 + 1, v_persistent_2610_);
v___x_2614_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2614_, 0, v___x_2613_);
return v___x_2614_;
}
}
else
{
lean_object* v___x_2616_; 
lean_dec(v_n_2600_);
lean_dec(v_fvarId_2598_);
v___x_2616_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2616_, 0, v_k_2599_);
return v___x_2616_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addInc___redArg___boxed(lean_object* v_fvarId_2617_, lean_object* v_k_2618_, lean_object* v_n_2619_, lean_object* v_a_2620_, lean_object* v_a_2621_){
_start:
{
lean_object* v_res_2622_; 
v_res_2622_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addInc___redArg(v_fvarId_2617_, v_k_2618_, v_n_2619_, v_a_2620_);
lean_dec_ref(v_a_2620_);
return v_res_2622_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addInc(lean_object* v_fvarId_2623_, lean_object* v_k_2624_, lean_object* v_n_2625_, lean_object* v_a_2626_, lean_object* v_a_2627_, lean_object* v_a_2628_, lean_object* v_a_2629_, lean_object* v_a_2630_, lean_object* v_a_2631_){
_start:
{
lean_object* v___x_2633_; uint8_t v___x_2634_; 
v___x_2633_ = lean_unsigned_to_nat(0u);
v___x_2634_ = lean_nat_dec_eq(v_n_2625_, v___x_2633_);
if (v___x_2634_ == 0)
{
lean_object* v_varMap_2635_; lean_object* v___f_2636_; lean_object* v___x_2637_; lean_object* v___x_2638_; uint8_t v_isDefiniteRef_2639_; uint8_t v_persistent_2640_; uint8_t v___y_2642_; 
v_varMap_2635_ = lean_ctor_get(v_a_2626_, 3);
v___f_2636_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getVarInfo___redArg___closed__0));
v___x_2637_ = ((lean_object*)(l_Lean_Compiler_LCNF_instInhabitedVarInfo_default));
lean_inc(v_fvarId_2623_);
lean_inc(v_varMap_2635_);
v___x_2638_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___redArg(v___f_2636_, v___x_2637_, v_varMap_2635_, v_fvarId_2623_);
v_isDefiniteRef_2639_ = lean_ctor_get_uint8(v___x_2638_, sizeof(void*)*2 + 1);
v_persistent_2640_ = lean_ctor_get_uint8(v___x_2638_, sizeof(void*)*2 + 2);
lean_dec(v___x_2638_);
if (v_isDefiniteRef_2639_ == 0)
{
uint8_t v___x_2645_; 
v___x_2645_ = 1;
v___y_2642_ = v___x_2645_;
goto v___jp_2641_;
}
else
{
v___y_2642_ = v___x_2634_;
goto v___jp_2641_;
}
v___jp_2641_:
{
lean_object* v___x_2643_; lean_object* v___x_2644_; 
v___x_2643_ = lean_alloc_ctor(11, 3, 2);
lean_ctor_set(v___x_2643_, 0, v_fvarId_2623_);
lean_ctor_set(v___x_2643_, 1, v_n_2625_);
lean_ctor_set(v___x_2643_, 2, v_k_2624_);
lean_ctor_set_uint8(v___x_2643_, sizeof(void*)*3, v___y_2642_);
lean_ctor_set_uint8(v___x_2643_, sizeof(void*)*3 + 1, v_persistent_2640_);
v___x_2644_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2644_, 0, v___x_2643_);
return v___x_2644_;
}
}
else
{
lean_object* v___x_2646_; 
lean_dec(v_n_2625_);
lean_dec(v_fvarId_2623_);
v___x_2646_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2646_, 0, v_k_2624_);
return v___x_2646_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addInc___boxed(lean_object* v_fvarId_2647_, lean_object* v_k_2648_, lean_object* v_n_2649_, lean_object* v_a_2650_, lean_object* v_a_2651_, lean_object* v_a_2652_, lean_object* v_a_2653_, lean_object* v_a_2654_, lean_object* v_a_2655_, lean_object* v_a_2656_){
_start:
{
lean_object* v_res_2657_; 
v_res_2657_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addInc(v_fvarId_2647_, v_k_2648_, v_n_2649_, v_a_2650_, v_a_2651_, v_a_2652_, v_a_2653_, v_a_2654_, v_a_2655_);
lean_dec(v_a_2655_);
lean_dec_ref(v_a_2654_);
lean_dec(v_a_2653_);
lean_dec_ref(v_a_2652_);
lean_dec(v_a_2651_);
lean_dec_ref(v_a_2650_);
return v_res_2657_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0_spec__0(lean_object* v_msg_2658_){
_start:
{
lean_object* v___x_2659_; lean_object* v___x_2660_; 
v___x_2659_ = ((lean_object*)(l_Lean_Compiler_LCNF_instInhabitedVarInfo_default));
v___x_2660_ = lean_panic_fn_borrowed(v___x_2659_, v_msg_2658_);
return v___x_2660_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0(lean_object* v_t_2661_, lean_object* v_k_2662_){
_start:
{
if (lean_obj_tag(v_t_2661_) == 0)
{
lean_object* v_k_2663_; lean_object* v_v_2664_; lean_object* v_l_2665_; lean_object* v_r_2666_; uint8_t v___x_2667_; 
v_k_2663_ = lean_ctor_get(v_t_2661_, 1);
v_v_2664_ = lean_ctor_get(v_t_2661_, 2);
v_l_2665_ = lean_ctor_get(v_t_2661_, 3);
v_r_2666_ = lean_ctor_get(v_t_2661_, 4);
v___x_2667_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_2662_, v_k_2663_);
switch(v___x_2667_)
{
case 0:
{
v_t_2661_ = v_l_2665_;
goto _start;
}
case 1:
{
lean_inc(v_v_2664_);
return v_v_2664_;
}
default: 
{
v_t_2661_ = v_r_2666_;
goto _start;
}
}
}
else
{
lean_object* v___x_2670_; lean_object* v___x_2671_; 
v___x_2670_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__3, &l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__3);
v___x_2671_ = l_panic___at___00Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0_spec__0(v___x_2670_);
return v___x_2671_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0___boxed(lean_object* v_t_2672_, lean_object* v_k_2673_){
_start:
{
lean_object* v_res_2674_; 
v_res_2674_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0(v_t_2672_, v_k_2673_);
lean_dec(v_k_2673_);
lean_dec(v_t_2672_);
return v_res_2674_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec___redArg(lean_object* v_fvarId_2675_, lean_object* v_k_2676_, lean_object* v_a_2677_){
_start:
{
lean_object* v_varMap_2679_; lean_object* v___x_2680_; lean_object* v_ctorInfo_2681_; 
v_varMap_2679_ = lean_ctor_get(v_a_2677_, 3);
v___x_2680_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0(v_varMap_2679_, v_fvarId_2675_);
v_ctorInfo_2681_ = lean_ctor_get(v___x_2680_, 1);
lean_inc(v_ctorInfo_2681_);
if (lean_obj_tag(v_ctorInfo_2681_) == 0)
{
uint8_t v_isDefiniteRef_2682_; uint8_t v_persistent_2683_; lean_object* v___x_2684_; uint8_t v___y_2686_; 
v_isDefiniteRef_2682_ = lean_ctor_get_uint8(v___x_2680_, sizeof(void*)*2 + 1);
v_persistent_2683_ = lean_ctor_get_uint8(v___x_2680_, sizeof(void*)*2 + 2);
lean_dec_ref(v___x_2680_);
v___x_2684_ = lean_unsigned_to_nat(1u);
if (v_isDefiniteRef_2682_ == 0)
{
uint8_t v___x_2690_; 
v___x_2690_ = 1;
v___y_2686_ = v___x_2690_;
goto v___jp_2685_;
}
else
{
uint8_t v___x_2691_; 
v___x_2691_ = 0;
v___y_2686_ = v___x_2691_;
goto v___jp_2685_;
}
v___jp_2685_:
{
lean_object* v___x_2687_; lean_object* v___x_2688_; lean_object* v___x_2689_; 
v___x_2687_ = lean_box(0);
v___x_2688_ = lean_alloc_ctor(12, 4, 2);
lean_ctor_set(v___x_2688_, 0, v_fvarId_2675_);
lean_ctor_set(v___x_2688_, 1, v___x_2684_);
lean_ctor_set(v___x_2688_, 2, v___x_2687_);
lean_ctor_set(v___x_2688_, 3, v_k_2676_);
lean_ctor_set_uint8(v___x_2688_, sizeof(void*)*4, v___y_2686_);
lean_ctor_set_uint8(v___x_2688_, sizeof(void*)*4 + 1, v_persistent_2683_);
v___x_2689_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2689_, 0, v___x_2688_);
return v___x_2689_;
}
}
else
{
uint8_t v_persistent_2692_; lean_object* v_val_2693_; lean_object* v___x_2695_; uint8_t v_isShared_2696_; uint8_t v_isSharedCheck_2707_; 
v_persistent_2692_ = lean_ctor_get_uint8(v___x_2680_, sizeof(void*)*2 + 2);
lean_dec_ref(v___x_2680_);
v_val_2693_ = lean_ctor_get(v_ctorInfo_2681_, 0);
v_isSharedCheck_2707_ = !lean_is_exclusive(v_ctorInfo_2681_);
if (v_isSharedCheck_2707_ == 0)
{
v___x_2695_ = v_ctorInfo_2681_;
v_isShared_2696_ = v_isSharedCheck_2707_;
goto v_resetjp_2694_;
}
else
{
lean_inc(v_val_2693_);
lean_dec(v_ctorInfo_2681_);
v___x_2695_ = lean_box(0);
v_isShared_2696_ = v_isSharedCheck_2707_;
goto v_resetjp_2694_;
}
v_resetjp_2694_:
{
uint8_t v___x_2697_; 
v___x_2697_ = l_Lean_Compiler_LCNF_CtorInfo_isRef(v_val_2693_);
if (v___x_2697_ == 0)
{
lean_object* v___x_2698_; 
lean_del_object(v___x_2695_);
lean_dec(v_val_2693_);
lean_dec(v_fvarId_2675_);
v___x_2698_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2698_, 0, v_k_2676_);
return v___x_2698_;
}
else
{
lean_object* v_size_2699_; lean_object* v___x_2700_; uint8_t v___x_2701_; lean_object* v___x_2703_; 
v_size_2699_ = lean_ctor_get(v_val_2693_, 2);
lean_inc(v_size_2699_);
lean_dec(v_val_2693_);
v___x_2700_ = lean_unsigned_to_nat(1u);
v___x_2701_ = 0;
if (v_isShared_2696_ == 0)
{
lean_ctor_set(v___x_2695_, 0, v_size_2699_);
v___x_2703_ = v___x_2695_;
goto v_reusejp_2702_;
}
else
{
lean_object* v_reuseFailAlloc_2706_; 
v_reuseFailAlloc_2706_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2706_, 0, v_size_2699_);
v___x_2703_ = v_reuseFailAlloc_2706_;
goto v_reusejp_2702_;
}
v_reusejp_2702_:
{
lean_object* v___x_2704_; lean_object* v___x_2705_; 
v___x_2704_ = lean_alloc_ctor(12, 4, 2);
lean_ctor_set(v___x_2704_, 0, v_fvarId_2675_);
lean_ctor_set(v___x_2704_, 1, v___x_2700_);
lean_ctor_set(v___x_2704_, 2, v___x_2703_);
lean_ctor_set(v___x_2704_, 3, v_k_2676_);
lean_ctor_set_uint8(v___x_2704_, sizeof(void*)*4, v___x_2701_);
lean_ctor_set_uint8(v___x_2704_, sizeof(void*)*4 + 1, v_persistent_2692_);
v___x_2705_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2705_, 0, v___x_2704_);
return v___x_2705_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec___redArg___boxed(lean_object* v_fvarId_2708_, lean_object* v_k_2709_, lean_object* v_a_2710_, lean_object* v_a_2711_){
_start:
{
lean_object* v_res_2712_; 
v_res_2712_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec___redArg(v_fvarId_2708_, v_k_2709_, v_a_2710_);
lean_dec_ref(v_a_2710_);
return v_res_2712_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec(lean_object* v_fvarId_2713_, lean_object* v_k_2714_, lean_object* v_a_2715_, lean_object* v_a_2716_, lean_object* v_a_2717_, lean_object* v_a_2718_, lean_object* v_a_2719_, lean_object* v_a_2720_){
_start:
{
lean_object* v___x_2722_; 
v___x_2722_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec___redArg(v_fvarId_2713_, v_k_2714_, v_a_2715_);
return v___x_2722_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec___boxed(lean_object* v_fvarId_2723_, lean_object* v_k_2724_, lean_object* v_a_2725_, lean_object* v_a_2726_, lean_object* v_a_2727_, lean_object* v_a_2728_, lean_object* v_a_2729_, lean_object* v_a_2730_, lean_object* v_a_2731_){
_start:
{
lean_object* v_res_2732_; 
v_res_2732_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec(v_fvarId_2723_, v_k_2724_, v_a_2725_, v_a_2726_, v_a_2727_, v_a_2728_, v_a_2729_, v_a_2730_);
lean_dec(v_a_2730_);
lean_dec_ref(v_a_2729_);
lean_dec(v_a_2728_);
lean_dec_ref(v_a_2727_);
lean_dec(v_a_2726_);
lean_dec_ref(v_a_2725_);
return v_res_2732_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___redArg___lam__0(lean_object* v_x_2733_, lean_object* v_x_2734_){
_start:
{
lean_object* v_snd_2735_; lean_object* v_snd_2736_; uint8_t v___x_2737_; 
v_snd_2735_ = lean_ctor_get(v_x_2733_, 1);
v_snd_2736_ = lean_ctor_get(v_x_2734_, 1);
v___x_2737_ = lean_nat_dec_lt(v_snd_2735_, v_snd_2736_);
return v___x_2737_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___redArg___lam__0___boxed(lean_object* v_x_2738_, lean_object* v_x_2739_){
_start:
{
uint8_t v_res_2740_; lean_object* v_r_2741_; 
v_res_2740_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___redArg___lam__0(v_x_2738_, v_x_2739_);
lean_dec_ref(v_x_2739_);
lean_dec_ref(v_x_2738_);
v_r_2741_ = lean_box(v_res_2740_);
return v_r_2741_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3_spec__3___redArg(lean_object* v_hi_2742_, lean_object* v_pivot_2743_, lean_object* v_as_2744_, lean_object* v_i_2745_, lean_object* v_k_2746_){
_start:
{
uint8_t v___x_2747_; 
v___x_2747_ = lean_nat_dec_lt(v_k_2746_, v_hi_2742_);
if (v___x_2747_ == 0)
{
lean_object* v___x_2748_; lean_object* v___x_2749_; 
lean_dec(v_k_2746_);
v___x_2748_ = lean_array_fswap(v_as_2744_, v_i_2745_, v_hi_2742_);
v___x_2749_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2749_, 0, v_i_2745_);
lean_ctor_set(v___x_2749_, 1, v___x_2748_);
return v___x_2749_;
}
else
{
lean_object* v___x_2750_; lean_object* v_snd_2751_; lean_object* v_snd_2752_; uint8_t v___x_2753_; 
v___x_2750_ = lean_array_fget_borrowed(v_as_2744_, v_k_2746_);
v_snd_2751_ = lean_ctor_get(v___x_2750_, 1);
v_snd_2752_ = lean_ctor_get(v_pivot_2743_, 1);
v___x_2753_ = lean_nat_dec_lt(v_snd_2751_, v_snd_2752_);
if (v___x_2753_ == 0)
{
lean_object* v___x_2754_; lean_object* v___x_2755_; 
v___x_2754_ = lean_unsigned_to_nat(1u);
v___x_2755_ = lean_nat_add(v_k_2746_, v___x_2754_);
lean_dec(v_k_2746_);
v_k_2746_ = v___x_2755_;
goto _start;
}
else
{
lean_object* v___x_2757_; lean_object* v___x_2758_; lean_object* v___x_2759_; lean_object* v___x_2760_; 
v___x_2757_ = lean_array_fswap(v_as_2744_, v_i_2745_, v_k_2746_);
v___x_2758_ = lean_unsigned_to_nat(1u);
v___x_2759_ = lean_nat_add(v_i_2745_, v___x_2758_);
lean_dec(v_i_2745_);
v___x_2760_ = lean_nat_add(v_k_2746_, v___x_2758_);
lean_dec(v_k_2746_);
v_as_2744_ = v___x_2757_;
v_i_2745_ = v___x_2759_;
v_k_2746_ = v___x_2760_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3_spec__3___redArg___boxed(lean_object* v_hi_2762_, lean_object* v_pivot_2763_, lean_object* v_as_2764_, lean_object* v_i_2765_, lean_object* v_k_2766_){
_start:
{
lean_object* v_res_2767_; 
v_res_2767_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3_spec__3___redArg(v_hi_2762_, v_pivot_2763_, v_as_2764_, v_i_2765_, v_k_2766_);
lean_dec_ref(v_pivot_2763_);
lean_dec(v_hi_2762_);
return v_res_2767_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___redArg(lean_object* v_n_2768_, lean_object* v_as_2769_, lean_object* v_lo_2770_, lean_object* v_hi_2771_){
_start:
{
lean_object* v___y_2773_; uint8_t v___x_2783_; 
v___x_2783_ = lean_nat_dec_lt(v_lo_2770_, v_hi_2771_);
if (v___x_2783_ == 0)
{
lean_dec(v_lo_2770_);
return v_as_2769_;
}
else
{
lean_object* v___x_2784_; lean_object* v___x_2785_; lean_object* v_mid_2786_; lean_object* v___y_2788_; lean_object* v___y_2794_; lean_object* v___x_2799_; lean_object* v___x_2800_; uint8_t v___x_2801_; 
v___x_2784_ = lean_nat_add(v_lo_2770_, v_hi_2771_);
v___x_2785_ = lean_unsigned_to_nat(1u);
v_mid_2786_ = lean_nat_shiftr(v___x_2784_, v___x_2785_);
lean_dec(v___x_2784_);
v___x_2799_ = lean_array_fget_borrowed(v_as_2769_, v_mid_2786_);
v___x_2800_ = lean_array_fget_borrowed(v_as_2769_, v_lo_2770_);
v___x_2801_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___redArg___lam__0(v___x_2799_, v___x_2800_);
if (v___x_2801_ == 0)
{
v___y_2794_ = v_as_2769_;
goto v___jp_2793_;
}
else
{
lean_object* v___x_2802_; 
v___x_2802_ = lean_array_fswap(v_as_2769_, v_lo_2770_, v_mid_2786_);
v___y_2794_ = v___x_2802_;
goto v___jp_2793_;
}
v___jp_2787_:
{
lean_object* v___x_2789_; lean_object* v___x_2790_; uint8_t v___x_2791_; 
v___x_2789_ = lean_array_fget_borrowed(v___y_2788_, v_mid_2786_);
v___x_2790_ = lean_array_fget_borrowed(v___y_2788_, v_hi_2771_);
v___x_2791_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___redArg___lam__0(v___x_2789_, v___x_2790_);
if (v___x_2791_ == 0)
{
lean_dec(v_mid_2786_);
v___y_2773_ = v___y_2788_;
goto v___jp_2772_;
}
else
{
lean_object* v___x_2792_; 
v___x_2792_ = lean_array_fswap(v___y_2788_, v_mid_2786_, v_hi_2771_);
lean_dec(v_mid_2786_);
v___y_2773_ = v___x_2792_;
goto v___jp_2772_;
}
}
v___jp_2793_:
{
lean_object* v___x_2795_; lean_object* v___x_2796_; uint8_t v___x_2797_; 
v___x_2795_ = lean_array_fget_borrowed(v___y_2794_, v_hi_2771_);
v___x_2796_ = lean_array_fget_borrowed(v___y_2794_, v_lo_2770_);
v___x_2797_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___redArg___lam__0(v___x_2795_, v___x_2796_);
if (v___x_2797_ == 0)
{
v___y_2788_ = v___y_2794_;
goto v___jp_2787_;
}
else
{
lean_object* v___x_2798_; 
v___x_2798_ = lean_array_fswap(v___y_2794_, v_lo_2770_, v_hi_2771_);
v___y_2788_ = v___x_2798_;
goto v___jp_2787_;
}
}
}
v___jp_2772_:
{
lean_object* v_pivot_2774_; lean_object* v___x_2775_; lean_object* v_fst_2776_; lean_object* v_snd_2777_; uint8_t v___x_2778_; 
v_pivot_2774_ = lean_array_fget(v___y_2773_, v_hi_2771_);
lean_inc_n(v_lo_2770_, 2);
v___x_2775_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3_spec__3___redArg(v_hi_2771_, v_pivot_2774_, v___y_2773_, v_lo_2770_, v_lo_2770_);
lean_dec(v_pivot_2774_);
v_fst_2776_ = lean_ctor_get(v___x_2775_, 0);
lean_inc(v_fst_2776_);
v_snd_2777_ = lean_ctor_get(v___x_2775_, 1);
lean_inc(v_snd_2777_);
lean_dec_ref(v___x_2775_);
v___x_2778_ = lean_nat_dec_le(v_hi_2771_, v_fst_2776_);
if (v___x_2778_ == 0)
{
lean_object* v___x_2779_; lean_object* v___x_2780_; lean_object* v___x_2781_; 
v___x_2779_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___redArg(v_n_2768_, v_snd_2777_, v_lo_2770_, v_fst_2776_);
v___x_2780_ = lean_unsigned_to_nat(1u);
v___x_2781_ = lean_nat_add(v_fst_2776_, v___x_2780_);
lean_dec(v_fst_2776_);
v_as_2769_ = v___x_2779_;
v_lo_2770_ = v___x_2781_;
goto _start;
}
else
{
lean_dec(v_fst_2776_);
lean_dec(v_lo_2770_);
return v_snd_2777_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___redArg___boxed(lean_object* v_n_2803_, lean_object* v_as_2804_, lean_object* v_lo_2805_, lean_object* v_hi_2806_){
_start:
{
lean_object* v_res_2807_; 
v_res_2807_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___redArg(v_n_2803_, v_as_2804_, v_lo_2805_, v_hi_2806_);
lean_dec(v_hi_2806_);
lean_dec(v_n_2803_);
return v_res_2807_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__0___redArg(lean_object* v_altLiveVars_2808_, lean_object* v_a_2809_, lean_object* v_a_2810_, lean_object* v___y_2811_, lean_object* v___y_2812_){
_start:
{
if (lean_obj_tag(v_a_2809_) == 0)
{
lean_object* v___x_2814_; lean_object* v___x_2815_; 
v___x_2814_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2814_, 0, v_a_2810_);
v___x_2815_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2815_, 0, v___x_2814_);
return v___x_2815_;
}
else
{
lean_object* v_key_2816_; lean_object* v_tail_2817_; lean_object* v_fst_2818_; lean_object* v_snd_2819_; lean_object* v___x_2821_; uint8_t v_isShared_2822_; uint8_t v_isSharedCheck_2870_; 
v_key_2816_ = lean_ctor_get(v_a_2809_, 0);
v_tail_2817_ = lean_ctor_get(v_a_2809_, 2);
v_fst_2818_ = lean_ctor_get(v_a_2810_, 0);
v_snd_2819_ = lean_ctor_get(v_a_2810_, 1);
v_isSharedCheck_2870_ = !lean_is_exclusive(v_a_2810_);
if (v_isSharedCheck_2870_ == 0)
{
v___x_2821_ = v_a_2810_;
v_isShared_2822_ = v_isSharedCheck_2870_;
goto v_resetjp_2820_;
}
else
{
lean_inc(v_snd_2819_);
lean_inc(v_fst_2818_);
lean_dec(v_a_2810_);
v___x_2821_ = lean_box(0);
v_isShared_2822_ = v_isSharedCheck_2870_;
goto v_resetjp_2820_;
}
v_resetjp_2820_:
{
lean_object* v_varMap_2823_; lean_object* v_vars_2824_; lean_object* v_borrows_2825_; lean_object* v___x_2826_; uint8_t v___x_2827_; 
v_varMap_2823_ = lean_ctor_get(v___y_2811_, 3);
v_vars_2824_ = lean_ctor_get(v_altLiveVars_2808_, 0);
v_borrows_2825_ = lean_ctor_get(v_altLiveVars_2808_, 1);
v___x_2826_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0(v_varMap_2823_, v_key_2816_);
v___x_2827_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_vars_2824_, v_key_2816_);
if (v___x_2827_ == 0)
{
lean_object* v___x_2828_; uint8_t v_isPossibleRef_2834_; 
v___x_2828_ = lean_st_ref_get(v___y_2812_);
v_isPossibleRef_2834_ = lean_ctor_get_uint8(v___x_2826_, sizeof(void*)*2);
if (v_isPossibleRef_2834_ == 0)
{
lean_dec(v___x_2828_);
lean_dec_ref(v___x_2826_);
goto v___jp_2829_;
}
else
{
lean_object* v_idx_2835_; lean_object* v_borrows_2836_; lean_object* v___x_2838_; uint8_t v_isShared_2839_; uint8_t v_isSharedCheck_2847_; 
v_idx_2835_ = lean_ctor_get(v___x_2826_, 0);
lean_inc(v_idx_2835_);
lean_dec_ref(v___x_2826_);
v_borrows_2836_ = lean_ctor_get(v___x_2828_, 1);
v_isSharedCheck_2847_ = !lean_is_exclusive(v___x_2828_);
if (v_isSharedCheck_2847_ == 0)
{
lean_object* v_unused_2848_; 
v_unused_2848_ = lean_ctor_get(v___x_2828_, 0);
lean_dec(v_unused_2848_);
v___x_2838_ = v___x_2828_;
v_isShared_2839_ = v_isSharedCheck_2847_;
goto v_resetjp_2837_;
}
else
{
lean_inc(v_borrows_2836_);
lean_dec(v___x_2828_);
v___x_2838_ = lean_box(0);
v_isShared_2839_ = v_isSharedCheck_2847_;
goto v_resetjp_2837_;
}
v_resetjp_2837_:
{
uint8_t v___x_2840_; 
v___x_2840_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_borrows_2836_, v_key_2816_);
lean_dec_ref(v_borrows_2836_);
if (v___x_2840_ == 0)
{
lean_object* v___x_2842_; 
lean_del_object(v___x_2821_);
lean_inc(v_key_2816_);
if (v_isShared_2839_ == 0)
{
lean_ctor_set(v___x_2838_, 1, v_idx_2835_);
lean_ctor_set(v___x_2838_, 0, v_key_2816_);
v___x_2842_ = v___x_2838_;
goto v_reusejp_2841_;
}
else
{
lean_object* v_reuseFailAlloc_2846_; 
v_reuseFailAlloc_2846_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2846_, 0, v_key_2816_);
lean_ctor_set(v_reuseFailAlloc_2846_, 1, v_idx_2835_);
v___x_2842_ = v_reuseFailAlloc_2846_;
goto v_reusejp_2841_;
}
v_reusejp_2841_:
{
lean_object* v___x_2843_; lean_object* v___x_2844_; 
v___x_2843_ = lean_array_push(v_snd_2819_, v___x_2842_);
v___x_2844_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2844_, 0, v_fst_2818_);
lean_ctor_set(v___x_2844_, 1, v___x_2843_);
v_a_2809_ = v_tail_2817_;
v_a_2810_ = v___x_2844_;
goto _start;
}
}
else
{
lean_del_object(v___x_2838_);
lean_dec(v_idx_2835_);
goto v___jp_2829_;
}
}
}
v___jp_2829_:
{
lean_object* v___x_2831_; 
if (v_isShared_2822_ == 0)
{
v___x_2831_ = v___x_2821_;
goto v_reusejp_2830_;
}
else
{
lean_object* v_reuseFailAlloc_2833_; 
v_reuseFailAlloc_2833_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2833_, 0, v_fst_2818_);
lean_ctor_set(v_reuseFailAlloc_2833_, 1, v_snd_2819_);
v___x_2831_ = v_reuseFailAlloc_2833_;
goto v_reusejp_2830_;
}
v_reusejp_2830_:
{
v_a_2809_ = v_tail_2817_;
v_a_2810_ = v___x_2831_;
goto _start;
}
}
}
else
{
lean_object* v___x_2849_; lean_object* v_borrows_2855_; lean_object* v___x_2857_; uint8_t v_isShared_2858_; uint8_t v_isSharedCheck_2868_; 
v___x_2849_ = lean_st_ref_get(v___y_2812_);
v_borrows_2855_ = lean_ctor_get(v___x_2849_, 1);
v_isSharedCheck_2868_ = !lean_is_exclusive(v___x_2849_);
if (v_isSharedCheck_2868_ == 0)
{
lean_object* v_unused_2869_; 
v_unused_2869_ = lean_ctor_get(v___x_2849_, 0);
lean_dec(v_unused_2869_);
v___x_2857_ = v___x_2849_;
v_isShared_2858_ = v_isSharedCheck_2868_;
goto v_resetjp_2856_;
}
else
{
lean_inc(v_borrows_2855_);
lean_dec(v___x_2849_);
v___x_2857_ = lean_box(0);
v_isShared_2858_ = v_isSharedCheck_2868_;
goto v_resetjp_2856_;
}
v___jp_2850_:
{
lean_object* v___x_2852_; 
if (v_isShared_2822_ == 0)
{
v___x_2852_ = v___x_2821_;
goto v_reusejp_2851_;
}
else
{
lean_object* v_reuseFailAlloc_2854_; 
v_reuseFailAlloc_2854_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2854_, 0, v_fst_2818_);
lean_ctor_set(v_reuseFailAlloc_2854_, 1, v_snd_2819_);
v___x_2852_ = v_reuseFailAlloc_2854_;
goto v_reusejp_2851_;
}
v_reusejp_2851_:
{
v_a_2809_ = v_tail_2817_;
v_a_2810_ = v___x_2852_;
goto _start;
}
}
v_resetjp_2856_:
{
uint8_t v___x_2859_; 
v___x_2859_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_borrows_2855_, v_key_2816_);
lean_dec_ref(v_borrows_2855_);
if (v___x_2859_ == 0)
{
lean_del_object(v___x_2857_);
lean_dec_ref(v___x_2826_);
goto v___jp_2850_;
}
else
{
uint8_t v___x_2860_; 
v___x_2860_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_borrows_2825_, v_key_2816_);
if (v___x_2860_ == 0)
{
lean_object* v_idx_2861_; lean_object* v___x_2863_; 
lean_del_object(v___x_2821_);
v_idx_2861_ = lean_ctor_get(v___x_2826_, 0);
lean_inc(v_idx_2861_);
lean_dec_ref(v___x_2826_);
lean_inc(v_key_2816_);
if (v_isShared_2858_ == 0)
{
lean_ctor_set(v___x_2857_, 1, v_idx_2861_);
lean_ctor_set(v___x_2857_, 0, v_key_2816_);
v___x_2863_ = v___x_2857_;
goto v_reusejp_2862_;
}
else
{
lean_object* v_reuseFailAlloc_2867_; 
v_reuseFailAlloc_2867_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2867_, 0, v_key_2816_);
lean_ctor_set(v_reuseFailAlloc_2867_, 1, v_idx_2861_);
v___x_2863_ = v_reuseFailAlloc_2867_;
goto v_reusejp_2862_;
}
v_reusejp_2862_:
{
lean_object* v___x_2864_; lean_object* v___x_2865_; 
v___x_2864_ = lean_array_push(v_fst_2818_, v___x_2863_);
v___x_2865_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2865_, 0, v___x_2864_);
lean_ctor_set(v___x_2865_, 1, v_snd_2819_);
v_a_2809_ = v_tail_2817_;
v_a_2810_ = v___x_2865_;
goto _start;
}
}
else
{
lean_del_object(v___x_2857_);
lean_dec_ref(v___x_2826_);
goto v___jp_2850_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__0___redArg___boxed(lean_object* v_altLiveVars_2871_, lean_object* v_a_2872_, lean_object* v_a_2873_, lean_object* v___y_2874_, lean_object* v___y_2875_, lean_object* v___y_2876_){
_start:
{
lean_object* v_res_2877_; 
v_res_2877_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__0___redArg(v_altLiveVars_2871_, v_a_2872_, v_a_2873_, v___y_2874_, v___y_2875_);
lean_dec(v___y_2875_);
lean_dec_ref(v___y_2874_);
lean_dec(v_a_2872_);
lean_dec_ref(v_altLiveVars_2871_);
return v_res_2877_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__1(lean_object* v_altLiveVars_2878_, lean_object* v_as_2879_, size_t v_sz_2880_, size_t v_i_2881_, lean_object* v_b_2882_, lean_object* v___y_2883_, lean_object* v___y_2884_, lean_object* v___y_2885_, lean_object* v___y_2886_, lean_object* v___y_2887_, lean_object* v___y_2888_){
_start:
{
uint8_t v___x_2890_; 
v___x_2890_ = lean_usize_dec_lt(v_i_2881_, v_sz_2880_);
if (v___x_2890_ == 0)
{
lean_object* v___x_2891_; 
v___x_2891_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2891_, 0, v_b_2882_);
return v___x_2891_;
}
else
{
lean_object* v_a_2892_; lean_object* v___x_2893_; 
v_a_2892_ = lean_array_uget_borrowed(v_as_2879_, v_i_2881_);
v___x_2893_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__0___redArg(v_altLiveVars_2878_, v_a_2892_, v_b_2882_, v___y_2883_, v___y_2884_);
if (lean_obj_tag(v___x_2893_) == 0)
{
lean_object* v_a_2894_; lean_object* v___x_2896_; uint8_t v_isShared_2897_; uint8_t v_isSharedCheck_2906_; 
v_a_2894_ = lean_ctor_get(v___x_2893_, 0);
v_isSharedCheck_2906_ = !lean_is_exclusive(v___x_2893_);
if (v_isSharedCheck_2906_ == 0)
{
v___x_2896_ = v___x_2893_;
v_isShared_2897_ = v_isSharedCheck_2906_;
goto v_resetjp_2895_;
}
else
{
lean_inc(v_a_2894_);
lean_dec(v___x_2893_);
v___x_2896_ = lean_box(0);
v_isShared_2897_ = v_isSharedCheck_2906_;
goto v_resetjp_2895_;
}
v_resetjp_2895_:
{
if (lean_obj_tag(v_a_2894_) == 0)
{
lean_object* v_a_2898_; lean_object* v___x_2900_; 
v_a_2898_ = lean_ctor_get(v_a_2894_, 0);
lean_inc(v_a_2898_);
lean_dec_ref_known(v_a_2894_, 1);
if (v_isShared_2897_ == 0)
{
lean_ctor_set(v___x_2896_, 0, v_a_2898_);
v___x_2900_ = v___x_2896_;
goto v_reusejp_2899_;
}
else
{
lean_object* v_reuseFailAlloc_2901_; 
v_reuseFailAlloc_2901_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2901_, 0, v_a_2898_);
v___x_2900_ = v_reuseFailAlloc_2901_;
goto v_reusejp_2899_;
}
v_reusejp_2899_:
{
return v___x_2900_;
}
}
else
{
lean_object* v_a_2902_; size_t v___x_2903_; size_t v___x_2904_; 
lean_del_object(v___x_2896_);
v_a_2902_ = lean_ctor_get(v_a_2894_, 0);
lean_inc(v_a_2902_);
lean_dec_ref_known(v_a_2894_, 1);
v___x_2903_ = ((size_t)1ULL);
v___x_2904_ = lean_usize_add(v_i_2881_, v___x_2903_);
v_i_2881_ = v___x_2904_;
v_b_2882_ = v_a_2902_;
goto _start;
}
}
}
else
{
lean_object* v_a_2907_; lean_object* v___x_2909_; uint8_t v_isShared_2910_; uint8_t v_isSharedCheck_2914_; 
v_a_2907_ = lean_ctor_get(v___x_2893_, 0);
v_isSharedCheck_2914_ = !lean_is_exclusive(v___x_2893_);
if (v_isSharedCheck_2914_ == 0)
{
v___x_2909_ = v___x_2893_;
v_isShared_2910_ = v_isSharedCheck_2914_;
goto v_resetjp_2908_;
}
else
{
lean_inc(v_a_2907_);
lean_dec(v___x_2893_);
v___x_2909_ = lean_box(0);
v_isShared_2910_ = v_isSharedCheck_2914_;
goto v_resetjp_2908_;
}
v_resetjp_2908_:
{
lean_object* v___x_2912_; 
if (v_isShared_2910_ == 0)
{
v___x_2912_ = v___x_2909_;
goto v_reusejp_2911_;
}
else
{
lean_object* v_reuseFailAlloc_2913_; 
v_reuseFailAlloc_2913_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2913_, 0, v_a_2907_);
v___x_2912_ = v_reuseFailAlloc_2913_;
goto v_reusejp_2911_;
}
v_reusejp_2911_:
{
return v___x_2912_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__1___boxed(lean_object* v_altLiveVars_2915_, lean_object* v_as_2916_, lean_object* v_sz_2917_, lean_object* v_i_2918_, lean_object* v_b_2919_, lean_object* v___y_2920_, lean_object* v___y_2921_, lean_object* v___y_2922_, lean_object* v___y_2923_, lean_object* v___y_2924_, lean_object* v___y_2925_, lean_object* v___y_2926_){
_start:
{
size_t v_sz_boxed_2927_; size_t v_i_boxed_2928_; lean_object* v_res_2929_; 
v_sz_boxed_2927_ = lean_unbox_usize(v_sz_2917_);
lean_dec(v_sz_2917_);
v_i_boxed_2928_ = lean_unbox_usize(v_i_2918_);
lean_dec(v_i_2918_);
v_res_2929_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__1(v_altLiveVars_2915_, v_as_2916_, v_sz_boxed_2927_, v_i_boxed_2928_, v_b_2919_, v___y_2920_, v___y_2921_, v___y_2922_, v___y_2923_, v___y_2924_, v___y_2925_);
lean_dec(v___y_2925_);
lean_dec_ref(v___y_2924_);
lean_dec(v___y_2923_);
lean_dec_ref(v___y_2922_);
lean_dec(v___y_2921_);
lean_dec_ref(v___y_2920_);
lean_dec_ref(v_as_2916_);
lean_dec_ref(v_altLiveVars_2915_);
return v_res_2929_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__4___redArg(lean_object* v_as_2930_, size_t v_i_2931_, size_t v_stop_2932_, lean_object* v_b_2933_, lean_object* v___y_2934_){
_start:
{
uint8_t v___x_2936_; 
v___x_2936_ = lean_usize_dec_eq(v_i_2931_, v_stop_2932_);
if (v___x_2936_ == 0)
{
lean_object* v___x_2937_; lean_object* v_fst_2938_; lean_object* v___x_2939_; 
v___x_2937_ = lean_array_uget_borrowed(v_as_2930_, v_i_2931_);
v_fst_2938_ = lean_ctor_get(v___x_2937_, 0);
lean_inc(v_fst_2938_);
v___x_2939_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec___redArg(v_fst_2938_, v_b_2933_, v___y_2934_);
if (lean_obj_tag(v___x_2939_) == 0)
{
lean_object* v_a_2940_; size_t v___x_2941_; size_t v___x_2942_; 
v_a_2940_ = lean_ctor_get(v___x_2939_, 0);
lean_inc(v_a_2940_);
lean_dec_ref_known(v___x_2939_, 1);
v___x_2941_ = ((size_t)1ULL);
v___x_2942_ = lean_usize_add(v_i_2931_, v___x_2941_);
v_i_2931_ = v___x_2942_;
v_b_2933_ = v_a_2940_;
goto _start;
}
else
{
return v___x_2939_;
}
}
else
{
lean_object* v___x_2944_; 
v___x_2944_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2944_, 0, v_b_2933_);
return v___x_2944_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__4___redArg___boxed(lean_object* v_as_2945_, lean_object* v_i_2946_, lean_object* v_stop_2947_, lean_object* v_b_2948_, lean_object* v___y_2949_, lean_object* v___y_2950_){
_start:
{
size_t v_i_boxed_2951_; size_t v_stop_boxed_2952_; lean_object* v_res_2953_; 
v_i_boxed_2951_ = lean_unbox_usize(v_i_2946_);
lean_dec(v_i_2946_);
v_stop_boxed_2952_ = lean_unbox_usize(v_stop_2947_);
lean_dec(v_stop_2947_);
v_res_2953_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__4___redArg(v_as_2945_, v_i_boxed_2951_, v_stop_boxed_2952_, v_b_2948_, v___y_2949_);
lean_dec_ref(v___y_2949_);
lean_dec_ref(v_as_2945_);
return v_res_2953_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__2___redArg(lean_object* v_as_2954_, size_t v_i_2955_, size_t v_stop_2956_, lean_object* v_b_2957_, lean_object* v___y_2958_){
_start:
{
uint8_t v___x_2960_; 
v___x_2960_ = lean_usize_dec_eq(v_i_2955_, v_stop_2956_);
if (v___x_2960_ == 0)
{
lean_object* v___x_2961_; lean_object* v_fst_2962_; lean_object* v_varMap_2963_; lean_object* v___x_2964_; uint8_t v_isDefiniteRef_2965_; uint8_t v_persistent_2966_; lean_object* v___x_2967_; uint8_t v___y_2969_; 
v___x_2961_ = lean_array_uget_borrowed(v_as_2954_, v_i_2955_);
v_fst_2962_ = lean_ctor_get(v___x_2961_, 0);
v_varMap_2963_ = lean_ctor_get(v___y_2958_, 3);
v___x_2964_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0(v_varMap_2963_, v_fst_2962_);
v_isDefiniteRef_2965_ = lean_ctor_get_uint8(v___x_2964_, sizeof(void*)*2 + 1);
v_persistent_2966_ = lean_ctor_get_uint8(v___x_2964_, sizeof(void*)*2 + 2);
lean_dec_ref(v___x_2964_);
v___x_2967_ = lean_unsigned_to_nat(1u);
if (v_isDefiniteRef_2965_ == 0)
{
uint8_t v___x_2974_; 
v___x_2974_ = 1;
v___y_2969_ = v___x_2974_;
goto v___jp_2968_;
}
else
{
v___y_2969_ = v___x_2960_;
goto v___jp_2968_;
}
v___jp_2968_:
{
lean_object* v___x_2970_; size_t v___x_2971_; size_t v___x_2972_; 
lean_inc(v_fst_2962_);
v___x_2970_ = lean_alloc_ctor(11, 3, 2);
lean_ctor_set(v___x_2970_, 0, v_fst_2962_);
lean_ctor_set(v___x_2970_, 1, v___x_2967_);
lean_ctor_set(v___x_2970_, 2, v_b_2957_);
lean_ctor_set_uint8(v___x_2970_, sizeof(void*)*3, v___y_2969_);
lean_ctor_set_uint8(v___x_2970_, sizeof(void*)*3 + 1, v_persistent_2966_);
v___x_2971_ = ((size_t)1ULL);
v___x_2972_ = lean_usize_add(v_i_2955_, v___x_2971_);
v_i_2955_ = v___x_2972_;
v_b_2957_ = v___x_2970_;
goto _start;
}
}
else
{
lean_object* v___x_2975_; 
v___x_2975_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2975_, 0, v_b_2957_);
return v___x_2975_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__2___redArg___boxed(lean_object* v_as_2976_, lean_object* v_i_2977_, lean_object* v_stop_2978_, lean_object* v_b_2979_, lean_object* v___y_2980_, lean_object* v___y_2981_){
_start:
{
size_t v_i_boxed_2982_; size_t v_stop_boxed_2983_; lean_object* v_res_2984_; 
v_i_boxed_2982_ = lean_unbox_usize(v_i_2977_);
lean_dec(v_i_2977_);
v_stop_boxed_2983_ = lean_unbox_usize(v_stop_2978_);
lean_dec(v_stop_2978_);
v_res_2984_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__2___redArg(v_as_2976_, v_i_boxed_2982_, v_stop_boxed_2983_, v_b_2979_, v___y_2980_);
lean_dec_ref(v___y_2980_);
lean_dec_ref(v_as_2976_);
return v_res_2984_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt(lean_object* v_altLiveVars_2989_, lean_object* v_k_2990_, lean_object* v_a_2991_, lean_object* v_a_2992_, lean_object* v_a_2993_, lean_object* v_a_2994_, lean_object* v_a_2995_, lean_object* v_a_2996_){
_start:
{
lean_object* v___x_2998_; lean_object* v___x_2999_; lean_object* v_vars_3000_; lean_object* v___x_3001_; lean_object* v_buckets_3002_; size_t v_sz_3003_; size_t v___x_3004_; lean_object* v___y_3006_; lean_object* v___y_3007_; lean_object* v___y_3008_; lean_object* v___x_3013_; 
v___x_2998_ = lean_unsigned_to_nat(0u);
v___x_2999_ = lean_st_ref_get(v_a_2992_);
v_vars_3000_ = lean_ctor_get(v___x_2999_, 0);
lean_inc_ref(v_vars_3000_);
lean_dec(v___x_2999_);
v___x_3001_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___closed__1));
v_buckets_3002_ = lean_ctor_get(v_vars_3000_, 1);
lean_inc_ref(v_buckets_3002_);
lean_dec_ref(v_vars_3000_);
v_sz_3003_ = lean_array_size(v_buckets_3002_);
v___x_3004_ = ((size_t)0ULL);
v___x_3013_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__1(v_altLiveVars_2989_, v_buckets_3002_, v_sz_3003_, v___x_3004_, v___x_3001_, v_a_2991_, v_a_2992_, v_a_2993_, v_a_2994_, v_a_2995_, v_a_2996_);
lean_dec_ref(v_buckets_3002_);
if (lean_obj_tag(v___x_3013_) == 0)
{
lean_object* v_a_3014_; lean_object* v___x_3016_; uint8_t v_isShared_3017_; uint8_t v_isSharedCheck_3063_; 
v_a_3014_ = lean_ctor_get(v___x_3013_, 0);
v_isSharedCheck_3063_ = !lean_is_exclusive(v___x_3013_);
if (v_isSharedCheck_3063_ == 0)
{
v___x_3016_ = v___x_3013_;
v_isShared_3017_ = v_isSharedCheck_3063_;
goto v_resetjp_3015_;
}
else
{
lean_inc(v_a_3014_);
lean_dec(v___x_3013_);
v___x_3016_ = lean_box(0);
v_isShared_3017_ = v_isSharedCheck_3063_;
goto v_resetjp_3015_;
}
v_resetjp_3015_:
{
lean_object* v_fst_3018_; lean_object* v_snd_3019_; lean_object* v___y_3021_; lean_object* v___y_3022_; lean_object* v___y_3023_; lean_object* v___y_3024_; lean_object* v___y_3025_; lean_object* v___y_3028_; lean_object* v___y_3029_; lean_object* v___y_3030_; lean_object* v___y_3031_; lean_object* v___y_3032_; lean_object* v___x_3034_; lean_object* v___y_3036_; lean_object* v_a_3037_; lean_object* v___y_3043_; lean_object* v___x_3052_; lean_object* v___y_3054_; lean_object* v___y_3055_; uint8_t v___x_3057_; 
v_fst_3018_ = lean_ctor_get(v_a_3014_, 0);
lean_inc(v_fst_3018_);
v_snd_3019_ = lean_ctor_get(v_a_3014_, 1);
lean_inc(v_snd_3019_);
lean_dec(v_a_3014_);
v___x_3034_ = lean_unsigned_to_nat(1u);
v___x_3052_ = lean_array_get_size(v_snd_3019_);
v___x_3057_ = lean_nat_dec_eq(v___x_3052_, v___x_2998_);
if (v___x_3057_ == 0)
{
lean_object* v___x_3058_; lean_object* v___y_3060_; uint8_t v___x_3062_; 
v___x_3058_ = lean_nat_sub(v___x_3052_, v___x_3034_);
v___x_3062_ = lean_nat_dec_le(v___x_2998_, v___x_3058_);
if (v___x_3062_ == 0)
{
lean_inc(v___x_3058_);
v___y_3060_ = v___x_3058_;
goto v___jp_3059_;
}
else
{
v___y_3060_ = v___x_2998_;
goto v___jp_3059_;
}
v___jp_3059_:
{
uint8_t v___x_3061_; 
v___x_3061_ = lean_nat_dec_le(v___y_3060_, v___x_3058_);
if (v___x_3061_ == 0)
{
lean_dec(v___x_3058_);
lean_inc(v___y_3060_);
v___y_3054_ = v___y_3060_;
v___y_3055_ = v___y_3060_;
goto v___jp_3053_;
}
else
{
v___y_3054_ = v___y_3060_;
v___y_3055_ = v___x_3058_;
goto v___jp_3053_;
}
}
}
else
{
v___y_3043_ = v_snd_3019_;
goto v___jp_3042_;
}
v___jp_3020_:
{
lean_object* v___x_3026_; 
v___x_3026_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___redArg(v___y_3023_, v_fst_3018_, v___y_3024_, v___y_3025_);
lean_dec(v___y_3025_);
lean_dec(v___y_3023_);
v___y_3006_ = v___y_3021_;
v___y_3007_ = v___y_3022_;
v___y_3008_ = v___x_3026_;
goto v___jp_3005_;
}
v___jp_3027_:
{
uint8_t v___x_3033_; 
v___x_3033_ = lean_nat_dec_le(v___y_3032_, v___y_3031_);
if (v___x_3033_ == 0)
{
lean_dec(v___y_3031_);
lean_inc(v___y_3032_);
v___y_3021_ = v___y_3028_;
v___y_3022_ = v___y_3030_;
v___y_3023_ = v___y_3029_;
v___y_3024_ = v___y_3032_;
v___y_3025_ = v___y_3032_;
goto v___jp_3020_;
}
else
{
v___y_3021_ = v___y_3028_;
v___y_3022_ = v___y_3030_;
v___y_3023_ = v___y_3029_;
v___y_3024_ = v___y_3032_;
v___y_3025_ = v___y_3031_;
goto v___jp_3020_;
}
}
v___jp_3035_:
{
lean_object* v___x_3038_; uint8_t v___x_3039_; 
v___x_3038_ = lean_array_get_size(v_fst_3018_);
v___x_3039_ = lean_nat_dec_eq(v___x_3038_, v___x_2998_);
if (v___x_3039_ == 0)
{
lean_object* v___x_3040_; uint8_t v___x_3041_; 
v___x_3040_ = lean_nat_sub(v___x_3038_, v___x_3034_);
v___x_3041_ = lean_nat_dec_le(v___x_2998_, v___x_3040_);
if (v___x_3041_ == 0)
{
lean_inc(v___x_3040_);
v___y_3028_ = v___y_3036_;
v___y_3029_ = v___x_3038_;
v___y_3030_ = v_a_3037_;
v___y_3031_ = v___x_3040_;
v___y_3032_ = v___x_3040_;
goto v___jp_3027_;
}
else
{
v___y_3028_ = v___y_3036_;
v___y_3029_ = v___x_3038_;
v___y_3030_ = v_a_3037_;
v___y_3031_ = v___x_3040_;
v___y_3032_ = v___x_2998_;
goto v___jp_3027_;
}
}
else
{
v___y_3006_ = v___y_3036_;
v___y_3007_ = v_a_3037_;
v___y_3008_ = v_fst_3018_;
goto v___jp_3005_;
}
}
v___jp_3042_:
{
lean_object* v___x_3044_; uint8_t v___x_3045_; 
v___x_3044_ = lean_array_get_size(v___y_3043_);
v___x_3045_ = lean_nat_dec_lt(v___x_2998_, v___x_3044_);
if (v___x_3045_ == 0)
{
lean_object* v___x_3047_; 
lean_dec_ref(v___y_3043_);
lean_inc_ref(v_k_2990_);
if (v_isShared_3017_ == 0)
{
lean_ctor_set(v___x_3016_, 0, v_k_2990_);
v___x_3047_ = v___x_3016_;
goto v_reusejp_3046_;
}
else
{
lean_object* v_reuseFailAlloc_3048_; 
v_reuseFailAlloc_3048_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3048_, 0, v_k_2990_);
v___x_3047_ = v_reuseFailAlloc_3048_;
goto v_reusejp_3046_;
}
v_reusejp_3046_:
{
v___y_3036_ = v___x_3047_;
v_a_3037_ = v_k_2990_;
goto v___jp_3035_;
}
}
else
{
size_t v___x_3049_; lean_object* v___x_3050_; 
lean_del_object(v___x_3016_);
v___x_3049_ = lean_usize_of_nat(v___x_3044_);
v___x_3050_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__4___redArg(v___y_3043_, v___x_3004_, v___x_3049_, v_k_2990_, v_a_2991_);
lean_dec_ref(v___y_3043_);
if (lean_obj_tag(v___x_3050_) == 0)
{
lean_object* v_a_3051_; 
v_a_3051_ = lean_ctor_get(v___x_3050_, 0);
lean_inc(v_a_3051_);
v___y_3036_ = v___x_3050_;
v_a_3037_ = v_a_3051_;
goto v___jp_3035_;
}
else
{
lean_dec(v_fst_3018_);
return v___x_3050_;
}
}
}
v___jp_3053_:
{
lean_object* v___x_3056_; 
v___x_3056_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___redArg(v___x_3052_, v_snd_3019_, v___y_3054_, v___y_3055_);
lean_dec(v___y_3055_);
v___y_3043_ = v___x_3056_;
goto v___jp_3042_;
}
}
}
else
{
lean_object* v_a_3064_; lean_object* v___x_3066_; uint8_t v_isShared_3067_; uint8_t v_isSharedCheck_3071_; 
lean_dec_ref(v_k_2990_);
v_a_3064_ = lean_ctor_get(v___x_3013_, 0);
v_isSharedCheck_3071_ = !lean_is_exclusive(v___x_3013_);
if (v_isSharedCheck_3071_ == 0)
{
v___x_3066_ = v___x_3013_;
v_isShared_3067_ = v_isSharedCheck_3071_;
goto v_resetjp_3065_;
}
else
{
lean_inc(v_a_3064_);
lean_dec(v___x_3013_);
v___x_3066_ = lean_box(0);
v_isShared_3067_ = v_isSharedCheck_3071_;
goto v_resetjp_3065_;
}
v_resetjp_3065_:
{
lean_object* v___x_3069_; 
if (v_isShared_3067_ == 0)
{
v___x_3069_ = v___x_3066_;
goto v_reusejp_3068_;
}
else
{
lean_object* v_reuseFailAlloc_3070_; 
v_reuseFailAlloc_3070_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3070_, 0, v_a_3064_);
v___x_3069_ = v_reuseFailAlloc_3070_;
goto v_reusejp_3068_;
}
v_reusejp_3068_:
{
return v___x_3069_;
}
}
}
v___jp_3005_:
{
lean_object* v___x_3009_; uint8_t v___x_3010_; 
v___x_3009_ = lean_array_get_size(v___y_3008_);
v___x_3010_ = lean_nat_dec_lt(v___x_2998_, v___x_3009_);
if (v___x_3010_ == 0)
{
lean_dec_ref(v___y_3008_);
lean_dec_ref(v___y_3007_);
return v___y_3006_;
}
else
{
size_t v___x_3011_; lean_object* v___x_3012_; 
lean_dec_ref(v___y_3006_);
v___x_3011_ = lean_usize_of_nat(v___x_3009_);
v___x_3012_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__2___redArg(v___y_3008_, v___x_3004_, v___x_3011_, v___y_3007_, v_a_2991_);
lean_dec_ref(v___y_3008_);
return v___x_3012_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt___boxed(lean_object* v_altLiveVars_3072_, lean_object* v_k_3073_, lean_object* v_a_3074_, lean_object* v_a_3075_, lean_object* v_a_3076_, lean_object* v_a_3077_, lean_object* v_a_3078_, lean_object* v_a_3079_, lean_object* v_a_3080_){
_start:
{
lean_object* v_res_3081_; 
v_res_3081_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt(v_altLiveVars_3072_, v_k_3073_, v_a_3074_, v_a_3075_, v_a_3076_, v_a_3077_, v_a_3078_, v_a_3079_);
lean_dec(v_a_3079_);
lean_dec_ref(v_a_3078_);
lean_dec(v_a_3077_);
lean_dec_ref(v_a_3076_);
lean_dec(v_a_3075_);
lean_dec_ref(v_a_3074_);
lean_dec_ref(v_altLiveVars_3072_);
return v_res_3081_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__0(lean_object* v_altLiveVars_3082_, lean_object* v_a_3083_, lean_object* v_a_3084_, lean_object* v___y_3085_, lean_object* v___y_3086_, lean_object* v___y_3087_, lean_object* v___y_3088_, lean_object* v___y_3089_, lean_object* v___y_3090_){
_start:
{
lean_object* v___x_3092_; 
v___x_3092_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__0___redArg(v_altLiveVars_3082_, v_a_3083_, v_a_3084_, v___y_3085_, v___y_3086_);
return v___x_3092_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__0___boxed(lean_object* v_altLiveVars_3093_, lean_object* v_a_3094_, lean_object* v_a_3095_, lean_object* v___y_3096_, lean_object* v___y_3097_, lean_object* v___y_3098_, lean_object* v___y_3099_, lean_object* v___y_3100_, lean_object* v___y_3101_, lean_object* v___y_3102_){
_start:
{
lean_object* v_res_3103_; 
v_res_3103_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__0(v_altLiveVars_3093_, v_a_3094_, v_a_3095_, v___y_3096_, v___y_3097_, v___y_3098_, v___y_3099_, v___y_3100_, v___y_3101_);
lean_dec(v___y_3101_);
lean_dec_ref(v___y_3100_);
lean_dec(v___y_3099_);
lean_dec_ref(v___y_3098_);
lean_dec(v___y_3097_);
lean_dec_ref(v___y_3096_);
lean_dec(v_a_3094_);
lean_dec_ref(v_altLiveVars_3093_);
return v_res_3103_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__2(lean_object* v_as_3104_, size_t v_i_3105_, size_t v_stop_3106_, lean_object* v_b_3107_, lean_object* v___y_3108_, lean_object* v___y_3109_, lean_object* v___y_3110_, lean_object* v___y_3111_, lean_object* v___y_3112_, lean_object* v___y_3113_){
_start:
{
lean_object* v___x_3115_; 
v___x_3115_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__2___redArg(v_as_3104_, v_i_3105_, v_stop_3106_, v_b_3107_, v___y_3108_);
return v___x_3115_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__2___boxed(lean_object* v_as_3116_, lean_object* v_i_3117_, lean_object* v_stop_3118_, lean_object* v_b_3119_, lean_object* v___y_3120_, lean_object* v___y_3121_, lean_object* v___y_3122_, lean_object* v___y_3123_, lean_object* v___y_3124_, lean_object* v___y_3125_, lean_object* v___y_3126_){
_start:
{
size_t v_i_boxed_3127_; size_t v_stop_boxed_3128_; lean_object* v_res_3129_; 
v_i_boxed_3127_ = lean_unbox_usize(v_i_3117_);
lean_dec(v_i_3117_);
v_stop_boxed_3128_ = lean_unbox_usize(v_stop_3118_);
lean_dec(v_stop_3118_);
v_res_3129_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__2(v_as_3116_, v_i_boxed_3127_, v_stop_boxed_3128_, v_b_3119_, v___y_3120_, v___y_3121_, v___y_3122_, v___y_3123_, v___y_3124_, v___y_3125_);
lean_dec(v___y_3125_);
lean_dec_ref(v___y_3124_);
lean_dec(v___y_3123_);
lean_dec_ref(v___y_3122_);
lean_dec(v___y_3121_);
lean_dec_ref(v___y_3120_);
lean_dec_ref(v_as_3116_);
return v_res_3129_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3(lean_object* v_n_3130_, lean_object* v_as_3131_, lean_object* v_lo_3132_, lean_object* v_hi_3133_, lean_object* v_w_3134_, lean_object* v_hlo_3135_, lean_object* v_hhi_3136_){
_start:
{
lean_object* v___x_3137_; 
v___x_3137_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___redArg(v_n_3130_, v_as_3131_, v_lo_3132_, v_hi_3133_);
return v___x_3137_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3___boxed(lean_object* v_n_3138_, lean_object* v_as_3139_, lean_object* v_lo_3140_, lean_object* v_hi_3141_, lean_object* v_w_3142_, lean_object* v_hlo_3143_, lean_object* v_hhi_3144_){
_start:
{
lean_object* v_res_3145_; 
v_res_3145_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3(v_n_3138_, v_as_3139_, v_lo_3140_, v_hi_3141_, v_w_3142_, v_hlo_3143_, v_hhi_3144_);
lean_dec(v_hi_3141_);
lean_dec(v_n_3138_);
return v_res_3145_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__4(lean_object* v_as_3146_, size_t v_i_3147_, size_t v_stop_3148_, lean_object* v_b_3149_, lean_object* v___y_3150_, lean_object* v___y_3151_, lean_object* v___y_3152_, lean_object* v___y_3153_, lean_object* v___y_3154_, lean_object* v___y_3155_){
_start:
{
lean_object* v___x_3157_; 
v___x_3157_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__4___redArg(v_as_3146_, v_i_3147_, v_stop_3148_, v_b_3149_, v___y_3150_);
return v___x_3157_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__4___boxed(lean_object* v_as_3158_, lean_object* v_i_3159_, lean_object* v_stop_3160_, lean_object* v_b_3161_, lean_object* v___y_3162_, lean_object* v___y_3163_, lean_object* v___y_3164_, lean_object* v___y_3165_, lean_object* v___y_3166_, lean_object* v___y_3167_, lean_object* v___y_3168_){
_start:
{
size_t v_i_boxed_3169_; size_t v_stop_boxed_3170_; lean_object* v_res_3171_; 
v_i_boxed_3169_ = lean_unbox_usize(v_i_3159_);
lean_dec(v_i_3159_);
v_stop_boxed_3170_ = lean_unbox_usize(v_stop_3160_);
lean_dec(v_stop_3160_);
v_res_3171_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__4(v_as_3158_, v_i_boxed_3169_, v_stop_boxed_3170_, v_b_3161_, v___y_3162_, v___y_3163_, v___y_3164_, v___y_3165_, v___y_3166_, v___y_3167_);
lean_dec(v___y_3167_);
lean_dec_ref(v___y_3166_);
lean_dec(v___y_3165_);
lean_dec_ref(v___y_3164_);
lean_dec(v___y_3163_);
lean_dec_ref(v___y_3162_);
lean_dec_ref(v_as_3158_);
return v_res_3171_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3_spec__3(lean_object* v_n_3172_, lean_object* v_lo_3173_, lean_object* v_hi_3174_, lean_object* v_hhi_3175_, lean_object* v_pivot_3176_, lean_object* v_as_3177_, lean_object* v_i_3178_, lean_object* v_k_3179_, lean_object* v_ilo_3180_, lean_object* v_ik_3181_, lean_object* v_w_3182_){
_start:
{
lean_object* v___x_3183_; 
v___x_3183_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3_spec__3___redArg(v_hi_3174_, v_pivot_3176_, v_as_3177_, v_i_3178_, v_k_3179_);
return v___x_3183_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3_spec__3___boxed(lean_object* v_n_3184_, lean_object* v_lo_3185_, lean_object* v_hi_3186_, lean_object* v_hhi_3187_, lean_object* v_pivot_3188_, lean_object* v_as_3189_, lean_object* v_i_3190_, lean_object* v_k_3191_, lean_object* v_ilo_3192_, lean_object* v_ik_3193_, lean_object* v_w_3194_){
_start:
{
lean_object* v_res_3195_; 
v_res_3195_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt_spec__3_spec__3(v_n_3184_, v_lo_3185_, v_hi_3186_, v_hhi_3187_, v_pivot_3188_, v_as_3189_, v_i_3190_, v_k_3191_, v_ilo_3192_, v_ik_3193_, v_w_3194_);
lean_dec_ref(v_pivot_3188_);
lean_dec(v_hi_3186_);
lean_dec(v_lo_3185_);
lean_dec(v_n_3184_);
return v_res_3195_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Nat_Fold_0__Nat_allTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc_spec__0___redArg(lean_object* v_args_3196_, lean_object* v_x_3197_, lean_object* v_n_3198_, lean_object* v_i_3199_){
_start:
{
lean_object* v_zero_3200_; uint8_t v_isZero_3201_; 
v_zero_3200_ = lean_unsigned_to_nat(0u);
v_isZero_3201_ = lean_nat_dec_eq(v_i_3199_, v_zero_3200_);
if (v_isZero_3201_ == 1)
{
lean_dec(v_i_3199_);
return v_isZero_3201_;
}
else
{
lean_object* v___x_3202_; lean_object* v___x_3203_; lean_object* v___x_3204_; uint8_t v___x_3205_; 
v___x_3202_ = lean_box(0);
v___x_3203_ = lean_nat_sub(v_n_3198_, v_i_3199_);
v___x_3204_ = lean_array_get_borrowed(v___x_3202_, v_args_3196_, v___x_3203_);
lean_dec(v___x_3203_);
v___x_3205_ = l_Lean_Compiler_LCNF_instBEqArg_beq___redArg(v___x_3204_, v_x_3197_);
if (v___x_3205_ == 0)
{
lean_object* v_one_3206_; lean_object* v_n_3207_; 
v_one_3206_ = lean_unsigned_to_nat(1u);
v_n_3207_ = lean_nat_sub(v_i_3199_, v_one_3206_);
lean_dec(v_i_3199_);
v_i_3199_ = v_n_3207_;
goto _start;
}
else
{
lean_dec(v_i_3199_);
return v_isZero_3201_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_allTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc_spec__0___redArg___boxed(lean_object* v_args_3209_, lean_object* v_x_3210_, lean_object* v_n_3211_, lean_object* v_i_3212_){
_start:
{
uint8_t v_res_3213_; lean_object* v_r_3214_; 
v_res_3213_ = l___private_Init_Data_Nat_Fold_0__Nat_allTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc_spec__0___redArg(v_args_3209_, v_x_3210_, v_n_3211_, v_i_3212_);
lean_dec(v_n_3211_);
lean_dec(v_x_3210_);
lean_dec_ref(v_args_3209_);
v_r_3214_ = lean_box(v_res_3213_);
return v_r_3214_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc(lean_object* v_args_3215_, lean_object* v_i_3216_){
_start:
{
lean_object* v___x_3217_; lean_object* v_x_3218_; uint8_t v___x_3219_; 
v___x_3217_ = lean_box(0);
v_x_3218_ = lean_array_get_borrowed(v___x_3217_, v_args_3215_, v_i_3216_);
lean_inc(v_i_3216_);
v___x_3219_ = l___private_Init_Data_Nat_Fold_0__Nat_allTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc_spec__0___redArg(v_args_3215_, v_x_3218_, v_i_3216_, v_i_3216_);
lean_dec(v_i_3216_);
return v___x_3219_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc___boxed(lean_object* v_args_3220_, lean_object* v_i_3221_){
_start:
{
uint8_t v_res_3222_; lean_object* v_r_3223_; 
v_res_3222_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc(v_args_3220_, v_i_3221_);
lean_dec_ref(v_args_3220_);
v_r_3223_ = lean_box(v_res_3222_);
return v_r_3223_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Nat_Fold_0__Nat_allTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc_spec__0(lean_object* v_args_3224_, lean_object* v_x_3225_, lean_object* v_n_3226_, lean_object* v_i_3227_, lean_object* v_a_3228_){
_start:
{
uint8_t v___x_3229_; 
v___x_3229_ = l___private_Init_Data_Nat_Fold_0__Nat_allTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc_spec__0___redArg(v_args_3224_, v_x_3225_, v_n_3226_, v_i_3227_);
return v___x_3229_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_allTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc_spec__0___boxed(lean_object* v_args_3230_, lean_object* v_x_3231_, lean_object* v_n_3232_, lean_object* v_i_3233_, lean_object* v_a_3234_){
_start:
{
uint8_t v_res_3235_; lean_object* v_r_3236_; 
v_res_3235_ = l___private_Init_Data_Nat_Fold_0__Nat_allTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc_spec__0(v_args_3230_, v_x_3231_, v_n_3232_, v_i_3233_, v_a_3234_);
lean_dec(v_n_3232_);
lean_dec(v_x_3231_);
lean_dec_ref(v_args_3230_);
v_r_3236_ = lean_box(v_res_3235_);
return v_r_3236_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux_spec__0___redArg(lean_object* v_args_3237_, lean_object* v_arg_3238_, lean_object* v_consumeParamPred_3239_, lean_object* v_n_3240_, lean_object* v_i_3241_){
_start:
{
lean_object* v_zero_3242_; uint8_t v_isZero_3243_; 
v_zero_3242_ = lean_unsigned_to_nat(0u);
v_isZero_3243_ = lean_nat_dec_eq(v_i_3241_, v_zero_3242_);
if (v_isZero_3243_ == 1)
{
uint8_t v___x_3244_; 
lean_dec(v_i_3241_);
lean_dec_ref(v_consumeParamPred_3239_);
v___x_3244_ = 0;
return v___x_3244_;
}
else
{
lean_object* v_one_3245_; lean_object* v_n_3246_; lean_object* v___x_3247_; lean_object* v_arg_x27_3248_; 
v_one_3245_ = lean_unsigned_to_nat(1u);
v_n_3246_ = lean_nat_sub(v_i_3241_, v_one_3245_);
v___x_3247_ = lean_nat_sub(v_n_3240_, v_i_3241_);
lean_dec(v_i_3241_);
v_arg_x27_3248_ = lean_array_fget_borrowed(v_args_3237_, v___x_3247_);
if (lean_obj_tag(v_arg_x27_3248_) == 0)
{
lean_dec(v___x_3247_);
v_i_3241_ = v_n_3246_;
goto _start;
}
else
{
lean_object* v_fvarId_3250_; uint8_t v___x_3251_; 
v_fvarId_3250_ = lean_ctor_get(v_arg_x27_3248_, 0);
v___x_3251_ = l_Lean_instBEqFVarId_beq(v_arg_3238_, v_fvarId_3250_);
if (v___x_3251_ == 0)
{
lean_dec(v___x_3247_);
v_i_3241_ = v_n_3246_;
goto _start;
}
else
{
lean_object* v___x_3253_; uint8_t v___x_3254_; 
lean_inc_ref(v_consumeParamPred_3239_);
v___x_3253_ = lean_apply_1(v_consumeParamPred_3239_, v___x_3247_);
v___x_3254_ = lean_unbox(v___x_3253_);
if (v___x_3254_ == 0)
{
lean_dec(v_n_3246_);
lean_dec_ref(v_consumeParamPred_3239_);
return v___x_3251_;
}
else
{
v_i_3241_ = v_n_3246_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux_spec__0___redArg___boxed(lean_object* v_args_3256_, lean_object* v_arg_3257_, lean_object* v_consumeParamPred_3258_, lean_object* v_n_3259_, lean_object* v_i_3260_){
_start:
{
uint8_t v_res_3261_; lean_object* v_r_3262_; 
v_res_3261_ = l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux_spec__0___redArg(v_args_3256_, v_arg_3257_, v_consumeParamPred_3258_, v_n_3259_, v_i_3260_);
lean_dec(v_n_3259_);
lean_dec(v_arg_3257_);
lean_dec_ref(v_args_3256_);
v_r_3262_ = lean_box(v_res_3261_);
return v_r_3262_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux(lean_object* v_arg_3263_, lean_object* v_args_3264_, lean_object* v_consumeParamPred_3265_){
_start:
{
lean_object* v___x_3266_; uint8_t v___x_3267_; 
v___x_3266_ = lean_array_get_size(v_args_3264_);
v___x_3267_ = l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux_spec__0___redArg(v_args_3264_, v_arg_3263_, v_consumeParamPred_3265_, v___x_3266_, v___x_3266_);
return v___x_3267_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux___boxed(lean_object* v_arg_3268_, lean_object* v_args_3269_, lean_object* v_consumeParamPred_3270_){
_start:
{
uint8_t v_res_3271_; lean_object* v_r_3272_; 
v_res_3271_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux(v_arg_3268_, v_args_3269_, v_consumeParamPred_3270_);
lean_dec_ref(v_args_3269_);
lean_dec(v_arg_3268_);
v_r_3272_ = lean_box(v_res_3271_);
return v_r_3272_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux_spec__0(lean_object* v_args_3273_, lean_object* v_arg_3274_, lean_object* v_consumeParamPred_3275_, lean_object* v_n_3276_, lean_object* v_i_3277_, lean_object* v_a_3278_){
_start:
{
uint8_t v___x_3279_; 
v___x_3279_ = l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux_spec__0___redArg(v_args_3273_, v_arg_3274_, v_consumeParamPred_3275_, v_n_3276_, v_i_3277_);
return v___x_3279_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux_spec__0___boxed(lean_object* v_args_3280_, lean_object* v_arg_3281_, lean_object* v_consumeParamPred_3282_, lean_object* v_n_3283_, lean_object* v_i_3284_, lean_object* v_a_3285_){
_start:
{
uint8_t v_res_3286_; lean_object* v_r_3287_; 
v_res_3286_ = l___private_Init_Data_Nat_Fold_0__Nat_anyTR_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux_spec__0(v_args_3280_, v_arg_3281_, v_consumeParamPred_3282_, v_n_3283_, v_i_3284_, v_a_3285_);
lean_dec(v_n_3283_);
lean_dec(v_arg_3281_);
lean_dec_ref(v_args_3280_);
v_r_3287_ = lean_box(v_res_3286_);
return v_r_3287_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam___lam__0___closed__0(void){
_start:
{
lean_object* v___x_3288_; 
v___x_3288_ = l_Lean_Compiler_LCNF_instInhabitedParam_default___redArg();
return v___x_3288_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam___lam__0(lean_object* v_ps_3289_, lean_object* v_i_3290_){
_start:
{
lean_object* v___x_3291_; lean_object* v___x_3292_; uint8_t v_borrow_3293_; 
v___x_3291_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam___lam__0___closed__0, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam___lam__0___closed__0_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam___lam__0___closed__0);
v___x_3292_ = lean_array_get_borrowed(v___x_3291_, v_ps_3289_, v_i_3290_);
v_borrow_3293_ = lean_ctor_get_uint8(v___x_3292_, sizeof(void*)*3);
if (v_borrow_3293_ == 0)
{
uint8_t v___x_3294_; 
v___x_3294_ = 1;
return v___x_3294_;
}
else
{
uint8_t v___x_3295_; 
v___x_3295_ = 0;
return v___x_3295_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam___lam__0___boxed(lean_object* v_ps_3296_, lean_object* v_i_3297_){
_start:
{
uint8_t v_res_3298_; lean_object* v_r_3299_; 
v_res_3298_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam___lam__0(v_ps_3296_, v_i_3297_);
lean_dec(v_i_3297_);
lean_dec_ref(v_ps_3296_);
v_r_3299_ = lean_box(v_res_3298_);
return v_r_3299_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam(lean_object* v_arg_3300_, lean_object* v_args_3301_, lean_object* v_ps_3302_){
_start:
{
lean_object* v___f_3303_; uint8_t v___x_3304_; 
v___f_3303_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3303_, 0, v_ps_3302_);
v___x_3304_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux(v_arg_3300_, v_args_3301_, v___f_3303_);
return v___x_3304_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam___boxed(lean_object* v_arg_3305_, lean_object* v_args_3306_, lean_object* v_ps_3307_){
_start:
{
uint8_t v_res_3308_; lean_object* v_r_3309_; 
v_res_3308_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam(v_arg_3305_, v_args_3306_, v_ps_3307_);
lean_dec_ref(v_args_3306_);
lean_dec(v_arg_3305_);
v_r_3309_ = lean_box(v_res_3308_);
return v_r_3309_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions_spec__0___redArg(lean_object* v_upperBound_3310_, lean_object* v_args_3311_, lean_object* v_arg_3312_, lean_object* v_consumeParamPred_3313_, lean_object* v_a_3314_, lean_object* v_b_3315_){
_start:
{
lean_object* v_a_3317_; uint8_t v___x_3321_; 
v___x_3321_ = lean_nat_dec_lt(v_a_3314_, v_upperBound_3310_);
if (v___x_3321_ == 0)
{
lean_dec(v_a_3314_);
lean_dec_ref(v_consumeParamPred_3313_);
return v_b_3315_;
}
else
{
lean_object* v___x_3322_; 
v___x_3322_ = lean_array_fget_borrowed(v_args_3311_, v_a_3314_);
if (lean_obj_tag(v___x_3322_) == 1)
{
lean_object* v_fvarId_3323_; uint8_t v___x_3324_; 
v_fvarId_3323_ = lean_ctor_get(v___x_3322_, 0);
v___x_3324_ = l_Lean_instBEqFVarId_beq(v_arg_3312_, v_fvarId_3323_);
if (v___x_3324_ == 0)
{
v_a_3317_ = v_b_3315_;
goto v___jp_3316_;
}
else
{
lean_object* v___x_3325_; uint8_t v___x_3326_; 
lean_inc_ref(v_consumeParamPred_3313_);
lean_inc(v_a_3314_);
v___x_3325_ = lean_apply_1(v_consumeParamPred_3313_, v_a_3314_);
v___x_3326_ = lean_unbox(v___x_3325_);
if (v___x_3326_ == 0)
{
v_a_3317_ = v_b_3315_;
goto v___jp_3316_;
}
else
{
lean_object* v___x_3327_; lean_object* v___x_3328_; 
v___x_3327_ = lean_unsigned_to_nat(1u);
v___x_3328_ = lean_nat_add(v_b_3315_, v___x_3327_);
lean_dec(v_b_3315_);
v_a_3317_ = v___x_3328_;
goto v___jp_3316_;
}
}
}
else
{
v_a_3317_ = v_b_3315_;
goto v___jp_3316_;
}
}
v___jp_3316_:
{
lean_object* v___x_3318_; lean_object* v___x_3319_; 
v___x_3318_ = lean_unsigned_to_nat(1u);
v___x_3319_ = lean_nat_add(v_a_3314_, v___x_3318_);
lean_dec(v_a_3314_);
v_a_3314_ = v___x_3319_;
v_b_3315_ = v_a_3317_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions_spec__0___redArg___boxed(lean_object* v_upperBound_3329_, lean_object* v_args_3330_, lean_object* v_arg_3331_, lean_object* v_consumeParamPred_3332_, lean_object* v_a_3333_, lean_object* v_b_3334_){
_start:
{
lean_object* v_res_3335_; 
v_res_3335_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions_spec__0___redArg(v_upperBound_3329_, v_args_3330_, v_arg_3331_, v_consumeParamPred_3332_, v_a_3333_, v_b_3334_);
lean_dec(v_arg_3331_);
lean_dec_ref(v_args_3330_);
lean_dec(v_upperBound_3329_);
return v_res_3335_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions(lean_object* v_arg_3336_, lean_object* v_args_3337_, lean_object* v_consumeParamPred_3338_){
_start:
{
lean_object* v_num_3339_; lean_object* v___x_3340_; lean_object* v___x_3341_; 
v_num_3339_ = lean_unsigned_to_nat(0u);
v___x_3340_ = lean_array_get_size(v_args_3337_);
v___x_3341_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions_spec__0___redArg(v___x_3340_, v_args_3337_, v_arg_3336_, v_consumeParamPred_3338_, v_num_3339_, v_num_3339_);
return v___x_3341_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions___boxed(lean_object* v_arg_3342_, lean_object* v_args_3343_, lean_object* v_consumeParamPred_3344_){
_start:
{
lean_object* v_res_3345_; 
v_res_3345_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions(v_arg_3342_, v_args_3343_, v_consumeParamPred_3344_);
lean_dec_ref(v_args_3343_);
lean_dec(v_arg_3342_);
return v_res_3345_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions_spec__0(lean_object* v_upperBound_3346_, lean_object* v_args_3347_, lean_object* v_arg_3348_, lean_object* v_consumeParamPred_3349_, lean_object* v_inst_3350_, lean_object* v_R_3351_, lean_object* v_a_3352_, lean_object* v_b_3353_, lean_object* v_c_3354_){
_start:
{
lean_object* v___x_3355_; 
v___x_3355_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions_spec__0___redArg(v_upperBound_3346_, v_args_3347_, v_arg_3348_, v_consumeParamPred_3349_, v_a_3352_, v_b_3353_);
return v___x_3355_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions_spec__0___boxed(lean_object* v_upperBound_3356_, lean_object* v_args_3357_, lean_object* v_arg_3358_, lean_object* v_consumeParamPred_3359_, lean_object* v_inst_3360_, lean_object* v_R_3361_, lean_object* v_a_3362_, lean_object* v_b_3363_, lean_object* v_c_3364_){
_start:
{
lean_object* v_res_3365_; 
v_res_3365_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions_spec__0(v_upperBound_3356_, v_args_3357_, v_arg_3358_, v_consumeParamPred_3359_, v_inst_3360_, v_R_3361_, v_a_3362_, v_b_3363_, v_c_3364_);
lean_dec(v_arg_3358_);
lean_dec_ref(v_args_3357_);
lean_dec(v_upperBound_3356_);
return v_res_3365_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg___lam__1(lean_object* v_fvarId_3366_, lean_object* v_b_3367_, uint8_t v___x_3368_, lean_object* v_numIncs_3369_, lean_object* v___y_3370_, lean_object* v___y_3371_, lean_object* v___y_3372_, lean_object* v___y_3373_, lean_object* v___y_3374_, lean_object* v___y_3375_){
_start:
{
lean_object* v_a_3378_; lean_object* v___x_3381_; uint8_t v___x_3382_; 
v___x_3381_ = lean_unsigned_to_nat(0u);
v___x_3382_ = lean_nat_dec_eq(v_numIncs_3369_, v___x_3381_);
if (v___x_3382_ == 0)
{
lean_object* v_varMap_3383_; lean_object* v___x_3384_; uint8_t v_isDefiniteRef_3385_; uint8_t v_persistent_3386_; uint8_t v___y_3388_; 
v_varMap_3383_ = lean_ctor_get(v___y_3370_, 3);
v___x_3384_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0(v_varMap_3383_, v_fvarId_3366_);
v_isDefiniteRef_3385_ = lean_ctor_get_uint8(v___x_3384_, sizeof(void*)*2 + 1);
v_persistent_3386_ = lean_ctor_get_uint8(v___x_3384_, sizeof(void*)*2 + 2);
lean_dec_ref(v___x_3384_);
if (v_isDefiniteRef_3385_ == 0)
{
v___y_3388_ = v___x_3368_;
goto v___jp_3387_;
}
else
{
v___y_3388_ = v___x_3382_;
goto v___jp_3387_;
}
v___jp_3387_:
{
lean_object* v___x_3389_; 
v___x_3389_ = lean_alloc_ctor(11, 3, 2);
lean_ctor_set(v___x_3389_, 0, v_fvarId_3366_);
lean_ctor_set(v___x_3389_, 1, v_numIncs_3369_);
lean_ctor_set(v___x_3389_, 2, v_b_3367_);
lean_ctor_set_uint8(v___x_3389_, sizeof(void*)*3, v___y_3388_);
lean_ctor_set_uint8(v___x_3389_, sizeof(void*)*3 + 1, v_persistent_3386_);
v_a_3378_ = v___x_3389_;
goto v___jp_3377_;
}
}
else
{
lean_dec(v_numIncs_3369_);
lean_dec(v_fvarId_3366_);
v_a_3378_ = v_b_3367_;
goto v___jp_3377_;
}
v___jp_3377_:
{
lean_object* v___x_3379_; lean_object* v___x_3380_; 
v___x_3379_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3379_, 0, v_a_3378_);
v___x_3380_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3380_, 0, v___x_3379_);
return v___x_3380_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg___lam__1___boxed(lean_object* v_fvarId_3390_, lean_object* v_b_3391_, lean_object* v___x_3392_, lean_object* v_numIncs_3393_, lean_object* v___y_3394_, lean_object* v___y_3395_, lean_object* v___y_3396_, lean_object* v___y_3397_, lean_object* v___y_3398_, lean_object* v___y_3399_, lean_object* v___y_3400_){
_start:
{
uint8_t v___x_7406__boxed_3401_; lean_object* v_res_3402_; 
v___x_7406__boxed_3401_ = lean_unbox(v___x_3392_);
v_res_3402_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg___lam__1(v_fvarId_3390_, v_b_3391_, v___x_7406__boxed_3401_, v_numIncs_3393_, v___y_3394_, v___y_3395_, v___y_3396_, v___y_3397_, v___y_3398_, v___y_3399_);
lean_dec(v___y_3399_);
lean_dec_ref(v___y_3398_);
lean_dec(v___y_3397_);
lean_dec_ref(v___y_3396_);
lean_dec(v___y_3395_);
lean_dec_ref(v___y_3394_);
return v_res_3402_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg___lam__0(lean_object* v_b_3403_, lean_object* v_x_3404_, lean_object* v___y_3405_, lean_object* v___y_3406_, lean_object* v___y_3407_, lean_object* v___y_3408_, lean_object* v___y_3409_, lean_object* v___y_3410_){
_start:
{
lean_object* v___x_3412_; lean_object* v___x_3413_; 
v___x_3412_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3412_, 0, v_b_3403_);
v___x_3413_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3413_, 0, v___x_3412_);
return v___x_3413_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg___lam__0___boxed(lean_object* v_b_3414_, lean_object* v_x_3415_, lean_object* v___y_3416_, lean_object* v___y_3417_, lean_object* v___y_3418_, lean_object* v___y_3419_, lean_object* v___y_3420_, lean_object* v___y_3421_, lean_object* v___y_3422_){
_start:
{
lean_object* v_res_3423_; 
v_res_3423_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg___lam__0(v_b_3414_, v_x_3415_, v___y_3416_, v___y_3417_, v___y_3418_, v___y_3419_, v___y_3420_, v___y_3421_);
lean_dec(v___y_3421_);
lean_dec_ref(v___y_3420_);
lean_dec(v___y_3419_);
lean_dec_ref(v___y_3418_);
lean_dec(v___y_3417_);
lean_dec_ref(v___y_3416_);
lean_dec(v_x_3415_);
return v_res_3423_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg(lean_object* v_upperBound_3424_, lean_object* v_args_3425_, lean_object* v_consumeParamPred_3426_, lean_object* v_a_3427_, lean_object* v_b_3428_, lean_object* v___y_3429_, lean_object* v___y_3430_, lean_object* v___y_3431_, lean_object* v___y_3432_, lean_object* v___y_3433_, lean_object* v___y_3434_){
_start:
{
lean_object* v_a_3437_; lean_object* v___y_3442_; uint8_t v___x_3461_; 
v___x_3461_ = lean_nat_dec_lt(v_a_3427_, v_upperBound_3424_);
if (v___x_3461_ == 0)
{
lean_object* v___x_3462_; 
lean_dec(v_a_3427_);
lean_dec_ref(v_consumeParamPred_3426_);
v___x_3462_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3462_, 0, v_b_3428_);
return v___x_3462_;
}
else
{
lean_object* v___x_3463_; 
v___x_3463_ = lean_array_fget(v_args_3425_, v_a_3427_);
switch(lean_obj_tag(v___x_3463_))
{
case 0:
{
lean_object* v___x_3464_; lean_object* v___x_3465_; 
v___x_3464_ = lean_box(0);
v___x_3465_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg___lam__0(v_b_3428_, v___x_3464_, v___y_3429_, v___y_3430_, v___y_3431_, v___y_3432_, v___y_3433_, v___y_3434_);
v___y_3442_ = v___x_3465_;
goto v___jp_3441_;
}
case 1:
{
lean_object* v_fvarId_3466_; lean_object* v_varMap_3467_; lean_object* v___x_3468_; uint8_t v_isPossibleRef_3469_; 
v_fvarId_3466_ = lean_ctor_get(v___x_3463_, 0);
lean_inc(v_fvarId_3466_);
lean_dec_ref_known(v___x_3463_, 1);
v_varMap_3467_ = lean_ctor_get(v___y_3429_, 3);
v___x_3468_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0(v_varMap_3467_, v_fvarId_3466_);
v_isPossibleRef_3469_ = lean_ctor_get_uint8(v___x_3468_, sizeof(void*)*2);
lean_dec_ref(v___x_3468_);
if (v_isPossibleRef_3469_ == 0)
{
lean_dec(v_fvarId_3466_);
v_a_3437_ = v_b_3428_;
goto v___jp_3436_;
}
else
{
uint8_t v___x_3470_; 
lean_inc(v_a_3427_);
v___x_3470_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc(v_args_3425_, v_a_3427_);
if (v___x_3470_ == 0)
{
lean_dec(v_fvarId_3466_);
v_a_3437_ = v_b_3428_;
goto v___jp_3436_;
}
else
{
lean_object* v___x_3471_; lean_object* v___x_3472_; lean_object* v_vars_3473_; uint8_t v___x_3474_; lean_object* v___x_3475_; 
lean_inc_ref(v_consumeParamPred_3426_);
v___x_3471_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_getNumConsumptions(v_fvarId_3466_, v_args_3425_, v_consumeParamPred_3426_);
v___x_3472_ = lean_st_ref_get(v___y_3430_);
v_vars_3473_ = lean_ctor_get(v___x_3472_, 0);
lean_inc_ref(v_vars_3473_);
lean_dec(v___x_3472_);
v___x_3474_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_vars_3473_, v_fvarId_3466_);
lean_dec_ref(v_vars_3473_);
v___x_3475_ = lean_st_ref_get(v___y_3430_);
if (v___x_3474_ == 0)
{
lean_object* v_borrows_3478_; uint8_t v___x_3479_; 
v_borrows_3478_ = lean_ctor_get(v___x_3475_, 1);
lean_inc_ref(v_borrows_3478_);
lean_dec(v___x_3475_);
v___x_3479_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_borrows_3478_, v_fvarId_3466_);
lean_dec_ref(v_borrows_3478_);
if (v___x_3479_ == 0)
{
uint8_t v___x_3480_; 
lean_inc_ref(v_consumeParamPred_3426_);
v___x_3480_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParamAux(v_fvarId_3466_, v_args_3425_, v_consumeParamPred_3426_);
if (v___x_3480_ == 0)
{
lean_object* v___x_3481_; lean_object* v___x_3482_; lean_object* v___x_3483_; 
v___x_3481_ = lean_unsigned_to_nat(1u);
v___x_3482_ = lean_nat_sub(v___x_3471_, v___x_3481_);
lean_dec(v___x_3471_);
v___x_3483_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg___lam__1(v_fvarId_3466_, v_b_3428_, v___x_3461_, v___x_3482_, v___y_3429_, v___y_3430_, v___y_3431_, v___y_3432_, v___y_3433_, v___y_3434_);
v___y_3442_ = v___x_3483_;
goto v___jp_3441_;
}
else
{
goto v___jp_3476_;
}
}
else
{
goto v___jp_3476_;
}
}
else
{
lean_dec(v___x_3475_);
goto v___jp_3476_;
}
v___jp_3476_:
{
lean_object* v___x_3477_; 
v___x_3477_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg___lam__1(v_fvarId_3466_, v_b_3428_, v___x_3461_, v___x_3471_, v___y_3429_, v___y_3430_, v___y_3431_, v___y_3432_, v___y_3433_, v___y_3434_);
v___y_3442_ = v___x_3477_;
goto v___jp_3441_;
}
}
}
}
default: 
{
lean_object* v_expr_3484_; lean_object* v___x_3486_; uint8_t v_isShared_3487_; uint8_t v_isSharedCheck_3492_; 
v_expr_3484_ = lean_ctor_get(v___x_3463_, 0);
v_isSharedCheck_3492_ = !lean_is_exclusive(v___x_3463_);
if (v_isSharedCheck_3492_ == 0)
{
v___x_3486_ = v___x_3463_;
v_isShared_3487_ = v_isSharedCheck_3492_;
goto v_resetjp_3485_;
}
else
{
lean_inc(v_expr_3484_);
lean_dec(v___x_3463_);
v___x_3486_ = lean_box(0);
v_isShared_3487_ = v_isSharedCheck_3492_;
goto v_resetjp_3485_;
}
v_resetjp_3485_:
{
lean_object* v___x_3489_; 
if (v_isShared_3487_ == 0)
{
v___x_3489_ = v___x_3486_;
goto v_reusejp_3488_;
}
else
{
lean_object* v_reuseFailAlloc_3491_; 
v_reuseFailAlloc_3491_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3491_, 0, v_expr_3484_);
v___x_3489_ = v_reuseFailAlloc_3491_;
goto v_reusejp_3488_;
}
v_reusejp_3488_:
{
lean_object* v___x_3490_; 
v___x_3490_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg___lam__0(v_b_3428_, v___x_3489_, v___y_3429_, v___y_3430_, v___y_3431_, v___y_3432_, v___y_3433_, v___y_3434_);
lean_dec_ref(v___x_3489_);
v___y_3442_ = v___x_3490_;
goto v___jp_3441_;
}
}
}
}
}
v___jp_3436_:
{
lean_object* v___x_3438_; lean_object* v___x_3439_; 
v___x_3438_ = lean_unsigned_to_nat(1u);
v___x_3439_ = lean_nat_add(v_a_3427_, v___x_3438_);
lean_dec(v_a_3427_);
v_a_3427_ = v___x_3439_;
v_b_3428_ = v_a_3437_;
goto _start;
}
v___jp_3441_:
{
if (lean_obj_tag(v___y_3442_) == 0)
{
lean_object* v_a_3443_; lean_object* v___x_3445_; uint8_t v_isShared_3446_; uint8_t v_isSharedCheck_3452_; 
v_a_3443_ = lean_ctor_get(v___y_3442_, 0);
v_isSharedCheck_3452_ = !lean_is_exclusive(v___y_3442_);
if (v_isSharedCheck_3452_ == 0)
{
v___x_3445_ = v___y_3442_;
v_isShared_3446_ = v_isSharedCheck_3452_;
goto v_resetjp_3444_;
}
else
{
lean_inc(v_a_3443_);
lean_dec(v___y_3442_);
v___x_3445_ = lean_box(0);
v_isShared_3446_ = v_isSharedCheck_3452_;
goto v_resetjp_3444_;
}
v_resetjp_3444_:
{
if (lean_obj_tag(v_a_3443_) == 0)
{
lean_object* v_a_3447_; lean_object* v___x_3449_; 
lean_dec(v_a_3427_);
lean_dec_ref(v_consumeParamPred_3426_);
v_a_3447_ = lean_ctor_get(v_a_3443_, 0);
lean_inc(v_a_3447_);
lean_dec_ref_known(v_a_3443_, 1);
if (v_isShared_3446_ == 0)
{
lean_ctor_set(v___x_3445_, 0, v_a_3447_);
v___x_3449_ = v___x_3445_;
goto v_reusejp_3448_;
}
else
{
lean_object* v_reuseFailAlloc_3450_; 
v_reuseFailAlloc_3450_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3450_, 0, v_a_3447_);
v___x_3449_ = v_reuseFailAlloc_3450_;
goto v_reusejp_3448_;
}
v_reusejp_3448_:
{
return v___x_3449_;
}
}
else
{
lean_object* v_a_3451_; 
lean_del_object(v___x_3445_);
v_a_3451_ = lean_ctor_get(v_a_3443_, 0);
lean_inc(v_a_3451_);
lean_dec_ref_known(v_a_3443_, 1);
v_a_3437_ = v_a_3451_;
goto v___jp_3436_;
}
}
}
else
{
lean_object* v_a_3453_; lean_object* v___x_3455_; uint8_t v_isShared_3456_; uint8_t v_isSharedCheck_3460_; 
lean_dec(v_a_3427_);
lean_dec_ref(v_consumeParamPred_3426_);
v_a_3453_ = lean_ctor_get(v___y_3442_, 0);
v_isSharedCheck_3460_ = !lean_is_exclusive(v___y_3442_);
if (v_isSharedCheck_3460_ == 0)
{
v___x_3455_ = v___y_3442_;
v_isShared_3456_ = v_isSharedCheck_3460_;
goto v_resetjp_3454_;
}
else
{
lean_inc(v_a_3453_);
lean_dec(v___y_3442_);
v___x_3455_ = lean_box(0);
v_isShared_3456_ = v_isSharedCheck_3460_;
goto v_resetjp_3454_;
}
v_resetjp_3454_:
{
lean_object* v___x_3458_; 
if (v_isShared_3456_ == 0)
{
v___x_3458_ = v___x_3455_;
goto v_reusejp_3457_;
}
else
{
lean_object* v_reuseFailAlloc_3459_; 
v_reuseFailAlloc_3459_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3459_, 0, v_a_3453_);
v___x_3458_ = v_reuseFailAlloc_3459_;
goto v_reusejp_3457_;
}
v_reusejp_3457_:
{
return v___x_3458_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg___boxed(lean_object* v_upperBound_3493_, lean_object* v_args_3494_, lean_object* v_consumeParamPred_3495_, lean_object* v_a_3496_, lean_object* v_b_3497_, lean_object* v___y_3498_, lean_object* v___y_3499_, lean_object* v___y_3500_, lean_object* v___y_3501_, lean_object* v___y_3502_, lean_object* v___y_3503_, lean_object* v___y_3504_){
_start:
{
lean_object* v_res_3505_; 
v_res_3505_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg(v_upperBound_3493_, v_args_3494_, v_consumeParamPred_3495_, v_a_3496_, v_b_3497_, v___y_3498_, v___y_3499_, v___y_3500_, v___y_3501_, v___y_3502_, v___y_3503_);
lean_dec(v___y_3503_);
lean_dec_ref(v___y_3502_);
lean_dec(v___y_3501_);
lean_dec_ref(v___y_3500_);
lean_dec(v___y_3499_);
lean_dec_ref(v___y_3498_);
lean_dec_ref(v_args_3494_);
lean_dec(v_upperBound_3493_);
return v_res_3505_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux(lean_object* v_args_3506_, lean_object* v_consumeParamPred_3507_, lean_object* v_k_3508_, lean_object* v_a_3509_, lean_object* v_a_3510_, lean_object* v_a_3511_, lean_object* v_a_3512_, lean_object* v_a_3513_, lean_object* v_a_3514_){
_start:
{
lean_object* v___x_3516_; lean_object* v___x_3517_; lean_object* v___x_3518_; 
v___x_3516_ = lean_unsigned_to_nat(0u);
v___x_3517_ = lean_array_get_size(v_args_3506_);
v___x_3518_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg(v___x_3517_, v_args_3506_, v_consumeParamPred_3507_, v___x_3516_, v_k_3508_, v_a_3509_, v_a_3510_, v_a_3511_, v_a_3512_, v_a_3513_, v_a_3514_);
return v___x_3518_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux___boxed(lean_object* v_args_3519_, lean_object* v_consumeParamPred_3520_, lean_object* v_k_3521_, lean_object* v_a_3522_, lean_object* v_a_3523_, lean_object* v_a_3524_, lean_object* v_a_3525_, lean_object* v_a_3526_, lean_object* v_a_3527_, lean_object* v_a_3528_){
_start:
{
lean_object* v_res_3529_; 
v_res_3529_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux(v_args_3519_, v_consumeParamPred_3520_, v_k_3521_, v_a_3522_, v_a_3523_, v_a_3524_, v_a_3525_, v_a_3526_, v_a_3527_);
lean_dec(v_a_3527_);
lean_dec_ref(v_a_3526_);
lean_dec(v_a_3525_);
lean_dec_ref(v_a_3524_);
lean_dec(v_a_3523_);
lean_dec_ref(v_a_3522_);
lean_dec_ref(v_args_3519_);
return v_res_3529_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0(lean_object* v_upperBound_3530_, lean_object* v_args_3531_, lean_object* v_consumeParamPred_3532_, lean_object* v_inst_3533_, lean_object* v_R_3534_, lean_object* v_a_3535_, lean_object* v_b_3536_, lean_object* v_c_3537_, lean_object* v___y_3538_, lean_object* v___y_3539_, lean_object* v___y_3540_, lean_object* v___y_3541_, lean_object* v___y_3542_, lean_object* v___y_3543_){
_start:
{
lean_object* v___x_3545_; 
v___x_3545_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___redArg(v_upperBound_3530_, v_args_3531_, v_consumeParamPred_3532_, v_a_3535_, v_b_3536_, v___y_3538_, v___y_3539_, v___y_3540_, v___y_3541_, v___y_3542_, v___y_3543_);
return v___x_3545_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0___boxed(lean_object* v_upperBound_3546_, lean_object* v_args_3547_, lean_object* v_consumeParamPred_3548_, lean_object* v_inst_3549_, lean_object* v_R_3550_, lean_object* v_a_3551_, lean_object* v_b_3552_, lean_object* v_c_3553_, lean_object* v___y_3554_, lean_object* v___y_3555_, lean_object* v___y_3556_, lean_object* v___y_3557_, lean_object* v___y_3558_, lean_object* v___y_3559_, lean_object* v___y_3560_){
_start:
{
lean_object* v_res_3561_; 
v_res_3561_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux_spec__0(v_upperBound_3546_, v_args_3547_, v_consumeParamPred_3548_, v_inst_3549_, v_R_3550_, v_a_3551_, v_b_3552_, v_c_3553_, v___y_3554_, v___y_3555_, v___y_3556_, v___y_3557_, v___y_3558_, v___y_3559_);
lean_dec(v___y_3559_);
lean_dec_ref(v___y_3558_);
lean_dec(v___y_3557_);
lean_dec_ref(v___y_3556_);
lean_dec(v___y_3555_);
lean_dec_ref(v___y_3554_);
lean_dec_ref(v_args_3547_);
lean_dec(v_upperBound_3546_);
return v_res_3561_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBefore(lean_object* v_args_3562_, lean_object* v_ps_3563_, lean_object* v_k_3564_, lean_object* v_a_3565_, lean_object* v_a_3566_, lean_object* v_a_3567_, lean_object* v_a_3568_, lean_object* v_a_3569_, lean_object* v_a_3570_){
_start:
{
lean_object* v___f_3572_; lean_object* v___x_3573_; 
v___f_3572_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3572_, 0, v_ps_3563_);
v___x_3573_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux(v_args_3562_, v___f_3572_, v_k_3564_, v_a_3565_, v_a_3566_, v_a_3567_, v_a_3568_, v_a_3569_, v_a_3570_);
return v___x_3573_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBefore___boxed(lean_object* v_args_3574_, lean_object* v_ps_3575_, lean_object* v_k_3576_, lean_object* v_a_3577_, lean_object* v_a_3578_, lean_object* v_a_3579_, lean_object* v_a_3580_, lean_object* v_a_3581_, lean_object* v_a_3582_, lean_object* v_a_3583_){
_start:
{
lean_object* v_res_3584_; 
v_res_3584_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBefore(v_args_3574_, v_ps_3575_, v_k_3576_, v_a_3577_, v_a_3578_, v_a_3579_, v_a_3580_, v_a_3581_, v_a_3582_);
lean_dec(v_a_3582_);
lean_dec_ref(v_a_3581_);
lean_dec(v_a_3580_);
lean_dec_ref(v_a_3579_);
lean_dec(v_a_3578_);
lean_dec_ref(v_a_3577_);
lean_dec_ref(v_args_3574_);
return v_res_3584_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll___lam__0(lean_object* v_x_3585_){
_start:
{
uint8_t v___x_3586_; 
v___x_3586_ = 1;
return v___x_3586_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll___lam__0___boxed(lean_object* v_x_3587_){
_start:
{
uint8_t v_res_3588_; lean_object* v_r_3589_; 
v_res_3588_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll___lam__0(v_x_3587_);
lean_dec(v_x_3587_);
v_r_3589_ = lean_box(v_res_3588_);
return v_r_3589_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll(lean_object* v_args_3591_, lean_object* v_k_3592_, lean_object* v_a_3593_, lean_object* v_a_3594_, lean_object* v_a_3595_, lean_object* v_a_3596_, lean_object* v_a_3597_, lean_object* v_a_3598_){
_start:
{
lean_object* v___f_3600_; lean_object* v___x_3601_; 
v___f_3600_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll___closed__0));
v___x_3601_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeAux(v_args_3591_, v___f_3600_, v_k_3592_, v_a_3593_, v_a_3594_, v_a_3595_, v_a_3596_, v_a_3597_, v_a_3598_);
return v___x_3601_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll___boxed(lean_object* v_args_3602_, lean_object* v_k_3603_, lean_object* v_a_3604_, lean_object* v_a_3605_, lean_object* v_a_3606_, lean_object* v_a_3607_, lean_object* v_a_3608_, lean_object* v_a_3609_, lean_object* v_a_3610_){
_start:
{
lean_object* v_res_3611_; 
v_res_3611_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll(v_args_3602_, v_k_3603_, v_a_3604_, v_a_3605_, v_a_3606_, v_a_3607_, v_a_3608_, v_a_3609_);
lean_dec(v_a_3609_);
lean_dec_ref(v_a_3608_);
lean_dec(v_a_3607_);
lean_dec_ref(v_a_3606_);
lean_dec(v_a_3605_);
lean_dec_ref(v_a_3604_);
lean_dec_ref(v_args_3602_);
return v_res_3611_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp_spec__0___redArg(lean_object* v_upperBound_3612_, lean_object* v_args_3613_, lean_object* v_ps_3614_, lean_object* v_a_3615_, lean_object* v_b_3616_, lean_object* v___y_3617_, lean_object* v___y_3618_){
_start:
{
lean_object* v_a_3621_; uint8_t v___x_3625_; 
v___x_3625_ = lean_nat_dec_lt(v_a_3615_, v_upperBound_3612_);
if (v___x_3625_ == 0)
{
lean_object* v___x_3626_; 
lean_dec(v_a_3615_);
lean_dec_ref(v_ps_3614_);
v___x_3626_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3626_, 0, v_b_3616_);
return v___x_3626_;
}
else
{
lean_object* v___x_3627_; 
v___x_3627_ = lean_array_fget_borrowed(v_args_3613_, v_a_3615_);
if (lean_obj_tag(v___x_3627_) == 0)
{
v_a_3621_ = v_b_3616_;
goto v___jp_3620_;
}
else
{
lean_object* v_fvarId_3628_; lean_object* v_varMap_3629_; lean_object* v___x_3630_; lean_object* v___x_3631_; lean_object* v_vars_3632_; uint8_t v___x_3633_; lean_object* v___x_3634_; uint8_t v_isPossibleRef_3635_; 
v_fvarId_3628_ = lean_ctor_get(v___x_3627_, 0);
v_varMap_3629_ = lean_ctor_get(v___y_3617_, 3);
v___x_3630_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0(v_varMap_3629_, v_fvarId_3628_);
v___x_3631_ = lean_st_ref_get(v___y_3618_);
v_vars_3632_ = lean_ctor_get(v___x_3631_, 0);
lean_inc_ref(v_vars_3632_);
lean_dec(v___x_3631_);
v___x_3633_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_vars_3632_, v_fvarId_3628_);
lean_dec_ref(v_vars_3632_);
v___x_3634_ = lean_st_ref_get(v___y_3618_);
v_isPossibleRef_3635_ = lean_ctor_get_uint8(v___x_3630_, sizeof(void*)*2);
lean_dec_ref(v___x_3630_);
if (v_isPossibleRef_3635_ == 0)
{
lean_dec(v___x_3634_);
v_a_3621_ = v_b_3616_;
goto v___jp_3620_;
}
else
{
uint8_t v___x_3636_; 
lean_inc(v_a_3615_);
v___x_3636_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isFirstOcc(v_args_3613_, v_a_3615_);
if (v___x_3636_ == 0)
{
lean_dec(v___x_3634_);
v_a_3621_ = v_b_3616_;
goto v___jp_3620_;
}
else
{
uint8_t v___x_3637_; 
lean_inc_ref(v_ps_3614_);
v___x_3637_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_isBorrowParam(v_fvarId_3628_, v_args_3613_, v_ps_3614_);
if (v___x_3637_ == 0)
{
lean_dec(v___x_3634_);
v_a_3621_ = v_b_3616_;
goto v___jp_3620_;
}
else
{
if (v___x_3633_ == 0)
{
lean_object* v_borrows_3638_; uint8_t v___x_3639_; 
v_borrows_3638_ = lean_ctor_get(v___x_3634_, 1);
lean_inc_ref(v_borrows_3638_);
lean_dec(v___x_3634_);
v___x_3639_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_borrows_3638_, v_fvarId_3628_);
lean_dec_ref(v_borrows_3638_);
if (v___x_3639_ == 0)
{
lean_object* v___x_3640_; 
lean_inc(v_fvarId_3628_);
v___x_3640_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec___redArg(v_fvarId_3628_, v_b_3616_, v___y_3617_);
if (lean_obj_tag(v___x_3640_) == 0)
{
lean_object* v_a_3641_; 
v_a_3641_ = lean_ctor_get(v___x_3640_, 0);
lean_inc(v_a_3641_);
lean_dec_ref_known(v___x_3640_, 1);
v_a_3621_ = v_a_3641_;
goto v___jp_3620_;
}
else
{
lean_dec(v_a_3615_);
lean_dec_ref(v_ps_3614_);
return v___x_3640_;
}
}
else
{
v_a_3621_ = v_b_3616_;
goto v___jp_3620_;
}
}
else
{
lean_dec(v___x_3634_);
v_a_3621_ = v_b_3616_;
goto v___jp_3620_;
}
}
}
}
}
}
v___jp_3620_:
{
lean_object* v___x_3622_; lean_object* v___x_3623_; 
v___x_3622_ = lean_unsigned_to_nat(1u);
v___x_3623_ = lean_nat_add(v_a_3615_, v___x_3622_);
lean_dec(v_a_3615_);
v_a_3615_ = v___x_3623_;
v_b_3616_ = v_a_3621_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp_spec__0___redArg___boxed(lean_object* v_upperBound_3642_, lean_object* v_args_3643_, lean_object* v_ps_3644_, lean_object* v_a_3645_, lean_object* v_b_3646_, lean_object* v___y_3647_, lean_object* v___y_3648_, lean_object* v___y_3649_){
_start:
{
lean_object* v_res_3650_; 
v_res_3650_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp_spec__0___redArg(v_upperBound_3642_, v_args_3643_, v_ps_3644_, v_a_3645_, v_b_3646_, v___y_3647_, v___y_3648_);
lean_dec(v___y_3648_);
lean_dec_ref(v___y_3647_);
lean_dec_ref(v_args_3643_);
lean_dec(v_upperBound_3642_);
return v_res_3650_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp(lean_object* v_args_3651_, lean_object* v_ps_3652_, lean_object* v_k_3653_, lean_object* v_a_3654_, lean_object* v_a_3655_, lean_object* v_a_3656_, lean_object* v_a_3657_, lean_object* v_a_3658_, lean_object* v_a_3659_){
_start:
{
lean_object* v___x_3661_; lean_object* v___x_3662_; lean_object* v___x_3663_; 
v___x_3661_ = lean_unsigned_to_nat(0u);
v___x_3662_ = lean_array_get_size(v_args_3651_);
v___x_3663_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp_spec__0___redArg(v___x_3662_, v_args_3651_, v_ps_3652_, v___x_3661_, v_k_3653_, v_a_3654_, v_a_3655_);
return v___x_3663_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp___boxed(lean_object* v_args_3664_, lean_object* v_ps_3665_, lean_object* v_k_3666_, lean_object* v_a_3667_, lean_object* v_a_3668_, lean_object* v_a_3669_, lean_object* v_a_3670_, lean_object* v_a_3671_, lean_object* v_a_3672_, lean_object* v_a_3673_){
_start:
{
lean_object* v_res_3674_; 
v_res_3674_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp(v_args_3664_, v_ps_3665_, v_k_3666_, v_a_3667_, v_a_3668_, v_a_3669_, v_a_3670_, v_a_3671_, v_a_3672_);
lean_dec(v_a_3672_);
lean_dec_ref(v_a_3671_);
lean_dec(v_a_3670_);
lean_dec_ref(v_a_3669_);
lean_dec(v_a_3668_);
lean_dec_ref(v_a_3667_);
lean_dec_ref(v_args_3664_);
return v_res_3674_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp_spec__0(lean_object* v_upperBound_3675_, lean_object* v_args_3676_, lean_object* v_ps_3677_, lean_object* v_inst_3678_, lean_object* v_R_3679_, lean_object* v_a_3680_, lean_object* v_b_3681_, lean_object* v_c_3682_, lean_object* v___y_3683_, lean_object* v___y_3684_, lean_object* v___y_3685_, lean_object* v___y_3686_, lean_object* v___y_3687_, lean_object* v___y_3688_){
_start:
{
lean_object* v___x_3690_; 
v___x_3690_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp_spec__0___redArg(v_upperBound_3675_, v_args_3676_, v_ps_3677_, v_a_3680_, v_b_3681_, v___y_3683_, v___y_3684_);
return v___x_3690_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp_spec__0___boxed(lean_object* v_upperBound_3691_, lean_object* v_args_3692_, lean_object* v_ps_3693_, lean_object* v_inst_3694_, lean_object* v_R_3695_, lean_object* v_a_3696_, lean_object* v_b_3697_, lean_object* v_c_3698_, lean_object* v___y_3699_, lean_object* v___y_3700_, lean_object* v___y_3701_, lean_object* v___y_3702_, lean_object* v___y_3703_, lean_object* v___y_3704_, lean_object* v___y_3705_){
_start:
{
lean_object* v_res_3706_; 
v_res_3706_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp_spec__0(v_upperBound_3691_, v_args_3692_, v_ps_3693_, v_inst_3694_, v_R_3695_, v_a_3696_, v_b_3697_, v_c_3698_, v___y_3699_, v___y_3700_, v___y_3701_, v___y_3702_, v___y_3703_, v___y_3704_);
lean_dec(v___y_3704_);
lean_dec_ref(v___y_3703_);
lean_dec(v___y_3702_);
lean_dec_ref(v___y_3701_);
lean_dec(v___y_3700_);
lean_dec_ref(v___y_3699_);
lean_dec_ref(v_args_3692_);
lean_dec(v_upperBound_3691_);
return v_res_3706_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded___redArg(lean_object* v_fvarId_3707_, lean_object* v_k_3708_, lean_object* v_a_3709_, lean_object* v_a_3710_){
_start:
{
lean_object* v_varMap_3712_; lean_object* v___x_3713_; lean_object* v___x_3714_; lean_object* v_borrows_3715_; uint8_t v___x_3716_; lean_object* v___x_3717_; uint8_t v_isPossibleRef_3718_; 
v_varMap_3712_ = lean_ctor_get(v_a_3709_, 3);
v___x_3713_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0(v_varMap_3712_, v_fvarId_3707_);
v___x_3714_ = lean_st_ref_get(v_a_3710_);
v_borrows_3715_ = lean_ctor_get(v___x_3714_, 1);
lean_inc_ref(v_borrows_3715_);
lean_dec(v___x_3714_);
v___x_3716_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_borrows_3715_, v_fvarId_3707_);
lean_dec_ref(v_borrows_3715_);
v___x_3717_ = lean_st_ref_get(v_a_3710_);
v_isPossibleRef_3718_ = lean_ctor_get_uint8(v___x_3713_, sizeof(void*)*2);
lean_dec_ref(v___x_3713_);
if (v_isPossibleRef_3718_ == 0)
{
lean_object* v___x_3719_; 
lean_dec(v___x_3717_);
lean_dec(v_fvarId_3707_);
v___x_3719_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3719_, 0, v_k_3708_);
return v___x_3719_;
}
else
{
if (v___x_3716_ == 0)
{
lean_object* v_vars_3720_; uint8_t v___x_3721_; 
v_vars_3720_ = lean_ctor_get(v___x_3717_, 0);
lean_inc_ref(v_vars_3720_);
lean_dec(v___x_3717_);
v___x_3721_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_vars_3720_, v_fvarId_3707_);
lean_dec_ref(v_vars_3720_);
if (v___x_3721_ == 0)
{
lean_object* v___x_3722_; 
v___x_3722_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec___redArg(v_fvarId_3707_, v_k_3708_, v_a_3709_);
return v___x_3722_;
}
else
{
lean_object* v___x_3723_; 
lean_dec(v_fvarId_3707_);
v___x_3723_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3723_, 0, v_k_3708_);
return v___x_3723_;
}
}
else
{
lean_object* v___x_3724_; 
lean_dec(v___x_3717_);
lean_dec(v_fvarId_3707_);
v___x_3724_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3724_, 0, v_k_3708_);
return v___x_3724_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded___redArg___boxed(lean_object* v_fvarId_3725_, lean_object* v_k_3726_, lean_object* v_a_3727_, lean_object* v_a_3728_, lean_object* v_a_3729_){
_start:
{
lean_object* v_res_3730_; 
v_res_3730_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded___redArg(v_fvarId_3725_, v_k_3726_, v_a_3727_, v_a_3728_);
lean_dec(v_a_3728_);
lean_dec_ref(v_a_3727_);
return v_res_3730_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded(lean_object* v_fvarId_3731_, lean_object* v_k_3732_, lean_object* v_a_3733_, lean_object* v_a_3734_, lean_object* v_a_3735_, lean_object* v_a_3736_, lean_object* v_a_3737_, lean_object* v_a_3738_){
_start:
{
lean_object* v___x_3740_; 
v___x_3740_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded___redArg(v_fvarId_3731_, v_k_3732_, v_a_3733_, v_a_3734_);
return v___x_3740_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded___boxed(lean_object* v_fvarId_3741_, lean_object* v_k_3742_, lean_object* v_a_3743_, lean_object* v_a_3744_, lean_object* v_a_3745_, lean_object* v_a_3746_, lean_object* v_a_3747_, lean_object* v_a_3748_, lean_object* v_a_3749_){
_start:
{
lean_object* v_res_3750_; 
v_res_3750_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded(v_fvarId_3741_, v_k_3742_, v_a_3743_, v_a_3744_, v_a_3745_, v_a_3746_, v_a_3747_, v_a_3748_);
lean_dec(v_a_3748_);
lean_dec_ref(v_a_3747_);
lean_dec(v_a_3746_);
lean_dec_ref(v_a_3745_);
lean_dec(v_a_3744_);
lean_dec_ref(v_a_3743_);
return v_res_3750_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0_spec__0___redArg(lean_object* v_a_3751_, lean_object* v_x_3752_){
_start:
{
if (lean_obj_tag(v_x_3752_) == 0)
{
return v_x_3752_;
}
else
{
lean_object* v_key_3753_; lean_object* v_value_3754_; lean_object* v_tail_3755_; lean_object* v___x_3757_; uint8_t v_isShared_3758_; uint8_t v_isSharedCheck_3764_; 
v_key_3753_ = lean_ctor_get(v_x_3752_, 0);
v_value_3754_ = lean_ctor_get(v_x_3752_, 1);
v_tail_3755_ = lean_ctor_get(v_x_3752_, 2);
v_isSharedCheck_3764_ = !lean_is_exclusive(v_x_3752_);
if (v_isSharedCheck_3764_ == 0)
{
v___x_3757_ = v_x_3752_;
v_isShared_3758_ = v_isSharedCheck_3764_;
goto v_resetjp_3756_;
}
else
{
lean_inc(v_tail_3755_);
lean_inc(v_value_3754_);
lean_inc(v_key_3753_);
lean_dec(v_x_3752_);
v___x_3757_ = lean_box(0);
v_isShared_3758_ = v_isSharedCheck_3764_;
goto v_resetjp_3756_;
}
v_resetjp_3756_:
{
uint8_t v___x_3759_; 
v___x_3759_ = l_Lean_instBEqFVarId_beq(v_key_3753_, v_a_3751_);
if (v___x_3759_ == 0)
{
lean_object* v___x_3760_; lean_object* v___x_3762_; 
v___x_3760_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0_spec__0___redArg(v_a_3751_, v_tail_3755_);
if (v_isShared_3758_ == 0)
{
lean_ctor_set(v___x_3757_, 2, v___x_3760_);
v___x_3762_ = v___x_3757_;
goto v_reusejp_3761_;
}
else
{
lean_object* v_reuseFailAlloc_3763_; 
v_reuseFailAlloc_3763_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3763_, 0, v_key_3753_);
lean_ctor_set(v_reuseFailAlloc_3763_, 1, v_value_3754_);
lean_ctor_set(v_reuseFailAlloc_3763_, 2, v___x_3760_);
v___x_3762_ = v_reuseFailAlloc_3763_;
goto v_reusejp_3761_;
}
v_reusejp_3761_:
{
return v___x_3762_;
}
}
else
{
lean_del_object(v___x_3757_);
lean_dec(v_value_3754_);
lean_dec(v_key_3753_);
return v_tail_3755_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0_spec__0___redArg___boxed(lean_object* v_a_3765_, lean_object* v_x_3766_){
_start:
{
lean_object* v_res_3767_; 
v_res_3767_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0_spec__0___redArg(v_a_3765_, v_x_3766_);
lean_dec(v_a_3765_);
return v_res_3767_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0___redArg(lean_object* v_m_3768_, lean_object* v_a_3769_){
_start:
{
lean_object* v_size_3770_; lean_object* v_buckets_3771_; lean_object* v___x_3772_; uint64_t v___x_3773_; uint64_t v___x_3774_; uint64_t v___x_3775_; uint64_t v_fold_3776_; uint64_t v___x_3777_; uint64_t v___x_3778_; uint64_t v___x_3779_; size_t v___x_3780_; size_t v___x_3781_; size_t v___x_3782_; size_t v___x_3783_; size_t v___x_3784_; lean_object* v_bkt_3785_; uint8_t v___x_3786_; 
v_size_3770_ = lean_ctor_get(v_m_3768_, 0);
v_buckets_3771_ = lean_ctor_get(v_m_3768_, 1);
v___x_3772_ = lean_array_get_size(v_buckets_3771_);
v___x_3773_ = l_Lean_instHashableFVarId_hash(v_a_3769_);
v___x_3774_ = 32ULL;
v___x_3775_ = lean_uint64_shift_right(v___x_3773_, v___x_3774_);
v_fold_3776_ = lean_uint64_xor(v___x_3773_, v___x_3775_);
v___x_3777_ = 16ULL;
v___x_3778_ = lean_uint64_shift_right(v_fold_3776_, v___x_3777_);
v___x_3779_ = lean_uint64_xor(v_fold_3776_, v___x_3778_);
v___x_3780_ = lean_uint64_to_usize(v___x_3779_);
v___x_3781_ = lean_usize_of_nat(v___x_3772_);
v___x_3782_ = ((size_t)1ULL);
v___x_3783_ = lean_usize_sub(v___x_3781_, v___x_3782_);
v___x_3784_ = lean_usize_land(v___x_3780_, v___x_3783_);
v_bkt_3785_ = lean_array_uget_borrowed(v_buckets_3771_, v___x_3784_);
v___x_3786_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__0___redArg(v_a_3769_, v_bkt_3785_);
if (v___x_3786_ == 0)
{
return v_m_3768_;
}
else
{
lean_object* v___x_3788_; uint8_t v_isShared_3789_; uint8_t v_isSharedCheck_3799_; 
lean_inc(v_bkt_3785_);
lean_inc_ref(v_buckets_3771_);
lean_inc(v_size_3770_);
v_isSharedCheck_3799_ = !lean_is_exclusive(v_m_3768_);
if (v_isSharedCheck_3799_ == 0)
{
lean_object* v_unused_3800_; lean_object* v_unused_3801_; 
v_unused_3800_ = lean_ctor_get(v_m_3768_, 1);
lean_dec(v_unused_3800_);
v_unused_3801_ = lean_ctor_get(v_m_3768_, 0);
lean_dec(v_unused_3801_);
v___x_3788_ = v_m_3768_;
v_isShared_3789_ = v_isSharedCheck_3799_;
goto v_resetjp_3787_;
}
else
{
lean_dec(v_m_3768_);
v___x_3788_ = lean_box(0);
v_isShared_3789_ = v_isSharedCheck_3799_;
goto v_resetjp_3787_;
}
v_resetjp_3787_:
{
lean_object* v___x_3790_; lean_object* v_buckets_x27_3791_; lean_object* v___x_3792_; lean_object* v___x_3793_; lean_object* v___x_3794_; lean_object* v___x_3795_; lean_object* v___x_3797_; 
v___x_3790_ = lean_box(0);
v_buckets_x27_3791_ = lean_array_uset(v_buckets_3771_, v___x_3784_, v___x_3790_);
v___x_3792_ = lean_unsigned_to_nat(1u);
v___x_3793_ = lean_nat_sub(v_size_3770_, v___x_3792_);
lean_dec(v_size_3770_);
v___x_3794_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0_spec__0___redArg(v_a_3769_, v_bkt_3785_);
v___x_3795_ = lean_array_uset(v_buckets_x27_3791_, v___x_3784_, v___x_3794_);
if (v_isShared_3789_ == 0)
{
lean_ctor_set(v___x_3788_, 1, v___x_3795_);
lean_ctor_set(v___x_3788_, 0, v___x_3793_);
v___x_3797_ = v___x_3788_;
goto v_reusejp_3796_;
}
else
{
lean_object* v_reuseFailAlloc_3798_; 
v_reuseFailAlloc_3798_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3798_, 0, v___x_3793_);
lean_ctor_set(v_reuseFailAlloc_3798_, 1, v___x_3795_);
v___x_3797_ = v_reuseFailAlloc_3798_;
goto v_reusejp_3796_;
}
v_reusejp_3796_:
{
return v___x_3797_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0___redArg___boxed(lean_object* v_m_3802_, lean_object* v_a_3803_){
_start:
{
lean_object* v_res_3804_; 
v_res_3804_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0___redArg(v_m_3802_, v_a_3803_);
lean_dec(v_a_3803_);
return v_res_3804_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__1___redArg(lean_object* v_as_3805_, size_t v_i_3806_, size_t v_stop_3807_, lean_object* v_b_3808_, lean_object* v___y_3809_, lean_object* v___y_3810_){
_start:
{
uint8_t v___x_3812_; 
v___x_3812_ = lean_usize_dec_eq(v_i_3806_, v_stop_3807_);
if (v___x_3812_ == 0)
{
lean_object* v___x_3813_; lean_object* v_fvarId_3814_; lean_object* v___x_3815_; 
v___x_3813_ = lean_array_uget_borrowed(v_as_3805_, v_i_3806_);
v_fvarId_3814_ = lean_ctor_get(v___x_3813_, 0);
lean_inc(v_fvarId_3814_);
v___x_3815_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded___redArg(v_fvarId_3814_, v_b_3808_, v___y_3809_, v___y_3810_);
if (lean_obj_tag(v___x_3815_) == 0)
{
lean_object* v_a_3816_; lean_object* v___x_3817_; lean_object* v_vars_3818_; lean_object* v_borrows_3819_; lean_object* v___x_3821_; uint8_t v_isShared_3822_; uint8_t v_isSharedCheck_3832_; 
v_a_3816_ = lean_ctor_get(v___x_3815_, 0);
lean_inc(v_a_3816_);
lean_dec_ref_known(v___x_3815_, 1);
v___x_3817_ = lean_st_ref_take(v___y_3810_);
v_vars_3818_ = lean_ctor_get(v___x_3817_, 0);
v_borrows_3819_ = lean_ctor_get(v___x_3817_, 1);
v_isSharedCheck_3832_ = !lean_is_exclusive(v___x_3817_);
if (v_isSharedCheck_3832_ == 0)
{
v___x_3821_ = v___x_3817_;
v_isShared_3822_ = v_isSharedCheck_3832_;
goto v_resetjp_3820_;
}
else
{
lean_inc(v_borrows_3819_);
lean_inc(v_vars_3818_);
lean_dec(v___x_3817_);
v___x_3821_ = lean_box(0);
v_isShared_3822_ = v_isSharedCheck_3832_;
goto v_resetjp_3820_;
}
v_resetjp_3820_:
{
lean_object* v_vars_3823_; lean_object* v_borrows_3824_; lean_object* v___x_3826_; 
v_vars_3823_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0___redArg(v_vars_3818_, v_fvarId_3814_);
v_borrows_3824_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0___redArg(v_borrows_3819_, v_fvarId_3814_);
if (v_isShared_3822_ == 0)
{
lean_ctor_set(v___x_3821_, 1, v_borrows_3824_);
lean_ctor_set(v___x_3821_, 0, v_vars_3823_);
v___x_3826_ = v___x_3821_;
goto v_reusejp_3825_;
}
else
{
lean_object* v_reuseFailAlloc_3831_; 
v_reuseFailAlloc_3831_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3831_, 0, v_vars_3823_);
lean_ctor_set(v_reuseFailAlloc_3831_, 1, v_borrows_3824_);
v___x_3826_ = v_reuseFailAlloc_3831_;
goto v_reusejp_3825_;
}
v_reusejp_3825_:
{
lean_object* v___x_3827_; size_t v___x_3828_; size_t v___x_3829_; 
v___x_3827_ = lean_st_ref_put(v___y_3810_, v___x_3826_);
v___x_3828_ = ((size_t)1ULL);
v___x_3829_ = lean_usize_add(v_i_3806_, v___x_3828_);
v_i_3806_ = v___x_3829_;
v_b_3808_ = v_a_3816_;
goto _start;
}
}
}
else
{
return v___x_3815_;
}
}
else
{
lean_object* v___x_3833_; 
v___x_3833_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3833_, 0, v_b_3808_);
return v___x_3833_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__1___redArg___boxed(lean_object* v_as_3834_, lean_object* v_i_3835_, lean_object* v_stop_3836_, lean_object* v_b_3837_, lean_object* v___y_3838_, lean_object* v___y_3839_, lean_object* v___y_3840_){
_start:
{
size_t v_i_boxed_3841_; size_t v_stop_boxed_3842_; lean_object* v_res_3843_; 
v_i_boxed_3841_ = lean_unbox_usize(v_i_3835_);
lean_dec(v_i_3835_);
v_stop_boxed_3842_ = lean_unbox_usize(v_stop_3836_);
lean_dec(v_stop_3836_);
v_res_3843_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__1___redArg(v_as_3834_, v_i_boxed_3841_, v_stop_boxed_3842_, v_b_3837_, v___y_3838_, v___y_3839_);
lean_dec(v___y_3839_);
lean_dec_ref(v___y_3838_);
lean_dec_ref(v_as_3834_);
return v_res_3843_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams(lean_object* v_ps_3844_, lean_object* v_k_3845_, lean_object* v_a_3846_, lean_object* v_a_3847_, lean_object* v_a_3848_, lean_object* v_a_3849_, lean_object* v_a_3850_, lean_object* v_a_3851_){
_start:
{
lean_object* v___x_3853_; lean_object* v___x_3854_; uint8_t v___x_3855_; 
v___x_3853_ = lean_unsigned_to_nat(0u);
v___x_3854_ = lean_array_get_size(v_ps_3844_);
v___x_3855_ = lean_nat_dec_lt(v___x_3853_, v___x_3854_);
if (v___x_3855_ == 0)
{
lean_object* v___x_3856_; 
v___x_3856_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3856_, 0, v_k_3845_);
return v___x_3856_;
}
else
{
size_t v___x_3857_; size_t v___x_3858_; lean_object* v___x_3859_; 
v___x_3857_ = ((size_t)0ULL);
v___x_3858_ = lean_usize_of_nat(v___x_3854_);
v___x_3859_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__1___redArg(v_ps_3844_, v___x_3857_, v___x_3858_, v_k_3845_, v_a_3846_, v_a_3847_);
return v___x_3859_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams___boxed(lean_object* v_ps_3860_, lean_object* v_k_3861_, lean_object* v_a_3862_, lean_object* v_a_3863_, lean_object* v_a_3864_, lean_object* v_a_3865_, lean_object* v_a_3866_, lean_object* v_a_3867_, lean_object* v_a_3868_){
_start:
{
lean_object* v_res_3869_; 
v_res_3869_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams(v_ps_3860_, v_k_3861_, v_a_3862_, v_a_3863_, v_a_3864_, v_a_3865_, v_a_3866_, v_a_3867_);
lean_dec(v_a_3867_);
lean_dec_ref(v_a_3866_);
lean_dec(v_a_3865_);
lean_dec_ref(v_a_3864_);
lean_dec(v_a_3863_);
lean_dec_ref(v_a_3862_);
lean_dec_ref(v_ps_3860_);
return v_res_3869_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0(lean_object* v_00_u03b2_3870_, lean_object* v_m_3871_, lean_object* v_a_3872_){
_start:
{
lean_object* v___x_3873_; 
v___x_3873_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0___redArg(v_m_3871_, v_a_3872_);
return v___x_3873_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0___boxed(lean_object* v_00_u03b2_3874_, lean_object* v_m_3875_, lean_object* v_a_3876_){
_start:
{
lean_object* v_res_3877_; 
v_res_3877_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0(v_00_u03b2_3874_, v_m_3875_, v_a_3876_);
lean_dec(v_a_3876_);
return v_res_3877_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__1(lean_object* v_as_3878_, size_t v_i_3879_, size_t v_stop_3880_, lean_object* v_b_3881_, lean_object* v___y_3882_, lean_object* v___y_3883_, lean_object* v___y_3884_, lean_object* v___y_3885_, lean_object* v___y_3886_, lean_object* v___y_3887_){
_start:
{
lean_object* v___x_3889_; 
v___x_3889_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__1___redArg(v_as_3878_, v_i_3879_, v_stop_3880_, v_b_3881_, v___y_3882_, v___y_3883_);
return v___x_3889_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__1___boxed(lean_object* v_as_3890_, lean_object* v_i_3891_, lean_object* v_stop_3892_, lean_object* v_b_3893_, lean_object* v___y_3894_, lean_object* v___y_3895_, lean_object* v___y_3896_, lean_object* v___y_3897_, lean_object* v___y_3898_, lean_object* v___y_3899_, lean_object* v___y_3900_){
_start:
{
size_t v_i_boxed_3901_; size_t v_stop_boxed_3902_; lean_object* v_res_3903_; 
v_i_boxed_3901_ = lean_unbox_usize(v_i_3891_);
lean_dec(v_i_3891_);
v_stop_boxed_3902_ = lean_unbox_usize(v_stop_3892_);
lean_dec(v_stop_3892_);
v_res_3903_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__1(v_as_3890_, v_i_boxed_3901_, v_stop_boxed_3902_, v_b_3893_, v___y_3894_, v___y_3895_, v___y_3896_, v___y_3897_, v___y_3898_, v___y_3899_);
lean_dec(v___y_3899_);
lean_dec_ref(v___y_3898_);
lean_dec(v___y_3897_);
lean_dec_ref(v___y_3896_);
lean_dec(v___y_3895_);
lean_dec_ref(v___y_3894_);
lean_dec_ref(v_as_3890_);
return v_res_3903_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0_spec__0(lean_object* v_00_u03b2_3904_, lean_object* v_a_3905_, lean_object* v_x_3906_){
_start:
{
lean_object* v___x_3907_; 
v___x_3907_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0_spec__0___redArg(v_a_3905_, v_x_3906_);
return v___x_3907_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0_spec__0___boxed(lean_object* v_00_u03b2_3908_, lean_object* v_a_3909_, lean_object* v_x_3910_){
_start:
{
lean_object* v_res_3911_; 
v_res_3911_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0_spec__0(v_00_u03b2_3908_, v_a_3909_, v_x_3910_);
lean_dec(v_a_3909_);
return v_res_3911_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0___closed__0(void){
_start:
{
lean_object* v___x_3912_; 
v___x_3912_ = l_Lean_Compiler_LCNF_instInhabitedCode_default__1___redArg();
return v___x_3912_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0(lean_object* v_msg_3913_){
_start:
{
lean_object* v___x_3914_; lean_object* v___x_3915_; 
v___x_3914_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0___closed__0);
v___x_3915_ = lean_panic_fn_borrowed(v___x_3914_, v_msg_3913_);
return v___x_3915_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__1___closed__0(void){
_start:
{
lean_object* v___x_3916_; 
v___x_3916_ = l_Lean_Compiler_LCNF_instInhabitedSignature_default___redArg();
return v___x_3916_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__1(lean_object* v_msg_3917_){
_start:
{
lean_object* v___x_3918_; lean_object* v___x_3919_; 
v___x_3918_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__1___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__1___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__1___closed__0);
v___x_3919_ = lean_panic_fn_borrowed(v___x_3918_, v_msg_3917_);
return v___x_3919_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__2(lean_object* v_msg_3920_, lean_object* v___y_3921_, lean_object* v___y_3922_, lean_object* v___y_3923_, lean_object* v___y_3924_, lean_object* v___y_3925_, lean_object* v___y_3926_){
_start:
{
lean_object* v___x_3928_; lean_object* v___x_3929_; lean_object* v_toApplicative_3930_; lean_object* v___x_3932_; uint8_t v_isShared_3933_; uint8_t v_isSharedCheck_3993_; 
v___x_3928_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__0);
v___x_3929_ = l_StateRefT_x27_instMonad___redArg(v___x_3928_);
v_toApplicative_3930_ = lean_ctor_get(v___x_3929_, 0);
v_isSharedCheck_3993_ = !lean_is_exclusive(v___x_3929_);
if (v_isSharedCheck_3993_ == 0)
{
lean_object* v_unused_3994_; 
v_unused_3994_ = lean_ctor_get(v___x_3929_, 1);
lean_dec(v_unused_3994_);
v___x_3932_ = v___x_3929_;
v_isShared_3933_ = v_isSharedCheck_3993_;
goto v_resetjp_3931_;
}
else
{
lean_inc(v_toApplicative_3930_);
lean_dec(v___x_3929_);
v___x_3932_ = lean_box(0);
v_isShared_3933_ = v_isSharedCheck_3993_;
goto v_resetjp_3931_;
}
v_resetjp_3931_:
{
lean_object* v_toFunctor_3934_; lean_object* v_toSeq_3935_; lean_object* v_toSeqLeft_3936_; lean_object* v_toSeqRight_3937_; lean_object* v___x_3939_; uint8_t v_isShared_3940_; uint8_t v_isSharedCheck_3991_; 
v_toFunctor_3934_ = lean_ctor_get(v_toApplicative_3930_, 0);
v_toSeq_3935_ = lean_ctor_get(v_toApplicative_3930_, 2);
v_toSeqLeft_3936_ = lean_ctor_get(v_toApplicative_3930_, 3);
v_toSeqRight_3937_ = lean_ctor_get(v_toApplicative_3930_, 4);
v_isSharedCheck_3991_ = !lean_is_exclusive(v_toApplicative_3930_);
if (v_isSharedCheck_3991_ == 0)
{
lean_object* v_unused_3992_; 
v_unused_3992_ = lean_ctor_get(v_toApplicative_3930_, 1);
lean_dec(v_unused_3992_);
v___x_3939_ = v_toApplicative_3930_;
v_isShared_3940_ = v_isSharedCheck_3991_;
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
v_isShared_3940_ = v_isSharedCheck_3991_;
goto v_resetjp_3938_;
}
v_resetjp_3938_:
{
lean_object* v___f_3941_; lean_object* v___f_3942_; lean_object* v___f_3943_; lean_object* v___f_3944_; lean_object* v___x_3945_; lean_object* v___f_3946_; lean_object* v___f_3947_; lean_object* v___f_3948_; lean_object* v___x_3950_; 
v___f_3941_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__1));
v___f_3942_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__2));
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
lean_object* v_reuseFailAlloc_3990_; 
v_reuseFailAlloc_3990_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3990_, 0, v___x_3945_);
lean_ctor_set(v_reuseFailAlloc_3990_, 1, v___f_3941_);
lean_ctor_set(v_reuseFailAlloc_3990_, 2, v___f_3948_);
lean_ctor_set(v_reuseFailAlloc_3990_, 3, v___f_3947_);
lean_ctor_set(v_reuseFailAlloc_3990_, 4, v___f_3946_);
v___x_3950_ = v_reuseFailAlloc_3990_;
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
lean_object* v_reuseFailAlloc_3989_; 
v_reuseFailAlloc_3989_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3989_, 0, v___x_3950_);
lean_ctor_set(v_reuseFailAlloc_3989_, 1, v___f_3942_);
v___x_3952_ = v_reuseFailAlloc_3989_;
goto v_reusejp_3951_;
}
v_reusejp_3951_:
{
lean_object* v___x_3953_; lean_object* v_toApplicative_3954_; lean_object* v___x_3956_; uint8_t v_isShared_3957_; uint8_t v_isSharedCheck_3987_; 
v___x_3953_ = l_StateRefT_x27_instMonad___redArg(v___x_3952_);
v_toApplicative_3954_ = lean_ctor_get(v___x_3953_, 0);
v_isSharedCheck_3987_ = !lean_is_exclusive(v___x_3953_);
if (v_isSharedCheck_3987_ == 0)
{
lean_object* v_unused_3988_; 
v_unused_3988_ = lean_ctor_get(v___x_3953_, 1);
lean_dec(v_unused_3988_);
v___x_3956_ = v___x_3953_;
v_isShared_3957_ = v_isSharedCheck_3987_;
goto v_resetjp_3955_;
}
else
{
lean_inc(v_toApplicative_3954_);
lean_dec(v___x_3953_);
v___x_3956_ = lean_box(0);
v_isShared_3957_ = v_isSharedCheck_3987_;
goto v_resetjp_3955_;
}
v_resetjp_3955_:
{
lean_object* v_toFunctor_3958_; lean_object* v_toSeq_3959_; lean_object* v_toSeqLeft_3960_; lean_object* v_toSeqRight_3961_; lean_object* v___x_3963_; uint8_t v_isShared_3964_; uint8_t v_isSharedCheck_3985_; 
v_toFunctor_3958_ = lean_ctor_get(v_toApplicative_3954_, 0);
v_toSeq_3959_ = lean_ctor_get(v_toApplicative_3954_, 2);
v_toSeqLeft_3960_ = lean_ctor_get(v_toApplicative_3954_, 3);
v_toSeqRight_3961_ = lean_ctor_get(v_toApplicative_3954_, 4);
v_isSharedCheck_3985_ = !lean_is_exclusive(v_toApplicative_3954_);
if (v_isSharedCheck_3985_ == 0)
{
lean_object* v_unused_3986_; 
v_unused_3986_ = lean_ctor_get(v_toApplicative_3954_, 1);
lean_dec(v_unused_3986_);
v___x_3963_ = v_toApplicative_3954_;
v_isShared_3964_ = v_isSharedCheck_3985_;
goto v_resetjp_3962_;
}
else
{
lean_inc(v_toSeqRight_3961_);
lean_inc(v_toSeqLeft_3960_);
lean_inc(v_toSeq_3959_);
lean_inc(v_toFunctor_3958_);
lean_dec(v_toApplicative_3954_);
v___x_3963_ = lean_box(0);
v_isShared_3964_ = v_isSharedCheck_3985_;
goto v_resetjp_3962_;
}
v_resetjp_3962_:
{
lean_object* v___f_3965_; lean_object* v___f_3966_; lean_object* v___f_3967_; lean_object* v___f_3968_; lean_object* v___x_3969_; lean_object* v___f_3970_; lean_object* v___f_3971_; lean_object* v___f_3972_; lean_object* v___x_3974_; 
v___f_3965_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__3));
v___f_3966_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__1___closed__4));
lean_inc_ref(v_toFunctor_3958_);
v___f_3967_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_3967_, 0, v_toFunctor_3958_);
v___f_3968_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3968_, 0, v_toFunctor_3958_);
v___x_3969_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3969_, 0, v___f_3967_);
lean_ctor_set(v___x_3969_, 1, v___f_3968_);
v___f_3970_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3970_, 0, v_toSeqRight_3961_);
v___f_3971_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_3971_, 0, v_toSeqLeft_3960_);
v___f_3972_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3972_, 0, v_toSeq_3959_);
if (v_isShared_3964_ == 0)
{
lean_ctor_set(v___x_3963_, 4, v___f_3970_);
lean_ctor_set(v___x_3963_, 3, v___f_3971_);
lean_ctor_set(v___x_3963_, 2, v___f_3972_);
lean_ctor_set(v___x_3963_, 1, v___f_3965_);
lean_ctor_set(v___x_3963_, 0, v___x_3969_);
v___x_3974_ = v___x_3963_;
goto v_reusejp_3973_;
}
else
{
lean_object* v_reuseFailAlloc_3984_; 
v_reuseFailAlloc_3984_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3984_, 0, v___x_3969_);
lean_ctor_set(v_reuseFailAlloc_3984_, 1, v___f_3965_);
lean_ctor_set(v_reuseFailAlloc_3984_, 2, v___f_3972_);
lean_ctor_set(v_reuseFailAlloc_3984_, 3, v___f_3971_);
lean_ctor_set(v_reuseFailAlloc_3984_, 4, v___f_3970_);
v___x_3974_ = v_reuseFailAlloc_3984_;
goto v_reusejp_3973_;
}
v_reusejp_3973_:
{
lean_object* v___x_3976_; 
if (v_isShared_3957_ == 0)
{
lean_ctor_set(v___x_3956_, 1, v___f_3966_);
lean_ctor_set(v___x_3956_, 0, v___x_3974_);
v___x_3976_ = v___x_3956_;
goto v_reusejp_3975_;
}
else
{
lean_object* v_reuseFailAlloc_3983_; 
v_reuseFailAlloc_3983_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3983_, 0, v___x_3974_);
lean_ctor_set(v_reuseFailAlloc_3983_, 1, v___f_3966_);
v___x_3976_ = v_reuseFailAlloc_3983_;
goto v_reusejp_3975_;
}
v_reusejp_3975_:
{
lean_object* v___x_3977_; lean_object* v___x_3978_; lean_object* v___x_3979_; lean_object* v___f_3980_; lean_object* v___x_15568__overap_3981_; lean_object* v___x_3982_; 
v___x_3977_ = l_StateRefT_x27_instMonad___redArg(v___x_3976_);
v___x_3978_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0___closed__0);
v___x_3979_ = l_instInhabitedOfMonad___redArg(v___x_3977_, v___x_3978_);
v___f_3980_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3980_, 0, v___x_3979_);
v___x_15568__overap_3981_ = lean_panic_fn_borrowed(v___f_3980_, v_msg_3920_);
lean_dec_ref(v___f_3980_);
lean_inc(v___y_3926_);
lean_inc_ref(v___y_3925_);
lean_inc(v___y_3924_);
lean_inc_ref(v___y_3923_);
lean_inc(v___y_3922_);
lean_inc_ref(v___y_3921_);
v___x_3982_ = lean_apply_7(v___x_15568__overap_3981_, v___y_3921_, v___y_3922_, v___y_3923_, v___y_3924_, v___y_3925_, v___y_3926_, lean_box(0));
return v___x_3982_;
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
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__2___boxed(lean_object* v_msg_3995_, lean_object* v___y_3996_, lean_object* v___y_3997_, lean_object* v___y_3998_, lean_object* v___y_3999_, lean_object* v___y_4000_, lean_object* v___y_4001_, lean_object* v___y_4002_){
_start:
{
lean_object* v_res_4003_; 
v_res_4003_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__2(v_msg_3995_, v___y_3996_, v___y_3997_, v___y_3998_, v___y_3999_, v___y_4000_, v___y_4001_);
lean_dec(v___y_4001_);
lean_dec_ref(v___y_4000_);
lean_dec(v___y_3999_);
lean_dec_ref(v___y_3998_);
lean_dec(v___y_3997_);
lean_dec_ref(v___y_3996_);
return v_res_4003_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2(void){
_start:
{
lean_object* v___x_4006_; lean_object* v___x_4007_; lean_object* v___x_4008_; lean_object* v___x_4009_; lean_object* v___x_4010_; lean_object* v___x_4011_; 
v___x_4006_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go___closed__2));
v___x_4007_ = lean_unsigned_to_nat(9u);
v___x_4008_ = lean_unsigned_to_nat(635u);
v___x_4009_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__1));
v___x_4010_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__0));
v___x_4011_ = l_mkPanicMessageWithDecl(v___x_4010_, v___x_4009_, v___x_4008_, v___x_4007_, v___x_4006_);
return v___x_4011_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__11(void){
_start:
{
lean_object* v___x_4024_; lean_object* v___x_4025_; lean_object* v___x_4026_; lean_object* v___x_4027_; lean_object* v___x_4028_; lean_object* v___x_4029_; 
v___x_4024_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__10));
v___x_4025_ = lean_unsigned_to_nat(14u);
v___x_4026_ = lean_unsigned_to_nat(22u);
v___x_4027_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__9));
v___x_4028_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__8));
v___x_4029_ = l_mkPanicMessageWithDecl(v___x_4028_, v___x_4027_, v___x_4026_, v___x_4025_, v___x_4024_);
return v___x_4029_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__13(void){
_start:
{
lean_object* v___x_4031_; lean_object* v___x_4032_; lean_object* v___x_4033_; lean_object* v___x_4034_; lean_object* v___x_4035_; lean_object* v___x_4036_; 
v___x_4031_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go___closed__2));
v___x_4032_ = lean_unsigned_to_nat(22u);
v___x_4033_ = lean_unsigned_to_nat(575u);
v___x_4034_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__12));
v___x_4035_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go___closed__0));
v___x_4036_ = l_mkPanicMessageWithDecl(v___x_4035_, v___x_4034_, v___x_4033_, v___x_4032_, v___x_4031_);
return v___x_4036_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc(lean_object* v_code_4037_, lean_object* v_decl_4038_, lean_object* v_k_4039_, lean_object* v_a_4040_, lean_object* v_a_4041_, lean_object* v_a_4042_, lean_object* v_a_4043_, lean_object* v_a_4044_, lean_object* v_a_4045_){
_start:
{
lean_object* v_fvarId_4047_; lean_object* v_value_4048_; lean_object* v_k_4050_; lean_object* v___y_4051_; lean_object* v___y_4052_; lean_object* v___y_4053_; lean_object* v___y_4054_; lean_object* v___y_4055_; lean_object* v___y_4056_; lean_object* v_k_4088_; lean_object* v___y_4089_; lean_object* v___y_4090_; lean_object* v___y_4091_; lean_object* v___y_4092_; lean_object* v___y_4093_; lean_object* v___y_4094_; lean_object* v___x_4123_; 
v_fvarId_4047_ = lean_ctor_get(v_decl_4038_, 0);
lean_inc_n(v_fvarId_4047_, 2);
v_value_4048_ = lean_ctor_get(v_decl_4038_, 3);
lean_inc(v_value_4048_);
v___x_4123_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded___redArg(v_fvarId_4047_, v_k_4039_, v_a_4040_, v_a_4041_);
switch(lean_obj_tag(v_value_4048_))
{
case 4:
{
lean_object* v_a_4124_; lean_object* v___x_4126_; uint8_t v_isShared_4127_; uint8_t v_isSharedCheck_4166_; 
v_a_4124_ = lean_ctor_get(v___x_4123_, 0);
v_isSharedCheck_4166_ = !lean_is_exclusive(v___x_4123_);
if (v_isSharedCheck_4166_ == 0)
{
v___x_4126_ = v___x_4123_;
v_isShared_4127_ = v_isSharedCheck_4166_;
goto v_resetjp_4125_;
}
else
{
lean_inc(v_a_4124_);
lean_dec(v___x_4123_);
v___x_4126_ = lean_box(0);
v_isShared_4127_ = v_isSharedCheck_4166_;
goto v_resetjp_4125_;
}
v_resetjp_4125_:
{
lean_object* v_fvarId_4128_; lean_object* v_args_4129_; lean_object* v___x_4131_; 
v_fvarId_4128_ = lean_ctor_get(v_value_4048_, 0);
v_args_4129_ = lean_ctor_get(v_value_4048_, 1);
lean_inc(v_fvarId_4128_);
if (v_isShared_4127_ == 0)
{
lean_ctor_set_tag(v___x_4126_, 1);
lean_ctor_set(v___x_4126_, 0, v_fvarId_4128_);
v___x_4131_ = v___x_4126_;
goto v_reusejp_4130_;
}
else
{
lean_object* v_reuseFailAlloc_4165_; 
v_reuseFailAlloc_4165_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4165_, 0, v_fvarId_4128_);
v___x_4131_ = v_reuseFailAlloc_4165_;
goto v_reusejp_4130_;
}
v_reusejp_4130_:
{
lean_object* v___x_4132_; lean_object* v___y_4134_; 
lean_inc_ref(v_args_4129_);
v___x_4132_ = lean_array_push(v_args_4129_, v___x_4131_);
if (lean_obj_tag(v_code_4037_) == 0)
{
lean_object* v_decl_4137_; lean_object* v_k_4138_; size_t v___x_4139_; size_t v___x_4140_; uint8_t v___x_4141_; 
v_decl_4137_ = lean_ctor_get(v_code_4037_, 0);
v_k_4138_ = lean_ctor_get(v_code_4037_, 1);
v___x_4139_ = lean_ptr_addr(v_k_4138_);
v___x_4140_ = lean_ptr_addr(v_a_4124_);
v___x_4141_ = lean_usize_dec_eq(v___x_4139_, v___x_4140_);
if (v___x_4141_ == 0)
{
lean_object* v___x_4143_; uint8_t v_isShared_4144_; uint8_t v_isSharedCheck_4148_; 
v_isSharedCheck_4148_ = !lean_is_exclusive(v_code_4037_);
if (v_isSharedCheck_4148_ == 0)
{
lean_object* v_unused_4149_; lean_object* v_unused_4150_; 
v_unused_4149_ = lean_ctor_get(v_code_4037_, 1);
lean_dec(v_unused_4149_);
v_unused_4150_ = lean_ctor_get(v_code_4037_, 0);
lean_dec(v_unused_4150_);
v___x_4143_ = v_code_4037_;
v_isShared_4144_ = v_isSharedCheck_4148_;
goto v_resetjp_4142_;
}
else
{
lean_dec(v_code_4037_);
v___x_4143_ = lean_box(0);
v_isShared_4144_ = v_isSharedCheck_4148_;
goto v_resetjp_4142_;
}
v_resetjp_4142_:
{
lean_object* v___x_4146_; 
if (v_isShared_4144_ == 0)
{
lean_ctor_set(v___x_4143_, 1, v_a_4124_);
lean_ctor_set(v___x_4143_, 0, v_decl_4038_);
v___x_4146_ = v___x_4143_;
goto v_reusejp_4145_;
}
else
{
lean_object* v_reuseFailAlloc_4147_; 
v_reuseFailAlloc_4147_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4147_, 0, v_decl_4038_);
lean_ctor_set(v_reuseFailAlloc_4147_, 1, v_a_4124_);
v___x_4146_ = v_reuseFailAlloc_4147_;
goto v_reusejp_4145_;
}
v_reusejp_4145_:
{
v___y_4134_ = v___x_4146_;
goto v___jp_4133_;
}
}
}
else
{
size_t v___x_4151_; size_t v___x_4152_; uint8_t v___x_4153_; 
v___x_4151_ = lean_ptr_addr(v_decl_4137_);
v___x_4152_ = lean_ptr_addr(v_decl_4038_);
v___x_4153_ = lean_usize_dec_eq(v___x_4151_, v___x_4152_);
if (v___x_4153_ == 0)
{
lean_object* v___x_4155_; uint8_t v_isShared_4156_; uint8_t v_isSharedCheck_4160_; 
v_isSharedCheck_4160_ = !lean_is_exclusive(v_code_4037_);
if (v_isSharedCheck_4160_ == 0)
{
lean_object* v_unused_4161_; lean_object* v_unused_4162_; 
v_unused_4161_ = lean_ctor_get(v_code_4037_, 1);
lean_dec(v_unused_4161_);
v_unused_4162_ = lean_ctor_get(v_code_4037_, 0);
lean_dec(v_unused_4162_);
v___x_4155_ = v_code_4037_;
v_isShared_4156_ = v_isSharedCheck_4160_;
goto v_resetjp_4154_;
}
else
{
lean_dec(v_code_4037_);
v___x_4155_ = lean_box(0);
v_isShared_4156_ = v_isSharedCheck_4160_;
goto v_resetjp_4154_;
}
v_resetjp_4154_:
{
lean_object* v___x_4158_; 
if (v_isShared_4156_ == 0)
{
lean_ctor_set(v___x_4155_, 1, v_a_4124_);
lean_ctor_set(v___x_4155_, 0, v_decl_4038_);
v___x_4158_ = v___x_4155_;
goto v_reusejp_4157_;
}
else
{
lean_object* v_reuseFailAlloc_4159_; 
v_reuseFailAlloc_4159_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4159_, 0, v_decl_4038_);
lean_ctor_set(v_reuseFailAlloc_4159_, 1, v_a_4124_);
v___x_4158_ = v_reuseFailAlloc_4159_;
goto v_reusejp_4157_;
}
v_reusejp_4157_:
{
v___y_4134_ = v___x_4158_;
goto v___jp_4133_;
}
}
}
else
{
lean_dec(v_a_4124_);
lean_dec_ref(v_decl_4038_);
v___y_4134_ = v_code_4037_;
goto v___jp_4133_;
}
}
}
else
{
lean_object* v___x_4163_; lean_object* v___x_4164_; 
lean_dec(v_a_4124_);
lean_dec_ref(v_decl_4038_);
lean_dec_ref(v_code_4037_);
v___x_4163_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2);
v___x_4164_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0(v___x_4163_);
v___y_4134_ = v___x_4164_;
goto v___jp_4133_;
}
v___jp_4133_:
{
lean_object* v___x_4135_; 
v___x_4135_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll(v___x_4132_, v___y_4134_, v_a_4040_, v_a_4041_, v_a_4042_, v_a_4043_, v_a_4044_, v_a_4045_);
lean_dec_ref(v___x_4132_);
if (lean_obj_tag(v___x_4135_) == 0)
{
lean_object* v_a_4136_; 
v_a_4136_ = lean_ctor_get(v___x_4135_, 0);
lean_inc(v_a_4136_);
lean_dec_ref_known(v___x_4135_, 1);
v_k_4050_ = v_a_4136_;
v___y_4051_ = v_a_4040_;
v___y_4052_ = v_a_4041_;
v___y_4053_ = v_a_4042_;
v___y_4054_ = v_a_4043_;
v___y_4055_ = v_a_4044_;
v___y_4056_ = v_a_4045_;
goto v___jp_4049_;
}
else
{
lean_dec_ref_known(v_value_4048_, 2);
lean_dec(v_fvarId_4047_);
return v___x_4135_;
}
}
}
}
}
case 5:
{
lean_object* v_a_4167_; lean_object* v_args_4168_; lean_object* v___y_4170_; 
v_a_4167_ = lean_ctor_get(v___x_4123_, 0);
lean_inc(v_a_4167_);
lean_dec_ref(v___x_4123_);
v_args_4168_ = lean_ctor_get(v_value_4048_, 1);
if (lean_obj_tag(v_code_4037_) == 0)
{
lean_object* v_decl_4173_; lean_object* v_k_4174_; size_t v___x_4175_; size_t v___x_4176_; uint8_t v___x_4177_; 
v_decl_4173_ = lean_ctor_get(v_code_4037_, 0);
v_k_4174_ = lean_ctor_get(v_code_4037_, 1);
v___x_4175_ = lean_ptr_addr(v_k_4174_);
v___x_4176_ = lean_ptr_addr(v_a_4167_);
v___x_4177_ = lean_usize_dec_eq(v___x_4175_, v___x_4176_);
if (v___x_4177_ == 0)
{
lean_object* v___x_4179_; uint8_t v_isShared_4180_; uint8_t v_isSharedCheck_4184_; 
v_isSharedCheck_4184_ = !lean_is_exclusive(v_code_4037_);
if (v_isSharedCheck_4184_ == 0)
{
lean_object* v_unused_4185_; lean_object* v_unused_4186_; 
v_unused_4185_ = lean_ctor_get(v_code_4037_, 1);
lean_dec(v_unused_4185_);
v_unused_4186_ = lean_ctor_get(v_code_4037_, 0);
lean_dec(v_unused_4186_);
v___x_4179_ = v_code_4037_;
v_isShared_4180_ = v_isSharedCheck_4184_;
goto v_resetjp_4178_;
}
else
{
lean_dec(v_code_4037_);
v___x_4179_ = lean_box(0);
v_isShared_4180_ = v_isSharedCheck_4184_;
goto v_resetjp_4178_;
}
v_resetjp_4178_:
{
lean_object* v___x_4182_; 
if (v_isShared_4180_ == 0)
{
lean_ctor_set(v___x_4179_, 1, v_a_4167_);
lean_ctor_set(v___x_4179_, 0, v_decl_4038_);
v___x_4182_ = v___x_4179_;
goto v_reusejp_4181_;
}
else
{
lean_object* v_reuseFailAlloc_4183_; 
v_reuseFailAlloc_4183_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4183_, 0, v_decl_4038_);
lean_ctor_set(v_reuseFailAlloc_4183_, 1, v_a_4167_);
v___x_4182_ = v_reuseFailAlloc_4183_;
goto v_reusejp_4181_;
}
v_reusejp_4181_:
{
v___y_4170_ = v___x_4182_;
goto v___jp_4169_;
}
}
}
else
{
size_t v___x_4187_; size_t v___x_4188_; uint8_t v___x_4189_; 
v___x_4187_ = lean_ptr_addr(v_decl_4173_);
v___x_4188_ = lean_ptr_addr(v_decl_4038_);
v___x_4189_ = lean_usize_dec_eq(v___x_4187_, v___x_4188_);
if (v___x_4189_ == 0)
{
lean_object* v___x_4191_; uint8_t v_isShared_4192_; uint8_t v_isSharedCheck_4196_; 
v_isSharedCheck_4196_ = !lean_is_exclusive(v_code_4037_);
if (v_isSharedCheck_4196_ == 0)
{
lean_object* v_unused_4197_; lean_object* v_unused_4198_; 
v_unused_4197_ = lean_ctor_get(v_code_4037_, 1);
lean_dec(v_unused_4197_);
v_unused_4198_ = lean_ctor_get(v_code_4037_, 0);
lean_dec(v_unused_4198_);
v___x_4191_ = v_code_4037_;
v_isShared_4192_ = v_isSharedCheck_4196_;
goto v_resetjp_4190_;
}
else
{
lean_dec(v_code_4037_);
v___x_4191_ = lean_box(0);
v_isShared_4192_ = v_isSharedCheck_4196_;
goto v_resetjp_4190_;
}
v_resetjp_4190_:
{
lean_object* v___x_4194_; 
if (v_isShared_4192_ == 0)
{
lean_ctor_set(v___x_4191_, 1, v_a_4167_);
lean_ctor_set(v___x_4191_, 0, v_decl_4038_);
v___x_4194_ = v___x_4191_;
goto v_reusejp_4193_;
}
else
{
lean_object* v_reuseFailAlloc_4195_; 
v_reuseFailAlloc_4195_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4195_, 0, v_decl_4038_);
lean_ctor_set(v_reuseFailAlloc_4195_, 1, v_a_4167_);
v___x_4194_ = v_reuseFailAlloc_4195_;
goto v_reusejp_4193_;
}
v_reusejp_4193_:
{
v___y_4170_ = v___x_4194_;
goto v___jp_4169_;
}
}
}
else
{
lean_dec(v_a_4167_);
lean_dec_ref(v_decl_4038_);
v___y_4170_ = v_code_4037_;
goto v___jp_4169_;
}
}
}
else
{
lean_object* v___x_4199_; lean_object* v___x_4200_; 
lean_dec(v_a_4167_);
lean_dec_ref(v_decl_4038_);
lean_dec_ref(v_code_4037_);
v___x_4199_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2);
v___x_4200_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0(v___x_4199_);
v___y_4170_ = v___x_4200_;
goto v___jp_4169_;
}
v___jp_4169_:
{
lean_object* v___x_4171_; 
v___x_4171_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll(v_args_4168_, v___y_4170_, v_a_4040_, v_a_4041_, v_a_4042_, v_a_4043_, v_a_4044_, v_a_4045_);
if (lean_obj_tag(v___x_4171_) == 0)
{
lean_object* v_a_4172_; 
v_a_4172_ = lean_ctor_get(v___x_4171_, 0);
lean_inc(v_a_4172_);
lean_dec_ref_known(v___x_4171_, 1);
v_k_4050_ = v_a_4172_;
v___y_4051_ = v_a_4040_;
v___y_4052_ = v_a_4041_;
v___y_4053_ = v_a_4042_;
v___y_4054_ = v_a_4043_;
v___y_4055_ = v_a_4044_;
v___y_4056_ = v_a_4045_;
goto v___jp_4049_;
}
else
{
lean_dec_ref_known(v_value_4048_, 2);
lean_dec(v_fvarId_4047_);
return v___x_4171_;
}
}
}
case 6:
{
lean_object* v_a_4201_; lean_object* v_var_4202_; lean_object* v___x_4203_; lean_object* v_a_4204_; lean_object* v___x_4205_; lean_object* v_borrows_4206_; uint8_t v___x_4207_; 
v_a_4201_ = lean_ctor_get(v___x_4123_, 0);
lean_inc(v_a_4201_);
lean_dec_ref(v___x_4123_);
v_var_4202_ = lean_ctor_get(v_value_4048_, 1);
lean_inc(v_var_4202_);
v___x_4203_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded___redArg(v_var_4202_, v_a_4201_, v_a_4040_, v_a_4041_);
v_a_4204_ = lean_ctor_get(v___x_4203_, 0);
lean_inc(v_a_4204_);
lean_dec_ref(v___x_4203_);
v___x_4205_ = lean_st_ref_get(v_a_4041_);
v_borrows_4206_ = lean_ctor_get(v___x_4205_, 1);
lean_inc_ref(v_borrows_4206_);
lean_dec(v___x_4205_);
v___x_4207_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_borrows_4206_, v_fvarId_4047_);
lean_dec_ref(v_borrows_4206_);
if (v___x_4207_ == 0)
{
lean_object* v_varMap_4208_; lean_object* v___x_4209_; uint8_t v_isDefiniteRef_4210_; uint8_t v_persistent_4211_; lean_object* v___x_4212_; uint8_t v___y_4214_; 
v_varMap_4208_ = lean_ctor_get(v_a_4040_, 3);
v___x_4209_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0(v_varMap_4208_, v_fvarId_4047_);
v_isDefiniteRef_4210_ = lean_ctor_get_uint8(v___x_4209_, sizeof(void*)*2 + 1);
v_persistent_4211_ = lean_ctor_get_uint8(v___x_4209_, sizeof(void*)*2 + 2);
lean_dec_ref(v___x_4209_);
v___x_4212_ = lean_unsigned_to_nat(1u);
if (v_isDefiniteRef_4210_ == 0)
{
uint8_t v___x_4216_; 
v___x_4216_ = 1;
v___y_4214_ = v___x_4216_;
goto v___jp_4213_;
}
else
{
v___y_4214_ = v___x_4207_;
goto v___jp_4213_;
}
v___jp_4213_:
{
lean_object* v___x_4215_; 
lean_inc(v_fvarId_4047_);
v___x_4215_ = lean_alloc_ctor(11, 3, 2);
lean_ctor_set(v___x_4215_, 0, v_fvarId_4047_);
lean_ctor_set(v___x_4215_, 1, v___x_4212_);
lean_ctor_set(v___x_4215_, 2, v_a_4204_);
lean_ctor_set_uint8(v___x_4215_, sizeof(void*)*3, v___y_4214_);
lean_ctor_set_uint8(v___x_4215_, sizeof(void*)*3 + 1, v_persistent_4211_);
v_k_4088_ = v___x_4215_;
v___y_4089_ = v_a_4040_;
v___y_4090_ = v_a_4041_;
v___y_4091_ = v_a_4042_;
v___y_4092_ = v_a_4043_;
v___y_4093_ = v_a_4044_;
v___y_4094_ = v_a_4045_;
goto v___jp_4087_;
}
}
else
{
v_k_4088_ = v_a_4204_;
v___y_4089_ = v_a_4040_;
v___y_4090_ = v_a_4041_;
v___y_4091_ = v_a_4042_;
v___y_4092_ = v_a_4043_;
v___y_4093_ = v_a_4044_;
v___y_4094_ = v_a_4045_;
goto v___jp_4087_;
}
}
case 7:
{
lean_object* v_a_4217_; lean_object* v_var_4218_; lean_object* v___x_4219_; 
v_a_4217_ = lean_ctor_get(v___x_4123_, 0);
lean_inc(v_a_4217_);
lean_dec_ref(v___x_4123_);
v_var_4218_ = lean_ctor_get(v_value_4048_, 1);
lean_inc(v_var_4218_);
v___x_4219_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded___redArg(v_var_4218_, v_a_4217_, v_a_4040_, v_a_4041_);
if (lean_obj_tag(v_code_4037_) == 0)
{
lean_object* v_a_4220_; lean_object* v_decl_4221_; lean_object* v_k_4222_; size_t v___x_4223_; size_t v___x_4224_; uint8_t v___x_4225_; 
v_a_4220_ = lean_ctor_get(v___x_4219_, 0);
lean_inc(v_a_4220_);
lean_dec_ref(v___x_4219_);
v_decl_4221_ = lean_ctor_get(v_code_4037_, 0);
v_k_4222_ = lean_ctor_get(v_code_4037_, 1);
v___x_4223_ = lean_ptr_addr(v_k_4222_);
v___x_4224_ = lean_ptr_addr(v_a_4220_);
v___x_4225_ = lean_usize_dec_eq(v___x_4223_, v___x_4224_);
if (v___x_4225_ == 0)
{
lean_object* v___x_4227_; uint8_t v_isShared_4228_; uint8_t v_isSharedCheck_4232_; 
v_isSharedCheck_4232_ = !lean_is_exclusive(v_code_4037_);
if (v_isSharedCheck_4232_ == 0)
{
lean_object* v_unused_4233_; lean_object* v_unused_4234_; 
v_unused_4233_ = lean_ctor_get(v_code_4037_, 1);
lean_dec(v_unused_4233_);
v_unused_4234_ = lean_ctor_get(v_code_4037_, 0);
lean_dec(v_unused_4234_);
v___x_4227_ = v_code_4037_;
v_isShared_4228_ = v_isSharedCheck_4232_;
goto v_resetjp_4226_;
}
else
{
lean_dec(v_code_4037_);
v___x_4227_ = lean_box(0);
v_isShared_4228_ = v_isSharedCheck_4232_;
goto v_resetjp_4226_;
}
v_resetjp_4226_:
{
lean_object* v___x_4230_; 
if (v_isShared_4228_ == 0)
{
lean_ctor_set(v___x_4227_, 1, v_a_4220_);
lean_ctor_set(v___x_4227_, 0, v_decl_4038_);
v___x_4230_ = v___x_4227_;
goto v_reusejp_4229_;
}
else
{
lean_object* v_reuseFailAlloc_4231_; 
v_reuseFailAlloc_4231_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4231_, 0, v_decl_4038_);
lean_ctor_set(v_reuseFailAlloc_4231_, 1, v_a_4220_);
v___x_4230_ = v_reuseFailAlloc_4231_;
goto v_reusejp_4229_;
}
v_reusejp_4229_:
{
v_k_4050_ = v___x_4230_;
v___y_4051_ = v_a_4040_;
v___y_4052_ = v_a_4041_;
v___y_4053_ = v_a_4042_;
v___y_4054_ = v_a_4043_;
v___y_4055_ = v_a_4044_;
v___y_4056_ = v_a_4045_;
goto v___jp_4049_;
}
}
}
else
{
size_t v___x_4235_; size_t v___x_4236_; uint8_t v___x_4237_; 
v___x_4235_ = lean_ptr_addr(v_decl_4221_);
v___x_4236_ = lean_ptr_addr(v_decl_4038_);
v___x_4237_ = lean_usize_dec_eq(v___x_4235_, v___x_4236_);
if (v___x_4237_ == 0)
{
lean_object* v___x_4239_; uint8_t v_isShared_4240_; uint8_t v_isSharedCheck_4244_; 
v_isSharedCheck_4244_ = !lean_is_exclusive(v_code_4037_);
if (v_isSharedCheck_4244_ == 0)
{
lean_object* v_unused_4245_; lean_object* v_unused_4246_; 
v_unused_4245_ = lean_ctor_get(v_code_4037_, 1);
lean_dec(v_unused_4245_);
v_unused_4246_ = lean_ctor_get(v_code_4037_, 0);
lean_dec(v_unused_4246_);
v___x_4239_ = v_code_4037_;
v_isShared_4240_ = v_isSharedCheck_4244_;
goto v_resetjp_4238_;
}
else
{
lean_dec(v_code_4037_);
v___x_4239_ = lean_box(0);
v_isShared_4240_ = v_isSharedCheck_4244_;
goto v_resetjp_4238_;
}
v_resetjp_4238_:
{
lean_object* v___x_4242_; 
if (v_isShared_4240_ == 0)
{
lean_ctor_set(v___x_4239_, 1, v_a_4220_);
lean_ctor_set(v___x_4239_, 0, v_decl_4038_);
v___x_4242_ = v___x_4239_;
goto v_reusejp_4241_;
}
else
{
lean_object* v_reuseFailAlloc_4243_; 
v_reuseFailAlloc_4243_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4243_, 0, v_decl_4038_);
lean_ctor_set(v_reuseFailAlloc_4243_, 1, v_a_4220_);
v___x_4242_ = v_reuseFailAlloc_4243_;
goto v_reusejp_4241_;
}
v_reusejp_4241_:
{
v_k_4050_ = v___x_4242_;
v___y_4051_ = v_a_4040_;
v___y_4052_ = v_a_4041_;
v___y_4053_ = v_a_4042_;
v___y_4054_ = v_a_4043_;
v___y_4055_ = v_a_4044_;
v___y_4056_ = v_a_4045_;
goto v___jp_4049_;
}
}
}
else
{
lean_dec(v_a_4220_);
lean_dec_ref(v_decl_4038_);
v_k_4050_ = v_code_4037_;
v___y_4051_ = v_a_4040_;
v___y_4052_ = v_a_4041_;
v___y_4053_ = v_a_4042_;
v___y_4054_ = v_a_4043_;
v___y_4055_ = v_a_4044_;
v___y_4056_ = v_a_4045_;
goto v___jp_4049_;
}
}
}
else
{
lean_object* v___x_4247_; lean_object* v___x_4248_; 
lean_dec_ref(v___x_4219_);
lean_dec_ref(v_decl_4038_);
lean_dec_ref(v_code_4037_);
v___x_4247_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2);
v___x_4248_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0(v___x_4247_);
v_k_4050_ = v___x_4248_;
v___y_4051_ = v_a_4040_;
v___y_4052_ = v_a_4041_;
v___y_4053_ = v_a_4042_;
v___y_4054_ = v_a_4043_;
v___y_4055_ = v_a_4044_;
v___y_4056_ = v_a_4045_;
goto v___jp_4049_;
}
}
case 8:
{
lean_object* v_a_4249_; lean_object* v_var_4250_; lean_object* v___x_4251_; 
v_a_4249_ = lean_ctor_get(v___x_4123_, 0);
lean_inc(v_a_4249_);
lean_dec_ref(v___x_4123_);
v_var_4250_ = lean_ctor_get(v_value_4048_, 2);
lean_inc(v_var_4250_);
v___x_4251_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded___redArg(v_var_4250_, v_a_4249_, v_a_4040_, v_a_4041_);
if (lean_obj_tag(v_code_4037_) == 0)
{
lean_object* v_a_4252_; lean_object* v_decl_4253_; lean_object* v_k_4254_; size_t v___x_4255_; size_t v___x_4256_; uint8_t v___x_4257_; 
v_a_4252_ = lean_ctor_get(v___x_4251_, 0);
lean_inc(v_a_4252_);
lean_dec_ref(v___x_4251_);
v_decl_4253_ = lean_ctor_get(v_code_4037_, 0);
v_k_4254_ = lean_ctor_get(v_code_4037_, 1);
v___x_4255_ = lean_ptr_addr(v_k_4254_);
v___x_4256_ = lean_ptr_addr(v_a_4252_);
v___x_4257_ = lean_usize_dec_eq(v___x_4255_, v___x_4256_);
if (v___x_4257_ == 0)
{
lean_object* v___x_4259_; uint8_t v_isShared_4260_; uint8_t v_isSharedCheck_4264_; 
v_isSharedCheck_4264_ = !lean_is_exclusive(v_code_4037_);
if (v_isSharedCheck_4264_ == 0)
{
lean_object* v_unused_4265_; lean_object* v_unused_4266_; 
v_unused_4265_ = lean_ctor_get(v_code_4037_, 1);
lean_dec(v_unused_4265_);
v_unused_4266_ = lean_ctor_get(v_code_4037_, 0);
lean_dec(v_unused_4266_);
v___x_4259_ = v_code_4037_;
v_isShared_4260_ = v_isSharedCheck_4264_;
goto v_resetjp_4258_;
}
else
{
lean_dec(v_code_4037_);
v___x_4259_ = lean_box(0);
v_isShared_4260_ = v_isSharedCheck_4264_;
goto v_resetjp_4258_;
}
v_resetjp_4258_:
{
lean_object* v___x_4262_; 
if (v_isShared_4260_ == 0)
{
lean_ctor_set(v___x_4259_, 1, v_a_4252_);
lean_ctor_set(v___x_4259_, 0, v_decl_4038_);
v___x_4262_ = v___x_4259_;
goto v_reusejp_4261_;
}
else
{
lean_object* v_reuseFailAlloc_4263_; 
v_reuseFailAlloc_4263_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4263_, 0, v_decl_4038_);
lean_ctor_set(v_reuseFailAlloc_4263_, 1, v_a_4252_);
v___x_4262_ = v_reuseFailAlloc_4263_;
goto v_reusejp_4261_;
}
v_reusejp_4261_:
{
v_k_4050_ = v___x_4262_;
v___y_4051_ = v_a_4040_;
v___y_4052_ = v_a_4041_;
v___y_4053_ = v_a_4042_;
v___y_4054_ = v_a_4043_;
v___y_4055_ = v_a_4044_;
v___y_4056_ = v_a_4045_;
goto v___jp_4049_;
}
}
}
else
{
size_t v___x_4267_; size_t v___x_4268_; uint8_t v___x_4269_; 
v___x_4267_ = lean_ptr_addr(v_decl_4253_);
v___x_4268_ = lean_ptr_addr(v_decl_4038_);
v___x_4269_ = lean_usize_dec_eq(v___x_4267_, v___x_4268_);
if (v___x_4269_ == 0)
{
lean_object* v___x_4271_; uint8_t v_isShared_4272_; uint8_t v_isSharedCheck_4276_; 
v_isSharedCheck_4276_ = !lean_is_exclusive(v_code_4037_);
if (v_isSharedCheck_4276_ == 0)
{
lean_object* v_unused_4277_; lean_object* v_unused_4278_; 
v_unused_4277_ = lean_ctor_get(v_code_4037_, 1);
lean_dec(v_unused_4277_);
v_unused_4278_ = lean_ctor_get(v_code_4037_, 0);
lean_dec(v_unused_4278_);
v___x_4271_ = v_code_4037_;
v_isShared_4272_ = v_isSharedCheck_4276_;
goto v_resetjp_4270_;
}
else
{
lean_dec(v_code_4037_);
v___x_4271_ = lean_box(0);
v_isShared_4272_ = v_isSharedCheck_4276_;
goto v_resetjp_4270_;
}
v_resetjp_4270_:
{
lean_object* v___x_4274_; 
if (v_isShared_4272_ == 0)
{
lean_ctor_set(v___x_4271_, 1, v_a_4252_);
lean_ctor_set(v___x_4271_, 0, v_decl_4038_);
v___x_4274_ = v___x_4271_;
goto v_reusejp_4273_;
}
else
{
lean_object* v_reuseFailAlloc_4275_; 
v_reuseFailAlloc_4275_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4275_, 0, v_decl_4038_);
lean_ctor_set(v_reuseFailAlloc_4275_, 1, v_a_4252_);
v___x_4274_ = v_reuseFailAlloc_4275_;
goto v_reusejp_4273_;
}
v_reusejp_4273_:
{
v_k_4050_ = v___x_4274_;
v___y_4051_ = v_a_4040_;
v___y_4052_ = v_a_4041_;
v___y_4053_ = v_a_4042_;
v___y_4054_ = v_a_4043_;
v___y_4055_ = v_a_4044_;
v___y_4056_ = v_a_4045_;
goto v___jp_4049_;
}
}
}
else
{
lean_dec(v_a_4252_);
lean_dec_ref(v_decl_4038_);
v_k_4050_ = v_code_4037_;
v___y_4051_ = v_a_4040_;
v___y_4052_ = v_a_4041_;
v___y_4053_ = v_a_4042_;
v___y_4054_ = v_a_4043_;
v___y_4055_ = v_a_4044_;
v___y_4056_ = v_a_4045_;
goto v___jp_4049_;
}
}
}
else
{
lean_object* v___x_4279_; lean_object* v___x_4280_; 
lean_dec_ref(v___x_4251_);
lean_dec_ref(v_decl_4038_);
lean_dec_ref(v_code_4037_);
v___x_4279_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2);
v___x_4280_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0(v___x_4279_);
v_k_4050_ = v___x_4280_;
v___y_4051_ = v_a_4040_;
v___y_4052_ = v_a_4041_;
v___y_4053_ = v_a_4042_;
v___y_4054_ = v_a_4043_;
v___y_4055_ = v_a_4044_;
v___y_4056_ = v_a_4045_;
goto v___jp_4049_;
}
}
case 9:
{
lean_object* v_a_4281_; lean_object* v_fn_4282_; lean_object* v_args_4283_; lean_object* v___y_4285_; lean_object* v___y_4286_; lean_object* v___y_4287_; lean_object* v___y_4288_; lean_object* v___y_4289_; lean_object* v___y_4290_; lean_object* v___y_4291_; lean_object* v___y_4292_; lean_object* v___x_4295_; 
v_a_4281_ = lean_ctor_get(v___x_4123_, 0);
lean_inc(v_a_4281_);
lean_dec_ref(v___x_4123_);
v_fn_4282_ = lean_ctor_get(v_value_4048_, 0);
v_args_4283_ = lean_ctor_get(v_value_4048_, 1);
lean_inc(v_fn_4282_);
v___x_4295_ = l_Lean_Compiler_LCNF_getImpureSignature_x3f___redArg(v_fn_4282_, v_a_4045_);
if (lean_obj_tag(v___x_4295_) == 0)
{
lean_object* v_a_4296_; uint8_t v___x_4297_; lean_object* v___y_4299_; lean_object* v___y_4300_; lean_object* v_value_4301_; lean_object* v___y_4302_; lean_object* v___y_4303_; lean_object* v___y_4304_; lean_object* v___y_4305_; lean_object* v___y_4306_; lean_object* v___y_4307_; lean_object* v___y_4347_; lean_object* v___y_4348_; uint8_t v___y_4349_; lean_object* v___y_4350_; lean_object* v___y_4358_; lean_object* v___y_4359_; uint8_t v___y_4360_; uint8_t v___y_4361_; lean_object* v___y_4362_; lean_object* v___y_4370_; 
v_a_4296_ = lean_ctor_get(v___x_4295_, 0);
lean_inc(v_a_4296_);
lean_dec_ref_known(v___x_4295_, 1);
v___x_4297_ = 1;
if (lean_obj_tag(v_a_4296_) == 0)
{
lean_object* v___x_4395_; lean_object* v___x_4396_; 
v___x_4395_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__11, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__11_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__11);
v___x_4396_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__1(v___x_4395_);
v___y_4370_ = v___x_4396_;
goto v___jp_4369_;
}
else
{
lean_object* v_val_4397_; 
v_val_4397_ = lean_ctor_get(v_a_4296_, 0);
lean_inc(v_val_4397_);
lean_dec_ref_known(v_a_4296_, 1);
v___y_4370_ = v_val_4397_;
goto v___jp_4369_;
}
v___jp_4298_:
{
lean_object* v___x_4308_; 
v___x_4308_ = l_Lean_Compiler_LCNF_LetDecl_updateValue___redArg(v___x_4297_, v_decl_4038_, v_value_4301_, v___y_4305_);
if (lean_obj_tag(v___x_4308_) == 0)
{
if (lean_obj_tag(v_code_4037_) == 0)
{
lean_object* v_a_4309_; lean_object* v_decl_4310_; lean_object* v_k_4311_; size_t v___x_4312_; size_t v___x_4313_; uint8_t v___x_4314_; 
v_a_4309_ = lean_ctor_get(v___x_4308_, 0);
lean_inc(v_a_4309_);
lean_dec_ref_known(v___x_4308_, 1);
v_decl_4310_ = lean_ctor_get(v_code_4037_, 0);
v_k_4311_ = lean_ctor_get(v_code_4037_, 1);
v___x_4312_ = lean_ptr_addr(v_k_4311_);
v___x_4313_ = lean_ptr_addr(v___y_4299_);
v___x_4314_ = lean_usize_dec_eq(v___x_4312_, v___x_4313_);
if (v___x_4314_ == 0)
{
lean_object* v___x_4316_; uint8_t v_isShared_4317_; uint8_t v_isSharedCheck_4321_; 
v_isSharedCheck_4321_ = !lean_is_exclusive(v_code_4037_);
if (v_isSharedCheck_4321_ == 0)
{
lean_object* v_unused_4322_; lean_object* v_unused_4323_; 
v_unused_4322_ = lean_ctor_get(v_code_4037_, 1);
lean_dec(v_unused_4322_);
v_unused_4323_ = lean_ctor_get(v_code_4037_, 0);
lean_dec(v_unused_4323_);
v___x_4316_ = v_code_4037_;
v_isShared_4317_ = v_isSharedCheck_4321_;
goto v_resetjp_4315_;
}
else
{
lean_dec(v_code_4037_);
v___x_4316_ = lean_box(0);
v_isShared_4317_ = v_isSharedCheck_4321_;
goto v_resetjp_4315_;
}
v_resetjp_4315_:
{
lean_object* v___x_4319_; 
if (v_isShared_4317_ == 0)
{
lean_ctor_set(v___x_4316_, 1, v___y_4299_);
lean_ctor_set(v___x_4316_, 0, v_a_4309_);
v___x_4319_ = v___x_4316_;
goto v_reusejp_4318_;
}
else
{
lean_object* v_reuseFailAlloc_4320_; 
v_reuseFailAlloc_4320_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4320_, 0, v_a_4309_);
lean_ctor_set(v_reuseFailAlloc_4320_, 1, v___y_4299_);
v___x_4319_ = v_reuseFailAlloc_4320_;
goto v_reusejp_4318_;
}
v_reusejp_4318_:
{
v___y_4285_ = v___y_4303_;
v___y_4286_ = v___y_4300_;
v___y_4287_ = v___y_4307_;
v___y_4288_ = v___y_4306_;
v___y_4289_ = v___y_4305_;
v___y_4290_ = v___y_4304_;
v___y_4291_ = v___y_4302_;
v___y_4292_ = v___x_4319_;
goto v___jp_4284_;
}
}
}
else
{
size_t v___x_4324_; size_t v___x_4325_; uint8_t v___x_4326_; 
v___x_4324_ = lean_ptr_addr(v_decl_4310_);
v___x_4325_ = lean_ptr_addr(v_a_4309_);
v___x_4326_ = lean_usize_dec_eq(v___x_4324_, v___x_4325_);
if (v___x_4326_ == 0)
{
lean_object* v___x_4328_; uint8_t v_isShared_4329_; uint8_t v_isSharedCheck_4333_; 
v_isSharedCheck_4333_ = !lean_is_exclusive(v_code_4037_);
if (v_isSharedCheck_4333_ == 0)
{
lean_object* v_unused_4334_; lean_object* v_unused_4335_; 
v_unused_4334_ = lean_ctor_get(v_code_4037_, 1);
lean_dec(v_unused_4334_);
v_unused_4335_ = lean_ctor_get(v_code_4037_, 0);
lean_dec(v_unused_4335_);
v___x_4328_ = v_code_4037_;
v_isShared_4329_ = v_isSharedCheck_4333_;
goto v_resetjp_4327_;
}
else
{
lean_dec(v_code_4037_);
v___x_4328_ = lean_box(0);
v_isShared_4329_ = v_isSharedCheck_4333_;
goto v_resetjp_4327_;
}
v_resetjp_4327_:
{
lean_object* v___x_4331_; 
if (v_isShared_4329_ == 0)
{
lean_ctor_set(v___x_4328_, 1, v___y_4299_);
lean_ctor_set(v___x_4328_, 0, v_a_4309_);
v___x_4331_ = v___x_4328_;
goto v_reusejp_4330_;
}
else
{
lean_object* v_reuseFailAlloc_4332_; 
v_reuseFailAlloc_4332_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4332_, 0, v_a_4309_);
lean_ctor_set(v_reuseFailAlloc_4332_, 1, v___y_4299_);
v___x_4331_ = v_reuseFailAlloc_4332_;
goto v_reusejp_4330_;
}
v_reusejp_4330_:
{
v___y_4285_ = v___y_4303_;
v___y_4286_ = v___y_4300_;
v___y_4287_ = v___y_4307_;
v___y_4288_ = v___y_4306_;
v___y_4289_ = v___y_4305_;
v___y_4290_ = v___y_4304_;
v___y_4291_ = v___y_4302_;
v___y_4292_ = v___x_4331_;
goto v___jp_4284_;
}
}
}
else
{
lean_dec(v_a_4309_);
lean_dec_ref(v___y_4299_);
v___y_4285_ = v___y_4303_;
v___y_4286_ = v___y_4300_;
v___y_4287_ = v___y_4307_;
v___y_4288_ = v___y_4306_;
v___y_4289_ = v___y_4305_;
v___y_4290_ = v___y_4304_;
v___y_4291_ = v___y_4302_;
v___y_4292_ = v_code_4037_;
goto v___jp_4284_;
}
}
}
else
{
lean_object* v___x_4336_; lean_object* v___x_4337_; 
lean_dec_ref_known(v___x_4308_, 1);
lean_dec_ref(v___y_4299_);
lean_dec_ref(v_code_4037_);
v___x_4336_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2);
v___x_4337_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0(v___x_4336_);
v___y_4285_ = v___y_4303_;
v___y_4286_ = v___y_4300_;
v___y_4287_ = v___y_4307_;
v___y_4288_ = v___y_4306_;
v___y_4289_ = v___y_4305_;
v___y_4290_ = v___y_4304_;
v___y_4291_ = v___y_4302_;
v___y_4292_ = v___x_4337_;
goto v___jp_4284_;
}
}
else
{
lean_object* v_a_4338_; lean_object* v___x_4340_; uint8_t v_isShared_4341_; uint8_t v_isSharedCheck_4345_; 
lean_dec_ref(v___y_4300_);
lean_dec_ref(v___y_4299_);
lean_dec_ref_known(v_value_4048_, 2);
lean_dec(v_fvarId_4047_);
lean_dec_ref(v_code_4037_);
v_a_4338_ = lean_ctor_get(v___x_4308_, 0);
v_isSharedCheck_4345_ = !lean_is_exclusive(v___x_4308_);
if (v_isSharedCheck_4345_ == 0)
{
v___x_4340_ = v___x_4308_;
v_isShared_4341_ = v_isSharedCheck_4345_;
goto v_resetjp_4339_;
}
else
{
lean_inc(v_a_4338_);
lean_dec(v___x_4308_);
v___x_4340_ = lean_box(0);
v_isShared_4341_ = v_isSharedCheck_4345_;
goto v_resetjp_4339_;
}
v_resetjp_4339_:
{
lean_object* v___x_4343_; 
if (v_isShared_4341_ == 0)
{
v___x_4343_ = v___x_4340_;
goto v_reusejp_4342_;
}
else
{
lean_object* v_reuseFailAlloc_4344_; 
v_reuseFailAlloc_4344_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4344_, 0, v_a_4338_);
v___x_4343_ = v_reuseFailAlloc_4344_;
goto v_reusejp_4342_;
}
v_reusejp_4342_:
{
return v___x_4343_;
}
}
}
}
v___jp_4346_:
{
lean_object* v___x_4351_; lean_object* v___x_4352_; uint8_t v___x_4353_; 
v___x_4351_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl___closed__3));
lean_inc_ref(v___y_4350_);
v___x_4352_ = l_Lean_Name_mkStr2(v___y_4350_, v___x_4351_);
v___x_4353_ = lean_name_eq(v_fn_4282_, v___x_4352_);
lean_dec(v___x_4352_);
if (v___x_4353_ == 0)
{
lean_inc_ref(v_value_4048_);
v___y_4299_ = v___y_4347_;
v___y_4300_ = v___y_4348_;
v_value_4301_ = v_value_4048_;
v___y_4302_ = v_a_4040_;
v___y_4303_ = v_a_4041_;
v___y_4304_ = v_a_4042_;
v___y_4305_ = v_a_4043_;
v___y_4306_ = v_a_4044_;
v___y_4307_ = v_a_4045_;
goto v___jp_4298_;
}
else
{
if (v___y_4349_ == 0)
{
lean_inc_ref(v_value_4048_);
v___y_4299_ = v___y_4347_;
v___y_4300_ = v___y_4348_;
v_value_4301_ = v_value_4048_;
v___y_4302_ = v_a_4040_;
v___y_4303_ = v_a_4041_;
v___y_4304_ = v_a_4042_;
v___y_4305_ = v_a_4043_;
v___y_4306_ = v_a_4044_;
v___y_4307_ = v_a_4045_;
goto v___jp_4298_;
}
else
{
lean_object* v___x_4354_; lean_object* v___x_4355_; lean_object* v___x_4356_; 
v___x_4354_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__3));
lean_inc_ref(v___y_4350_);
v___x_4355_ = l_Lean_Name_mkStr2(v___y_4350_, v___x_4354_);
lean_inc_ref(v_args_4283_);
v___x_4356_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_4356_, 0, v___x_4355_);
lean_ctor_set(v___x_4356_, 1, v_args_4283_);
v___y_4299_ = v___y_4347_;
v___y_4300_ = v___y_4348_;
v_value_4301_ = v___x_4356_;
v___y_4302_ = v_a_4040_;
v___y_4303_ = v_a_4041_;
v___y_4304_ = v_a_4042_;
v___y_4305_ = v_a_4043_;
v___y_4306_ = v_a_4044_;
v___y_4307_ = v_a_4045_;
goto v___jp_4298_;
}
}
}
v___jp_4357_:
{
lean_object* v___x_4363_; lean_object* v___x_4364_; uint8_t v___x_4365_; 
v___x_4363_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl___closed__2));
lean_inc_ref(v___y_4362_);
v___x_4364_ = l_Lean_Name_mkStr2(v___y_4362_, v___x_4363_);
v___x_4365_ = lean_name_eq(v_fn_4282_, v___x_4364_);
lean_dec(v___x_4364_);
if (v___x_4365_ == 0)
{
v___y_4347_ = v___y_4358_;
v___y_4348_ = v___y_4359_;
v___y_4349_ = v___y_4361_;
v___y_4350_ = v___y_4362_;
goto v___jp_4346_;
}
else
{
if (v___y_4360_ == 0)
{
v___y_4347_ = v___y_4358_;
v___y_4348_ = v___y_4359_;
v___y_4349_ = v___y_4361_;
v___y_4350_ = v___y_4362_;
goto v___jp_4346_;
}
else
{
lean_object* v___x_4366_; lean_object* v___x_4367_; lean_object* v___x_4368_; 
v___x_4366_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__4));
lean_inc_ref(v___y_4362_);
v___x_4367_ = l_Lean_Name_mkStr2(v___y_4362_, v___x_4366_);
lean_inc_ref(v_args_4283_);
v___x_4368_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_4368_, 0, v___x_4367_);
lean_ctor_set(v___x_4368_, 1, v_args_4283_);
v___y_4299_ = v___y_4358_;
v___y_4300_ = v___y_4359_;
v_value_4301_ = v___x_4368_;
v___y_4302_ = v_a_4040_;
v___y_4303_ = v_a_4041_;
v___y_4304_ = v_a_4042_;
v___y_4305_ = v_a_4043_;
v___y_4306_ = v_a_4044_;
v___y_4307_ = v_a_4045_;
goto v___jp_4298_;
}
}
}
v___jp_4369_:
{
lean_object* v_params_4371_; lean_object* v___x_4372_; 
v_params_4371_ = lean_ctor_get(v___y_4370_, 3);
lean_inc_ref_n(v_params_4371_, 2);
lean_dec_ref(v___y_4370_);
v___x_4372_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecAfterFullApp(v_args_4283_, v_params_4371_, v_a_4281_, v_a_4040_, v_a_4041_, v_a_4042_, v_a_4043_, v_a_4044_, v_a_4045_);
if (lean_obj_tag(v___x_4372_) == 0)
{
lean_object* v_a_4373_; lean_object* v___x_4374_; lean_object* v_borrows_4375_; uint8_t v___x_4376_; lean_object* v___x_4377_; lean_object* v_borrows_4378_; uint8_t v___x_4379_; lean_object* v___x_4380_; lean_object* v_borrows_4381_; lean_object* v___x_4383_; uint8_t v_isShared_4384_; uint8_t v_isSharedCheck_4393_; 
v_a_4373_ = lean_ctor_get(v___x_4372_, 0);
lean_inc(v_a_4373_);
lean_dec_ref_known(v___x_4372_, 1);
v___x_4374_ = lean_st_ref_get(v_a_4041_);
v_borrows_4375_ = lean_ctor_get(v___x_4374_, 1);
lean_inc_ref(v_borrows_4375_);
lean_dec(v___x_4374_);
v___x_4376_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_borrows_4375_, v_fvarId_4047_);
lean_dec_ref(v_borrows_4375_);
v___x_4377_ = lean_st_ref_get(v_a_4041_);
v_borrows_4378_ = lean_ctor_get(v___x_4377_, 1);
lean_inc_ref(v_borrows_4378_);
lean_dec(v___x_4377_);
v___x_4379_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_borrows_4378_, v_fvarId_4047_);
lean_dec_ref(v_borrows_4378_);
v___x_4380_ = lean_st_ref_get(v_a_4041_);
v_borrows_4381_ = lean_ctor_get(v___x_4380_, 1);
v_isSharedCheck_4393_ = !lean_is_exclusive(v___x_4380_);
if (v_isSharedCheck_4393_ == 0)
{
lean_object* v_unused_4394_; 
v_unused_4394_ = lean_ctor_get(v___x_4380_, 0);
lean_dec(v_unused_4394_);
v___x_4383_ = v___x_4380_;
v_isShared_4384_ = v_isSharedCheck_4393_;
goto v_resetjp_4382_;
}
else
{
lean_inc(v_borrows_4381_);
lean_dec(v___x_4380_);
v___x_4383_ = lean_box(0);
v_isShared_4384_ = v_isSharedCheck_4393_;
goto v_resetjp_4382_;
}
v_resetjp_4382_:
{
uint8_t v___x_4385_; lean_object* v___x_4386_; lean_object* v___x_4387_; uint8_t v___x_4388_; 
v___x_4385_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_borrows_4381_, v_fvarId_4047_);
lean_dec_ref(v_borrows_4381_);
v___x_4386_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl___closed__0));
v___x_4387_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__5));
v___x_4388_ = lean_name_eq(v_fn_4282_, v___x_4387_);
if (v___x_4388_ == 0)
{
lean_del_object(v___x_4383_);
v___y_4358_ = v_a_4373_;
v___y_4359_ = v_params_4371_;
v___y_4360_ = v___x_4379_;
v___y_4361_ = v___x_4385_;
v___y_4362_ = v___x_4386_;
goto v___jp_4357_;
}
else
{
if (v___x_4376_ == 0)
{
lean_del_object(v___x_4383_);
v___y_4358_ = v_a_4373_;
v___y_4359_ = v_params_4371_;
v___y_4360_ = v___x_4379_;
v___y_4361_ = v___x_4385_;
v___y_4362_ = v___x_4386_;
goto v___jp_4357_;
}
else
{
lean_object* v___x_4389_; lean_object* v___x_4391_; 
v___x_4389_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__7));
lean_inc_ref(v_args_4283_);
if (v_isShared_4384_ == 0)
{
lean_ctor_set_tag(v___x_4383_, 9);
lean_ctor_set(v___x_4383_, 1, v_args_4283_);
lean_ctor_set(v___x_4383_, 0, v___x_4389_);
v___x_4391_ = v___x_4383_;
goto v_reusejp_4390_;
}
else
{
lean_object* v_reuseFailAlloc_4392_; 
v_reuseFailAlloc_4392_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4392_, 0, v___x_4389_);
lean_ctor_set(v_reuseFailAlloc_4392_, 1, v_args_4283_);
v___x_4391_ = v_reuseFailAlloc_4392_;
goto v_reusejp_4390_;
}
v_reusejp_4390_:
{
v___y_4299_ = v_a_4373_;
v___y_4300_ = v_params_4371_;
v_value_4301_ = v___x_4391_;
v___y_4302_ = v_a_4040_;
v___y_4303_ = v_a_4041_;
v___y_4304_ = v_a_4042_;
v___y_4305_ = v_a_4043_;
v___y_4306_ = v_a_4044_;
v___y_4307_ = v_a_4045_;
goto v___jp_4298_;
}
}
}
}
}
else
{
lean_dec_ref(v_params_4371_);
lean_dec_ref_known(v_value_4048_, 2);
lean_dec(v_fvarId_4047_);
lean_dec_ref(v_decl_4038_);
lean_dec_ref(v_code_4037_);
return v___x_4372_;
}
}
}
else
{
lean_object* v_a_4398_; lean_object* v___x_4400_; uint8_t v_isShared_4401_; uint8_t v_isSharedCheck_4405_; 
lean_dec_ref_known(v_value_4048_, 2);
lean_dec(v_a_4281_);
lean_dec(v_fvarId_4047_);
lean_dec_ref(v_decl_4038_);
lean_dec_ref(v_code_4037_);
v_a_4398_ = lean_ctor_get(v___x_4295_, 0);
v_isSharedCheck_4405_ = !lean_is_exclusive(v___x_4295_);
if (v_isSharedCheck_4405_ == 0)
{
v___x_4400_ = v___x_4295_;
v_isShared_4401_ = v_isSharedCheck_4405_;
goto v_resetjp_4399_;
}
else
{
lean_inc(v_a_4398_);
lean_dec(v___x_4295_);
v___x_4400_ = lean_box(0);
v_isShared_4401_ = v_isSharedCheck_4405_;
goto v_resetjp_4399_;
}
v_resetjp_4399_:
{
lean_object* v___x_4403_; 
if (v_isShared_4401_ == 0)
{
v___x_4403_ = v___x_4400_;
goto v_reusejp_4402_;
}
else
{
lean_object* v_reuseFailAlloc_4404_; 
v_reuseFailAlloc_4404_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4404_, 0, v_a_4398_);
v___x_4403_ = v_reuseFailAlloc_4404_;
goto v_reusejp_4402_;
}
v_reusejp_4402_:
{
return v___x_4403_;
}
}
}
v___jp_4284_:
{
lean_object* v___x_4293_; 
v___x_4293_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBefore(v_args_4283_, v___y_4286_, v___y_4292_, v___y_4291_, v___y_4285_, v___y_4290_, v___y_4289_, v___y_4288_, v___y_4287_);
if (lean_obj_tag(v___x_4293_) == 0)
{
lean_object* v_a_4294_; 
v_a_4294_ = lean_ctor_get(v___x_4293_, 0);
lean_inc(v_a_4294_);
lean_dec_ref_known(v___x_4293_, 1);
v_k_4050_ = v_a_4294_;
v___y_4051_ = v___y_4291_;
v___y_4052_ = v___y_4285_;
v___y_4053_ = v___y_4290_;
v___y_4054_ = v___y_4289_;
v___y_4055_ = v___y_4288_;
v___y_4056_ = v___y_4287_;
goto v___jp_4049_;
}
else
{
lean_dec_ref_known(v_value_4048_, 2);
lean_dec(v_fvarId_4047_);
return v___x_4293_;
}
}
}
case 10:
{
lean_object* v_a_4406_; lean_object* v_args_4407_; lean_object* v___y_4409_; 
v_a_4406_ = lean_ctor_get(v___x_4123_, 0);
lean_inc(v_a_4406_);
lean_dec_ref(v___x_4123_);
v_args_4407_ = lean_ctor_get(v_value_4048_, 1);
if (lean_obj_tag(v_code_4037_) == 0)
{
lean_object* v_decl_4412_; lean_object* v_k_4413_; size_t v___x_4414_; size_t v___x_4415_; uint8_t v___x_4416_; 
v_decl_4412_ = lean_ctor_get(v_code_4037_, 0);
v_k_4413_ = lean_ctor_get(v_code_4037_, 1);
v___x_4414_ = lean_ptr_addr(v_k_4413_);
v___x_4415_ = lean_ptr_addr(v_a_4406_);
v___x_4416_ = lean_usize_dec_eq(v___x_4414_, v___x_4415_);
if (v___x_4416_ == 0)
{
lean_object* v___x_4418_; uint8_t v_isShared_4419_; uint8_t v_isSharedCheck_4423_; 
v_isSharedCheck_4423_ = !lean_is_exclusive(v_code_4037_);
if (v_isSharedCheck_4423_ == 0)
{
lean_object* v_unused_4424_; lean_object* v_unused_4425_; 
v_unused_4424_ = lean_ctor_get(v_code_4037_, 1);
lean_dec(v_unused_4424_);
v_unused_4425_ = lean_ctor_get(v_code_4037_, 0);
lean_dec(v_unused_4425_);
v___x_4418_ = v_code_4037_;
v_isShared_4419_ = v_isSharedCheck_4423_;
goto v_resetjp_4417_;
}
else
{
lean_dec(v_code_4037_);
v___x_4418_ = lean_box(0);
v_isShared_4419_ = v_isSharedCheck_4423_;
goto v_resetjp_4417_;
}
v_resetjp_4417_:
{
lean_object* v___x_4421_; 
if (v_isShared_4419_ == 0)
{
lean_ctor_set(v___x_4418_, 1, v_a_4406_);
lean_ctor_set(v___x_4418_, 0, v_decl_4038_);
v___x_4421_ = v___x_4418_;
goto v_reusejp_4420_;
}
else
{
lean_object* v_reuseFailAlloc_4422_; 
v_reuseFailAlloc_4422_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4422_, 0, v_decl_4038_);
lean_ctor_set(v_reuseFailAlloc_4422_, 1, v_a_4406_);
v___x_4421_ = v_reuseFailAlloc_4422_;
goto v_reusejp_4420_;
}
v_reusejp_4420_:
{
v___y_4409_ = v___x_4421_;
goto v___jp_4408_;
}
}
}
else
{
size_t v___x_4426_; size_t v___x_4427_; uint8_t v___x_4428_; 
v___x_4426_ = lean_ptr_addr(v_decl_4412_);
v___x_4427_ = lean_ptr_addr(v_decl_4038_);
v___x_4428_ = lean_usize_dec_eq(v___x_4426_, v___x_4427_);
if (v___x_4428_ == 0)
{
lean_object* v___x_4430_; uint8_t v_isShared_4431_; uint8_t v_isSharedCheck_4435_; 
v_isSharedCheck_4435_ = !lean_is_exclusive(v_code_4037_);
if (v_isSharedCheck_4435_ == 0)
{
lean_object* v_unused_4436_; lean_object* v_unused_4437_; 
v_unused_4436_ = lean_ctor_get(v_code_4037_, 1);
lean_dec(v_unused_4436_);
v_unused_4437_ = lean_ctor_get(v_code_4037_, 0);
lean_dec(v_unused_4437_);
v___x_4430_ = v_code_4037_;
v_isShared_4431_ = v_isSharedCheck_4435_;
goto v_resetjp_4429_;
}
else
{
lean_dec(v_code_4037_);
v___x_4430_ = lean_box(0);
v_isShared_4431_ = v_isSharedCheck_4435_;
goto v_resetjp_4429_;
}
v_resetjp_4429_:
{
lean_object* v___x_4433_; 
if (v_isShared_4431_ == 0)
{
lean_ctor_set(v___x_4430_, 1, v_a_4406_);
lean_ctor_set(v___x_4430_, 0, v_decl_4038_);
v___x_4433_ = v___x_4430_;
goto v_reusejp_4432_;
}
else
{
lean_object* v_reuseFailAlloc_4434_; 
v_reuseFailAlloc_4434_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4434_, 0, v_decl_4038_);
lean_ctor_set(v_reuseFailAlloc_4434_, 1, v_a_4406_);
v___x_4433_ = v_reuseFailAlloc_4434_;
goto v_reusejp_4432_;
}
v_reusejp_4432_:
{
v___y_4409_ = v___x_4433_;
goto v___jp_4408_;
}
}
}
else
{
lean_dec(v_a_4406_);
lean_dec_ref(v_decl_4038_);
v___y_4409_ = v_code_4037_;
goto v___jp_4408_;
}
}
}
else
{
lean_object* v___x_4438_; lean_object* v___x_4439_; 
lean_dec(v_a_4406_);
lean_dec_ref(v_decl_4038_);
lean_dec_ref(v_code_4037_);
v___x_4438_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2);
v___x_4439_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0(v___x_4438_);
v___y_4409_ = v___x_4439_;
goto v___jp_4408_;
}
v___jp_4408_:
{
lean_object* v___x_4410_; 
v___x_4410_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll(v_args_4407_, v___y_4409_, v_a_4040_, v_a_4041_, v_a_4042_, v_a_4043_, v_a_4044_, v_a_4045_);
if (lean_obj_tag(v___x_4410_) == 0)
{
lean_object* v_a_4411_; 
v_a_4411_ = lean_ctor_get(v___x_4410_, 0);
lean_inc(v_a_4411_);
lean_dec_ref_known(v___x_4410_, 1);
v_k_4050_ = v_a_4411_;
v___y_4051_ = v_a_4040_;
v___y_4052_ = v_a_4041_;
v___y_4053_ = v_a_4042_;
v___y_4054_ = v_a_4043_;
v___y_4055_ = v_a_4044_;
v___y_4056_ = v_a_4045_;
goto v___jp_4049_;
}
else
{
lean_dec_ref_known(v_value_4048_, 2);
lean_dec(v_fvarId_4047_);
return v___x_4410_;
}
}
}
case 12:
{
lean_object* v_a_4440_; lean_object* v_args_4441_; lean_object* v___y_4443_; 
v_a_4440_ = lean_ctor_get(v___x_4123_, 0);
lean_inc(v_a_4440_);
lean_dec_ref(v___x_4123_);
v_args_4441_ = lean_ctor_get(v_value_4048_, 2);
if (lean_obj_tag(v_code_4037_) == 0)
{
lean_object* v_decl_4446_; lean_object* v_k_4447_; size_t v___x_4448_; size_t v___x_4449_; uint8_t v___x_4450_; 
v_decl_4446_ = lean_ctor_get(v_code_4037_, 0);
v_k_4447_ = lean_ctor_get(v_code_4037_, 1);
v___x_4448_ = lean_ptr_addr(v_k_4447_);
v___x_4449_ = lean_ptr_addr(v_a_4440_);
v___x_4450_ = lean_usize_dec_eq(v___x_4448_, v___x_4449_);
if (v___x_4450_ == 0)
{
lean_object* v___x_4452_; uint8_t v_isShared_4453_; uint8_t v_isSharedCheck_4457_; 
v_isSharedCheck_4457_ = !lean_is_exclusive(v_code_4037_);
if (v_isSharedCheck_4457_ == 0)
{
lean_object* v_unused_4458_; lean_object* v_unused_4459_; 
v_unused_4458_ = lean_ctor_get(v_code_4037_, 1);
lean_dec(v_unused_4458_);
v_unused_4459_ = lean_ctor_get(v_code_4037_, 0);
lean_dec(v_unused_4459_);
v___x_4452_ = v_code_4037_;
v_isShared_4453_ = v_isSharedCheck_4457_;
goto v_resetjp_4451_;
}
else
{
lean_dec(v_code_4037_);
v___x_4452_ = lean_box(0);
v_isShared_4453_ = v_isSharedCheck_4457_;
goto v_resetjp_4451_;
}
v_resetjp_4451_:
{
lean_object* v___x_4455_; 
if (v_isShared_4453_ == 0)
{
lean_ctor_set(v___x_4452_, 1, v_a_4440_);
lean_ctor_set(v___x_4452_, 0, v_decl_4038_);
v___x_4455_ = v___x_4452_;
goto v_reusejp_4454_;
}
else
{
lean_object* v_reuseFailAlloc_4456_; 
v_reuseFailAlloc_4456_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4456_, 0, v_decl_4038_);
lean_ctor_set(v_reuseFailAlloc_4456_, 1, v_a_4440_);
v___x_4455_ = v_reuseFailAlloc_4456_;
goto v_reusejp_4454_;
}
v_reusejp_4454_:
{
v___y_4443_ = v___x_4455_;
goto v___jp_4442_;
}
}
}
else
{
size_t v___x_4460_; size_t v___x_4461_; uint8_t v___x_4462_; 
v___x_4460_ = lean_ptr_addr(v_decl_4446_);
v___x_4461_ = lean_ptr_addr(v_decl_4038_);
v___x_4462_ = lean_usize_dec_eq(v___x_4460_, v___x_4461_);
if (v___x_4462_ == 0)
{
lean_object* v___x_4464_; uint8_t v_isShared_4465_; uint8_t v_isSharedCheck_4469_; 
v_isSharedCheck_4469_ = !lean_is_exclusive(v_code_4037_);
if (v_isSharedCheck_4469_ == 0)
{
lean_object* v_unused_4470_; lean_object* v_unused_4471_; 
v_unused_4470_ = lean_ctor_get(v_code_4037_, 1);
lean_dec(v_unused_4470_);
v_unused_4471_ = lean_ctor_get(v_code_4037_, 0);
lean_dec(v_unused_4471_);
v___x_4464_ = v_code_4037_;
v_isShared_4465_ = v_isSharedCheck_4469_;
goto v_resetjp_4463_;
}
else
{
lean_dec(v_code_4037_);
v___x_4464_ = lean_box(0);
v_isShared_4465_ = v_isSharedCheck_4469_;
goto v_resetjp_4463_;
}
v_resetjp_4463_:
{
lean_object* v___x_4467_; 
if (v_isShared_4465_ == 0)
{
lean_ctor_set(v___x_4464_, 1, v_a_4440_);
lean_ctor_set(v___x_4464_, 0, v_decl_4038_);
v___x_4467_ = v___x_4464_;
goto v_reusejp_4466_;
}
else
{
lean_object* v_reuseFailAlloc_4468_; 
v_reuseFailAlloc_4468_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4468_, 0, v_decl_4038_);
lean_ctor_set(v_reuseFailAlloc_4468_, 1, v_a_4440_);
v___x_4467_ = v_reuseFailAlloc_4468_;
goto v_reusejp_4466_;
}
v_reusejp_4466_:
{
v___y_4443_ = v___x_4467_;
goto v___jp_4442_;
}
}
}
else
{
lean_dec(v_a_4440_);
lean_dec_ref(v_decl_4038_);
v___y_4443_ = v_code_4037_;
goto v___jp_4442_;
}
}
}
else
{
lean_object* v___x_4472_; lean_object* v___x_4473_; 
lean_dec(v_a_4440_);
lean_dec_ref(v_decl_4038_);
lean_dec_ref(v_code_4037_);
v___x_4472_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2);
v___x_4473_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0(v___x_4472_);
v___y_4443_ = v___x_4473_;
goto v___jp_4442_;
}
v___jp_4442_:
{
lean_object* v___x_4444_; 
v___x_4444_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBeforeConsumeAll(v_args_4441_, v___y_4443_, v_a_4040_, v_a_4041_, v_a_4042_, v_a_4043_, v_a_4044_, v_a_4045_);
if (lean_obj_tag(v___x_4444_) == 0)
{
lean_object* v_a_4445_; 
v_a_4445_ = lean_ctor_get(v___x_4444_, 0);
lean_inc(v_a_4445_);
lean_dec_ref_known(v___x_4444_, 1);
v_k_4050_ = v_a_4445_;
v___y_4051_ = v_a_4040_;
v___y_4052_ = v_a_4041_;
v___y_4053_ = v_a_4042_;
v___y_4054_ = v_a_4043_;
v___y_4055_ = v_a_4044_;
v___y_4056_ = v_a_4045_;
goto v___jp_4049_;
}
else
{
lean_dec_ref_known(v_value_4048_, 3);
lean_dec(v_fvarId_4047_);
return v___x_4444_;
}
}
}
case 14:
{
lean_object* v_a_4474_; lean_object* v_fvarId_4475_; lean_object* v___x_4476_; 
v_a_4474_ = lean_ctor_get(v___x_4123_, 0);
lean_inc(v_a_4474_);
lean_dec_ref(v___x_4123_);
v_fvarId_4475_ = lean_ctor_get(v_value_4048_, 0);
lean_inc(v_fvarId_4475_);
v___x_4476_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecIfNeeded___redArg(v_fvarId_4475_, v_a_4474_, v_a_4040_, v_a_4041_);
if (lean_obj_tag(v_code_4037_) == 0)
{
lean_object* v_a_4477_; lean_object* v_decl_4478_; lean_object* v_k_4479_; size_t v___x_4480_; size_t v___x_4481_; uint8_t v___x_4482_; 
v_a_4477_ = lean_ctor_get(v___x_4476_, 0);
lean_inc(v_a_4477_);
lean_dec_ref(v___x_4476_);
v_decl_4478_ = lean_ctor_get(v_code_4037_, 0);
v_k_4479_ = lean_ctor_get(v_code_4037_, 1);
v___x_4480_ = lean_ptr_addr(v_k_4479_);
v___x_4481_ = lean_ptr_addr(v_a_4477_);
v___x_4482_ = lean_usize_dec_eq(v___x_4480_, v___x_4481_);
if (v___x_4482_ == 0)
{
lean_object* v___x_4484_; uint8_t v_isShared_4485_; uint8_t v_isSharedCheck_4489_; 
v_isSharedCheck_4489_ = !lean_is_exclusive(v_code_4037_);
if (v_isSharedCheck_4489_ == 0)
{
lean_object* v_unused_4490_; lean_object* v_unused_4491_; 
v_unused_4490_ = lean_ctor_get(v_code_4037_, 1);
lean_dec(v_unused_4490_);
v_unused_4491_ = lean_ctor_get(v_code_4037_, 0);
lean_dec(v_unused_4491_);
v___x_4484_ = v_code_4037_;
v_isShared_4485_ = v_isSharedCheck_4489_;
goto v_resetjp_4483_;
}
else
{
lean_dec(v_code_4037_);
v___x_4484_ = lean_box(0);
v_isShared_4485_ = v_isSharedCheck_4489_;
goto v_resetjp_4483_;
}
v_resetjp_4483_:
{
lean_object* v___x_4487_; 
if (v_isShared_4485_ == 0)
{
lean_ctor_set(v___x_4484_, 1, v_a_4477_);
lean_ctor_set(v___x_4484_, 0, v_decl_4038_);
v___x_4487_ = v___x_4484_;
goto v_reusejp_4486_;
}
else
{
lean_object* v_reuseFailAlloc_4488_; 
v_reuseFailAlloc_4488_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4488_, 0, v_decl_4038_);
lean_ctor_set(v_reuseFailAlloc_4488_, 1, v_a_4477_);
v___x_4487_ = v_reuseFailAlloc_4488_;
goto v_reusejp_4486_;
}
v_reusejp_4486_:
{
v_k_4050_ = v___x_4487_;
v___y_4051_ = v_a_4040_;
v___y_4052_ = v_a_4041_;
v___y_4053_ = v_a_4042_;
v___y_4054_ = v_a_4043_;
v___y_4055_ = v_a_4044_;
v___y_4056_ = v_a_4045_;
goto v___jp_4049_;
}
}
}
else
{
size_t v___x_4492_; size_t v___x_4493_; uint8_t v___x_4494_; 
v___x_4492_ = lean_ptr_addr(v_decl_4478_);
v___x_4493_ = lean_ptr_addr(v_decl_4038_);
v___x_4494_ = lean_usize_dec_eq(v___x_4492_, v___x_4493_);
if (v___x_4494_ == 0)
{
lean_object* v___x_4496_; uint8_t v_isShared_4497_; uint8_t v_isSharedCheck_4501_; 
v_isSharedCheck_4501_ = !lean_is_exclusive(v_code_4037_);
if (v_isSharedCheck_4501_ == 0)
{
lean_object* v_unused_4502_; lean_object* v_unused_4503_; 
v_unused_4502_ = lean_ctor_get(v_code_4037_, 1);
lean_dec(v_unused_4502_);
v_unused_4503_ = lean_ctor_get(v_code_4037_, 0);
lean_dec(v_unused_4503_);
v___x_4496_ = v_code_4037_;
v_isShared_4497_ = v_isSharedCheck_4501_;
goto v_resetjp_4495_;
}
else
{
lean_dec(v_code_4037_);
v___x_4496_ = lean_box(0);
v_isShared_4497_ = v_isSharedCheck_4501_;
goto v_resetjp_4495_;
}
v_resetjp_4495_:
{
lean_object* v___x_4499_; 
if (v_isShared_4497_ == 0)
{
lean_ctor_set(v___x_4496_, 1, v_a_4477_);
lean_ctor_set(v___x_4496_, 0, v_decl_4038_);
v___x_4499_ = v___x_4496_;
goto v_reusejp_4498_;
}
else
{
lean_object* v_reuseFailAlloc_4500_; 
v_reuseFailAlloc_4500_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4500_, 0, v_decl_4038_);
lean_ctor_set(v_reuseFailAlloc_4500_, 1, v_a_4477_);
v___x_4499_ = v_reuseFailAlloc_4500_;
goto v_reusejp_4498_;
}
v_reusejp_4498_:
{
v_k_4050_ = v___x_4499_;
v___y_4051_ = v_a_4040_;
v___y_4052_ = v_a_4041_;
v___y_4053_ = v_a_4042_;
v___y_4054_ = v_a_4043_;
v___y_4055_ = v_a_4044_;
v___y_4056_ = v_a_4045_;
goto v___jp_4049_;
}
}
}
else
{
lean_dec(v_a_4477_);
lean_dec_ref(v_decl_4038_);
v_k_4050_ = v_code_4037_;
v___y_4051_ = v_a_4040_;
v___y_4052_ = v_a_4041_;
v___y_4053_ = v_a_4042_;
v___y_4054_ = v_a_4043_;
v___y_4055_ = v_a_4044_;
v___y_4056_ = v_a_4045_;
goto v___jp_4049_;
}
}
}
else
{
lean_object* v___x_4504_; lean_object* v___x_4505_; 
lean_dec_ref(v___x_4476_);
lean_dec_ref(v_decl_4038_);
lean_dec_ref(v_code_4037_);
v___x_4504_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2);
v___x_4505_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0(v___x_4504_);
v_k_4050_ = v___x_4505_;
v___y_4051_ = v_a_4040_;
v___y_4052_ = v_a_4041_;
v___y_4053_ = v_a_4042_;
v___y_4054_ = v_a_4043_;
v___y_4055_ = v_a_4044_;
v___y_4056_ = v_a_4045_;
goto v___jp_4049_;
}
}
case 15:
{
lean_object* v___x_4506_; lean_object* v___x_4507_; 
lean_dec_ref(v___x_4123_);
lean_dec_ref(v_decl_4038_);
lean_dec_ref(v_code_4037_);
v___x_4506_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__13, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__13_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__13);
v___x_4507_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__2(v___x_4506_, v_a_4040_, v_a_4041_, v_a_4042_, v_a_4043_, v_a_4044_, v_a_4045_);
if (lean_obj_tag(v___x_4507_) == 0)
{
lean_object* v_a_4508_; 
v_a_4508_ = lean_ctor_get(v___x_4507_, 0);
lean_inc(v_a_4508_);
lean_dec_ref_known(v___x_4507_, 1);
v_k_4050_ = v_a_4508_;
v___y_4051_ = v_a_4040_;
v___y_4052_ = v_a_4041_;
v___y_4053_ = v_a_4042_;
v___y_4054_ = v_a_4043_;
v___y_4055_ = v_a_4044_;
v___y_4056_ = v_a_4045_;
goto v___jp_4049_;
}
else
{
lean_dec_ref_known(v_value_4048_, 1);
lean_dec(v_fvarId_4047_);
return v___x_4507_;
}
}
default: 
{
if (lean_obj_tag(v_code_4037_) == 0)
{
lean_object* v_a_4509_; lean_object* v_decl_4510_; lean_object* v_k_4511_; size_t v___x_4512_; size_t v___x_4513_; uint8_t v___x_4514_; 
v_a_4509_ = lean_ctor_get(v___x_4123_, 0);
lean_inc(v_a_4509_);
lean_dec_ref(v___x_4123_);
v_decl_4510_ = lean_ctor_get(v_code_4037_, 0);
v_k_4511_ = lean_ctor_get(v_code_4037_, 1);
v___x_4512_ = lean_ptr_addr(v_k_4511_);
v___x_4513_ = lean_ptr_addr(v_a_4509_);
v___x_4514_ = lean_usize_dec_eq(v___x_4512_, v___x_4513_);
if (v___x_4514_ == 0)
{
lean_object* v___x_4516_; uint8_t v_isShared_4517_; uint8_t v_isSharedCheck_4521_; 
v_isSharedCheck_4521_ = !lean_is_exclusive(v_code_4037_);
if (v_isSharedCheck_4521_ == 0)
{
lean_object* v_unused_4522_; lean_object* v_unused_4523_; 
v_unused_4522_ = lean_ctor_get(v_code_4037_, 1);
lean_dec(v_unused_4522_);
v_unused_4523_ = lean_ctor_get(v_code_4037_, 0);
lean_dec(v_unused_4523_);
v___x_4516_ = v_code_4037_;
v_isShared_4517_ = v_isSharedCheck_4521_;
goto v_resetjp_4515_;
}
else
{
lean_dec(v_code_4037_);
v___x_4516_ = lean_box(0);
v_isShared_4517_ = v_isSharedCheck_4521_;
goto v_resetjp_4515_;
}
v_resetjp_4515_:
{
lean_object* v___x_4519_; 
if (v_isShared_4517_ == 0)
{
lean_ctor_set(v___x_4516_, 1, v_a_4509_);
lean_ctor_set(v___x_4516_, 0, v_decl_4038_);
v___x_4519_ = v___x_4516_;
goto v_reusejp_4518_;
}
else
{
lean_object* v_reuseFailAlloc_4520_; 
v_reuseFailAlloc_4520_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4520_, 0, v_decl_4038_);
lean_ctor_set(v_reuseFailAlloc_4520_, 1, v_a_4509_);
v___x_4519_ = v_reuseFailAlloc_4520_;
goto v_reusejp_4518_;
}
v_reusejp_4518_:
{
v_k_4050_ = v___x_4519_;
v___y_4051_ = v_a_4040_;
v___y_4052_ = v_a_4041_;
v___y_4053_ = v_a_4042_;
v___y_4054_ = v_a_4043_;
v___y_4055_ = v_a_4044_;
v___y_4056_ = v_a_4045_;
goto v___jp_4049_;
}
}
}
else
{
size_t v___x_4524_; size_t v___x_4525_; uint8_t v___x_4526_; 
v___x_4524_ = lean_ptr_addr(v_decl_4510_);
v___x_4525_ = lean_ptr_addr(v_decl_4038_);
v___x_4526_ = lean_usize_dec_eq(v___x_4524_, v___x_4525_);
if (v___x_4526_ == 0)
{
lean_object* v___x_4528_; uint8_t v_isShared_4529_; uint8_t v_isSharedCheck_4533_; 
v_isSharedCheck_4533_ = !lean_is_exclusive(v_code_4037_);
if (v_isSharedCheck_4533_ == 0)
{
lean_object* v_unused_4534_; lean_object* v_unused_4535_; 
v_unused_4534_ = lean_ctor_get(v_code_4037_, 1);
lean_dec(v_unused_4534_);
v_unused_4535_ = lean_ctor_get(v_code_4037_, 0);
lean_dec(v_unused_4535_);
v___x_4528_ = v_code_4037_;
v_isShared_4529_ = v_isSharedCheck_4533_;
goto v_resetjp_4527_;
}
else
{
lean_dec(v_code_4037_);
v___x_4528_ = lean_box(0);
v_isShared_4529_ = v_isSharedCheck_4533_;
goto v_resetjp_4527_;
}
v_resetjp_4527_:
{
lean_object* v___x_4531_; 
if (v_isShared_4529_ == 0)
{
lean_ctor_set(v___x_4528_, 1, v_a_4509_);
lean_ctor_set(v___x_4528_, 0, v_decl_4038_);
v___x_4531_ = v___x_4528_;
goto v_reusejp_4530_;
}
else
{
lean_object* v_reuseFailAlloc_4532_; 
v_reuseFailAlloc_4532_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4532_, 0, v_decl_4038_);
lean_ctor_set(v_reuseFailAlloc_4532_, 1, v_a_4509_);
v___x_4531_ = v_reuseFailAlloc_4532_;
goto v_reusejp_4530_;
}
v_reusejp_4530_:
{
v_k_4050_ = v___x_4531_;
v___y_4051_ = v_a_4040_;
v___y_4052_ = v_a_4041_;
v___y_4053_ = v_a_4042_;
v___y_4054_ = v_a_4043_;
v___y_4055_ = v_a_4044_;
v___y_4056_ = v_a_4045_;
goto v___jp_4049_;
}
}
}
else
{
lean_dec(v_a_4509_);
lean_dec_ref(v_decl_4038_);
v_k_4050_ = v_code_4037_;
v___y_4051_ = v_a_4040_;
v___y_4052_ = v_a_4041_;
v___y_4053_ = v_a_4042_;
v___y_4054_ = v_a_4043_;
v___y_4055_ = v_a_4044_;
v___y_4056_ = v_a_4045_;
goto v___jp_4049_;
}
}
}
else
{
lean_object* v___x_4536_; lean_object* v___x_4537_; 
lean_dec_ref(v___x_4123_);
lean_dec_ref(v_decl_4038_);
lean_dec_ref(v_code_4037_);
v___x_4536_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2);
v___x_4537_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0(v___x_4536_);
v_k_4050_ = v___x_4537_;
v___y_4051_ = v_a_4040_;
v___y_4052_ = v_a_4041_;
v___y_4053_ = v_a_4042_;
v___y_4054_ = v_a_4043_;
v___y_4055_ = v_a_4044_;
v___y_4056_ = v_a_4045_;
goto v___jp_4049_;
}
}
}
v___jp_4049_:
{
lean_object* v___x_4057_; 
v___x_4057_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue(v_value_4048_, v___y_4051_, v___y_4052_, v___y_4053_, v___y_4054_, v___y_4055_, v___y_4056_);
if (lean_obj_tag(v___x_4057_) == 0)
{
lean_object* v___x_4059_; uint8_t v_isShared_4060_; uint8_t v_isSharedCheck_4077_; 
v_isSharedCheck_4077_ = !lean_is_exclusive(v___x_4057_);
if (v_isSharedCheck_4077_ == 0)
{
lean_object* v_unused_4078_; 
v_unused_4078_ = lean_ctor_get(v___x_4057_, 0);
lean_dec(v_unused_4078_);
v___x_4059_ = v___x_4057_;
v_isShared_4060_ = v_isSharedCheck_4077_;
goto v_resetjp_4058_;
}
else
{
lean_dec(v___x_4057_);
v___x_4059_ = lean_box(0);
v_isShared_4060_ = v_isSharedCheck_4077_;
goto v_resetjp_4058_;
}
v_resetjp_4058_:
{
lean_object* v___x_4061_; lean_object* v_vars_4062_; lean_object* v_borrows_4063_; lean_object* v___x_4065_; uint8_t v_isShared_4066_; uint8_t v_isSharedCheck_4076_; 
v___x_4061_ = lean_st_ref_take(v___y_4052_);
v_vars_4062_ = lean_ctor_get(v___x_4061_, 0);
v_borrows_4063_ = lean_ctor_get(v___x_4061_, 1);
v_isSharedCheck_4076_ = !lean_is_exclusive(v___x_4061_);
if (v_isSharedCheck_4076_ == 0)
{
v___x_4065_ = v___x_4061_;
v_isShared_4066_ = v_isSharedCheck_4076_;
goto v_resetjp_4064_;
}
else
{
lean_inc(v_borrows_4063_);
lean_inc(v_vars_4062_);
lean_dec(v___x_4061_);
v___x_4065_ = lean_box(0);
v_isShared_4066_ = v_isSharedCheck_4076_;
goto v_resetjp_4064_;
}
v_resetjp_4064_:
{
lean_object* v_vars_4067_; lean_object* v_borrows_4068_; lean_object* v___x_4070_; 
v_vars_4067_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0___redArg(v_vars_4062_, v_fvarId_4047_);
v_borrows_4068_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams_spec__0___redArg(v_borrows_4063_, v_fvarId_4047_);
lean_dec(v_fvarId_4047_);
if (v_isShared_4066_ == 0)
{
lean_ctor_set(v___x_4065_, 1, v_borrows_4068_);
lean_ctor_set(v___x_4065_, 0, v_vars_4067_);
v___x_4070_ = v___x_4065_;
goto v_reusejp_4069_;
}
else
{
lean_object* v_reuseFailAlloc_4075_; 
v_reuseFailAlloc_4075_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4075_, 0, v_vars_4067_);
lean_ctor_set(v_reuseFailAlloc_4075_, 1, v_borrows_4068_);
v___x_4070_ = v_reuseFailAlloc_4075_;
goto v_reusejp_4069_;
}
v_reusejp_4069_:
{
lean_object* v___x_4071_; lean_object* v___x_4073_; 
v___x_4071_ = lean_st_ref_put(v___y_4052_, v___x_4070_);
if (v_isShared_4060_ == 0)
{
lean_ctor_set(v___x_4059_, 0, v_k_4050_);
v___x_4073_ = v___x_4059_;
goto v_reusejp_4072_;
}
else
{
lean_object* v_reuseFailAlloc_4074_; 
v_reuseFailAlloc_4074_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4074_, 0, v_k_4050_);
v___x_4073_ = v_reuseFailAlloc_4074_;
goto v_reusejp_4072_;
}
v_reusejp_4072_:
{
return v___x_4073_;
}
}
}
}
}
else
{
lean_object* v_a_4079_; lean_object* v___x_4081_; uint8_t v_isShared_4082_; uint8_t v_isSharedCheck_4086_; 
lean_dec_ref(v_k_4050_);
lean_dec(v_fvarId_4047_);
v_a_4079_ = lean_ctor_get(v___x_4057_, 0);
v_isSharedCheck_4086_ = !lean_is_exclusive(v___x_4057_);
if (v_isSharedCheck_4086_ == 0)
{
v___x_4081_ = v___x_4057_;
v_isShared_4082_ = v_isSharedCheck_4086_;
goto v_resetjp_4080_;
}
else
{
lean_inc(v_a_4079_);
lean_dec(v___x_4057_);
v___x_4081_ = lean_box(0);
v_isShared_4082_ = v_isSharedCheck_4086_;
goto v_resetjp_4080_;
}
v_resetjp_4080_:
{
lean_object* v___x_4084_; 
if (v_isShared_4082_ == 0)
{
v___x_4084_ = v___x_4081_;
goto v_reusejp_4083_;
}
else
{
lean_object* v_reuseFailAlloc_4085_; 
v_reuseFailAlloc_4085_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4085_, 0, v_a_4079_);
v___x_4084_ = v_reuseFailAlloc_4085_;
goto v_reusejp_4083_;
}
v_reusejp_4083_:
{
return v___x_4084_;
}
}
}
}
v___jp_4087_:
{
if (lean_obj_tag(v_code_4037_) == 0)
{
lean_object* v_decl_4095_; lean_object* v_k_4096_; size_t v___x_4097_; size_t v___x_4098_; uint8_t v___x_4099_; 
v_decl_4095_ = lean_ctor_get(v_code_4037_, 0);
v_k_4096_ = lean_ctor_get(v_code_4037_, 1);
v___x_4097_ = lean_ptr_addr(v_k_4096_);
v___x_4098_ = lean_ptr_addr(v_k_4088_);
v___x_4099_ = lean_usize_dec_eq(v___x_4097_, v___x_4098_);
if (v___x_4099_ == 0)
{
lean_object* v___x_4101_; uint8_t v_isShared_4102_; uint8_t v_isSharedCheck_4106_; 
v_isSharedCheck_4106_ = !lean_is_exclusive(v_code_4037_);
if (v_isSharedCheck_4106_ == 0)
{
lean_object* v_unused_4107_; lean_object* v_unused_4108_; 
v_unused_4107_ = lean_ctor_get(v_code_4037_, 1);
lean_dec(v_unused_4107_);
v_unused_4108_ = lean_ctor_get(v_code_4037_, 0);
lean_dec(v_unused_4108_);
v___x_4101_ = v_code_4037_;
v_isShared_4102_ = v_isSharedCheck_4106_;
goto v_resetjp_4100_;
}
else
{
lean_dec(v_code_4037_);
v___x_4101_ = lean_box(0);
v_isShared_4102_ = v_isSharedCheck_4106_;
goto v_resetjp_4100_;
}
v_resetjp_4100_:
{
lean_object* v___x_4104_; 
if (v_isShared_4102_ == 0)
{
lean_ctor_set(v___x_4101_, 1, v_k_4088_);
lean_ctor_set(v___x_4101_, 0, v_decl_4038_);
v___x_4104_ = v___x_4101_;
goto v_reusejp_4103_;
}
else
{
lean_object* v_reuseFailAlloc_4105_; 
v_reuseFailAlloc_4105_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4105_, 0, v_decl_4038_);
lean_ctor_set(v_reuseFailAlloc_4105_, 1, v_k_4088_);
v___x_4104_ = v_reuseFailAlloc_4105_;
goto v_reusejp_4103_;
}
v_reusejp_4103_:
{
v_k_4050_ = v___x_4104_;
v___y_4051_ = v___y_4089_;
v___y_4052_ = v___y_4090_;
v___y_4053_ = v___y_4091_;
v___y_4054_ = v___y_4092_;
v___y_4055_ = v___y_4093_;
v___y_4056_ = v___y_4094_;
goto v___jp_4049_;
}
}
}
else
{
size_t v___x_4109_; size_t v___x_4110_; uint8_t v___x_4111_; 
v___x_4109_ = lean_ptr_addr(v_decl_4095_);
v___x_4110_ = lean_ptr_addr(v_decl_4038_);
v___x_4111_ = lean_usize_dec_eq(v___x_4109_, v___x_4110_);
if (v___x_4111_ == 0)
{
lean_object* v___x_4113_; uint8_t v_isShared_4114_; uint8_t v_isSharedCheck_4118_; 
v_isSharedCheck_4118_ = !lean_is_exclusive(v_code_4037_);
if (v_isSharedCheck_4118_ == 0)
{
lean_object* v_unused_4119_; lean_object* v_unused_4120_; 
v_unused_4119_ = lean_ctor_get(v_code_4037_, 1);
lean_dec(v_unused_4119_);
v_unused_4120_ = lean_ctor_get(v_code_4037_, 0);
lean_dec(v_unused_4120_);
v___x_4113_ = v_code_4037_;
v_isShared_4114_ = v_isSharedCheck_4118_;
goto v_resetjp_4112_;
}
else
{
lean_dec(v_code_4037_);
v___x_4113_ = lean_box(0);
v_isShared_4114_ = v_isSharedCheck_4118_;
goto v_resetjp_4112_;
}
v_resetjp_4112_:
{
lean_object* v___x_4116_; 
if (v_isShared_4114_ == 0)
{
lean_ctor_set(v___x_4113_, 1, v_k_4088_);
lean_ctor_set(v___x_4113_, 0, v_decl_4038_);
v___x_4116_ = v___x_4113_;
goto v_reusejp_4115_;
}
else
{
lean_object* v_reuseFailAlloc_4117_; 
v_reuseFailAlloc_4117_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4117_, 0, v_decl_4038_);
lean_ctor_set(v_reuseFailAlloc_4117_, 1, v_k_4088_);
v___x_4116_ = v_reuseFailAlloc_4117_;
goto v_reusejp_4115_;
}
v_reusejp_4115_:
{
v_k_4050_ = v___x_4116_;
v___y_4051_ = v___y_4089_;
v___y_4052_ = v___y_4090_;
v___y_4053_ = v___y_4091_;
v___y_4054_ = v___y_4092_;
v___y_4055_ = v___y_4093_;
v___y_4056_ = v___y_4094_;
goto v___jp_4049_;
}
}
}
else
{
lean_dec_ref(v_k_4088_);
lean_dec_ref(v_decl_4038_);
v_k_4050_ = v_code_4037_;
v___y_4051_ = v___y_4089_;
v___y_4052_ = v___y_4090_;
v___y_4053_ = v___y_4091_;
v___y_4054_ = v___y_4092_;
v___y_4055_ = v___y_4093_;
v___y_4056_ = v___y_4094_;
goto v___jp_4049_;
}
}
}
else
{
lean_object* v___x_4121_; lean_object* v___x_4122_; 
lean_dec_ref(v_k_4088_);
lean_dec_ref(v_decl_4038_);
lean_dec_ref(v_code_4037_);
v___x_4121_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__2);
v___x_4122_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__0(v___x_4121_);
v_k_4050_ = v___x_4122_;
v___y_4051_ = v___y_4089_;
v___y_4052_ = v___y_4090_;
v___y_4053_ = v___y_4091_;
v___y_4054_ = v___y_4092_;
v___y_4055_ = v___y_4093_;
v___y_4056_ = v___y_4094_;
goto v___jp_4049_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___boxed(lean_object* v_code_4538_, lean_object* v_decl_4539_, lean_object* v_k_4540_, lean_object* v_a_4541_, lean_object* v_a_4542_, lean_object* v_a_4543_, lean_object* v_a_4544_, lean_object* v_a_4545_, lean_object* v_a_4546_, lean_object* v_a_4547_){
_start:
{
lean_object* v_res_4548_; 
v_res_4548_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc(v_code_4538_, v_decl_4539_, v_k_4540_, v_a_4541_, v_a_4542_, v_a_4543_, v_a_4544_, v_a_4545_, v_a_4546_);
lean_dec(v_a_4546_);
lean_dec_ref(v_a_4545_);
lean_dec(v_a_4544_);
lean_dec_ref(v_a_4543_);
lean_dec(v_a_4542_);
lean_dec_ref(v_a_4541_);
return v_res_4548_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__5___closed__0(void){
_start:
{
lean_object* v___x_4549_; 
v___x_4549_ = l_Lean_Compiler_LCNF_instInhabitedFunDecl_default__1___redArg();
return v___x_4549_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__5(lean_object* v_msg_4550_){
_start:
{
lean_object* v___x_4551_; lean_object* v___x_4552_; 
v___x_4551_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__5___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__5___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__5___closed__0);
v___x_4552_ = lean_panic_fn_borrowed(v___x_4551_, v_msg_4550_);
return v___x_4552_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__1_spec__3___redArg(lean_object* v_a_4553_, lean_object* v_b_4554_, lean_object* v_x_4555_){
_start:
{
if (lean_obj_tag(v_x_4555_) == 0)
{
lean_dec(v_b_4554_);
lean_dec(v_a_4553_);
return v_x_4555_;
}
else
{
lean_object* v_key_4556_; lean_object* v_value_4557_; lean_object* v_tail_4558_; lean_object* v___x_4560_; uint8_t v_isShared_4561_; uint8_t v_isSharedCheck_4570_; 
v_key_4556_ = lean_ctor_get(v_x_4555_, 0);
v_value_4557_ = lean_ctor_get(v_x_4555_, 1);
v_tail_4558_ = lean_ctor_get(v_x_4555_, 2);
v_isSharedCheck_4570_ = !lean_is_exclusive(v_x_4555_);
if (v_isSharedCheck_4570_ == 0)
{
v___x_4560_ = v_x_4555_;
v_isShared_4561_ = v_isSharedCheck_4570_;
goto v_resetjp_4559_;
}
else
{
lean_inc(v_tail_4558_);
lean_inc(v_value_4557_);
lean_inc(v_key_4556_);
lean_dec(v_x_4555_);
v___x_4560_ = lean_box(0);
v_isShared_4561_ = v_isSharedCheck_4570_;
goto v_resetjp_4559_;
}
v_resetjp_4559_:
{
uint8_t v___x_4562_; 
v___x_4562_ = l_Lean_instBEqFVarId_beq(v_key_4556_, v_a_4553_);
if (v___x_4562_ == 0)
{
lean_object* v___x_4563_; lean_object* v___x_4565_; 
v___x_4563_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__1_spec__3___redArg(v_a_4553_, v_b_4554_, v_tail_4558_);
if (v_isShared_4561_ == 0)
{
lean_ctor_set(v___x_4560_, 2, v___x_4563_);
v___x_4565_ = v___x_4560_;
goto v_reusejp_4564_;
}
else
{
lean_object* v_reuseFailAlloc_4566_; 
v_reuseFailAlloc_4566_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4566_, 0, v_key_4556_);
lean_ctor_set(v_reuseFailAlloc_4566_, 1, v_value_4557_);
lean_ctor_set(v_reuseFailAlloc_4566_, 2, v___x_4563_);
v___x_4565_ = v_reuseFailAlloc_4566_;
goto v_reusejp_4564_;
}
v_reusejp_4564_:
{
return v___x_4565_;
}
}
else
{
lean_object* v___x_4568_; 
lean_dec(v_value_4557_);
lean_dec(v_key_4556_);
if (v_isShared_4561_ == 0)
{
lean_ctor_set(v___x_4560_, 1, v_b_4554_);
lean_ctor_set(v___x_4560_, 0, v_a_4553_);
v___x_4568_ = v___x_4560_;
goto v_reusejp_4567_;
}
else
{
lean_object* v_reuseFailAlloc_4569_; 
v_reuseFailAlloc_4569_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4569_, 0, v_a_4553_);
lean_ctor_set(v_reuseFailAlloc_4569_, 1, v_b_4554_);
lean_ctor_set(v_reuseFailAlloc_4569_, 2, v_tail_4558_);
v___x_4568_ = v_reuseFailAlloc_4569_;
goto v_reusejp_4567_;
}
v_reusejp_4567_:
{
return v___x_4568_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__1___redArg(lean_object* v_m_4571_, lean_object* v_a_4572_, lean_object* v_b_4573_){
_start:
{
lean_object* v_size_4574_; lean_object* v_buckets_4575_; lean_object* v___x_4577_; uint8_t v_isShared_4578_; uint8_t v_isSharedCheck_4618_; 
v_size_4574_ = lean_ctor_get(v_m_4571_, 0);
v_buckets_4575_ = lean_ctor_get(v_m_4571_, 1);
v_isSharedCheck_4618_ = !lean_is_exclusive(v_m_4571_);
if (v_isSharedCheck_4618_ == 0)
{
v___x_4577_ = v_m_4571_;
v_isShared_4578_ = v_isSharedCheck_4618_;
goto v_resetjp_4576_;
}
else
{
lean_inc(v_buckets_4575_);
lean_inc(v_size_4574_);
lean_dec(v_m_4571_);
v___x_4577_ = lean_box(0);
v_isShared_4578_ = v_isSharedCheck_4618_;
goto v_resetjp_4576_;
}
v_resetjp_4576_:
{
lean_object* v___x_4579_; uint64_t v___x_4580_; uint64_t v___x_4581_; uint64_t v___x_4582_; uint64_t v_fold_4583_; uint64_t v___x_4584_; uint64_t v___x_4585_; uint64_t v___x_4586_; size_t v___x_4587_; size_t v___x_4588_; size_t v___x_4589_; size_t v___x_4590_; size_t v___x_4591_; lean_object* v_bkt_4592_; uint8_t v___x_4593_; 
v___x_4579_ = lean_array_get_size(v_buckets_4575_);
v___x_4580_ = l_Lean_instHashableFVarId_hash(v_a_4572_);
v___x_4581_ = 32ULL;
v___x_4582_ = lean_uint64_shift_right(v___x_4580_, v___x_4581_);
v_fold_4583_ = lean_uint64_xor(v___x_4580_, v___x_4582_);
v___x_4584_ = 16ULL;
v___x_4585_ = lean_uint64_shift_right(v_fold_4583_, v___x_4584_);
v___x_4586_ = lean_uint64_xor(v_fold_4583_, v___x_4585_);
v___x_4587_ = lean_uint64_to_usize(v___x_4586_);
v___x_4588_ = lean_usize_of_nat(v___x_4579_);
v___x_4589_ = ((size_t)1ULL);
v___x_4590_ = lean_usize_sub(v___x_4588_, v___x_4589_);
v___x_4591_ = lean_usize_land(v___x_4587_, v___x_4590_);
v_bkt_4592_ = lean_array_uget_borrowed(v_buckets_4575_, v___x_4591_);
v___x_4593_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__0___redArg(v_a_4572_, v_bkt_4592_);
if (v___x_4593_ == 0)
{
lean_object* v___x_4594_; lean_object* v_size_x27_4595_; lean_object* v___x_4596_; lean_object* v_buckets_x27_4597_; lean_object* v___x_4598_; lean_object* v___x_4599_; lean_object* v___x_4600_; lean_object* v___x_4601_; lean_object* v___x_4602_; uint8_t v___x_4603_; 
v___x_4594_ = lean_unsigned_to_nat(1u);
v_size_x27_4595_ = lean_nat_add(v_size_4574_, v___x_4594_);
lean_dec(v_size_4574_);
lean_inc(v_bkt_4592_);
v___x_4596_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4596_, 0, v_a_4572_);
lean_ctor_set(v___x_4596_, 1, v_b_4573_);
lean_ctor_set(v___x_4596_, 2, v_bkt_4592_);
v_buckets_x27_4597_ = lean_array_uset(v_buckets_4575_, v___x_4591_, v___x_4596_);
v___x_4598_ = lean_unsigned_to_nat(4u);
v___x_4599_ = lean_nat_mul(v_size_x27_4595_, v___x_4598_);
v___x_4600_ = lean_unsigned_to_nat(3u);
v___x_4601_ = lean_nat_div(v___x_4599_, v___x_4600_);
lean_dec(v___x_4599_);
v___x_4602_ = lean_array_get_size(v_buckets_x27_4597_);
v___x_4603_ = lean_nat_dec_le(v___x_4601_, v___x_4602_);
lean_dec(v___x_4601_);
if (v___x_4603_ == 0)
{
lean_object* v_val_4604_; lean_object* v___x_4606_; 
v_val_4604_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0_spec__1___redArg(v_buckets_x27_4597_);
if (v_isShared_4578_ == 0)
{
lean_ctor_set(v___x_4577_, 1, v_val_4604_);
lean_ctor_set(v___x_4577_, 0, v_size_x27_4595_);
v___x_4606_ = v___x_4577_;
goto v_reusejp_4605_;
}
else
{
lean_object* v_reuseFailAlloc_4607_; 
v_reuseFailAlloc_4607_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4607_, 0, v_size_x27_4595_);
lean_ctor_set(v_reuseFailAlloc_4607_, 1, v_val_4604_);
v___x_4606_ = v_reuseFailAlloc_4607_;
goto v_reusejp_4605_;
}
v_reusejp_4605_:
{
return v___x_4606_;
}
}
else
{
lean_object* v___x_4609_; 
if (v_isShared_4578_ == 0)
{
lean_ctor_set(v___x_4577_, 1, v_buckets_x27_4597_);
lean_ctor_set(v___x_4577_, 0, v_size_x27_4595_);
v___x_4609_ = v___x_4577_;
goto v_reusejp_4608_;
}
else
{
lean_object* v_reuseFailAlloc_4610_; 
v_reuseFailAlloc_4610_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4610_, 0, v_size_x27_4595_);
lean_ctor_set(v_reuseFailAlloc_4610_, 1, v_buckets_x27_4597_);
v___x_4609_ = v_reuseFailAlloc_4610_;
goto v_reusejp_4608_;
}
v_reusejp_4608_:
{
return v___x_4609_;
}
}
}
else
{
lean_object* v___x_4611_; lean_object* v_buckets_x27_4612_; lean_object* v___x_4613_; lean_object* v___x_4614_; lean_object* v___x_4616_; 
lean_inc(v_bkt_4592_);
v___x_4611_ = lean_box(0);
v_buckets_x27_4612_ = lean_array_uset(v_buckets_4575_, v___x_4591_, v___x_4611_);
v___x_4613_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__1_spec__3___redArg(v_a_4572_, v_b_4573_, v_bkt_4592_);
v___x_4614_ = lean_array_uset(v_buckets_x27_4612_, v___x_4591_, v___x_4613_);
if (v_isShared_4578_ == 0)
{
lean_ctor_set(v___x_4577_, 1, v___x_4614_);
v___x_4616_ = v___x_4577_;
goto v_reusejp_4615_;
}
else
{
lean_object* v_reuseFailAlloc_4617_; 
v_reuseFailAlloc_4617_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4617_, 0, v_size_4574_);
lean_ctor_set(v_reuseFailAlloc_4617_, 1, v___x_4614_);
v___x_4616_ = v_reuseFailAlloc_4617_;
goto v_reusejp_4615_;
}
v_reusejp_4615_:
{
return v___x_4616_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__2(lean_object* v_a_4619_, lean_object* v_a_4620_){
_start:
{
if (lean_obj_tag(v_a_4619_) == 0)
{
lean_object* v___x_4621_; 
v___x_4621_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4621_, 0, v_a_4620_);
return v___x_4621_;
}
else
{
lean_object* v_key_4622_; lean_object* v_value_4623_; lean_object* v_tail_4624_; lean_object* v_r_4625_; 
v_key_4622_ = lean_ctor_get(v_a_4619_, 0);
lean_inc(v_key_4622_);
v_value_4623_ = lean_ctor_get(v_a_4619_, 1);
lean_inc(v_value_4623_);
v_tail_4624_ = lean_ctor_get(v_a_4619_, 2);
lean_inc(v_tail_4624_);
lean_dec_ref_known(v_a_4619_, 3);
v_r_4625_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__1___redArg(v_a_4620_, v_key_4622_, v_value_4623_);
v_a_4619_ = v_tail_4624_;
v_a_4620_ = v_r_4625_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__3(lean_object* v_as_4627_, size_t v_sz_4628_, size_t v_i_4629_, lean_object* v_b_4630_){
_start:
{
uint8_t v___x_4631_; 
v___x_4631_ = lean_usize_dec_lt(v_i_4629_, v_sz_4628_);
if (v___x_4631_ == 0)
{
return v_b_4630_;
}
else
{
lean_object* v_a_4632_; lean_object* v___x_4633_; 
v_a_4632_ = lean_array_uget_borrowed(v_as_4627_, v_i_4629_);
lean_inc(v_a_4632_);
v___x_4633_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__2(v_a_4632_, v_b_4630_);
if (lean_obj_tag(v___x_4633_) == 0)
{
lean_object* v_a_4634_; 
v_a_4634_ = lean_ctor_get(v___x_4633_, 0);
lean_inc(v_a_4634_);
lean_dec_ref_known(v___x_4633_, 1);
return v_a_4634_;
}
else
{
lean_object* v_a_4635_; size_t v___x_4636_; size_t v___x_4637_; 
v_a_4635_ = lean_ctor_get(v___x_4633_, 0);
lean_inc(v_a_4635_);
lean_dec_ref_known(v___x_4633_, 1);
v___x_4636_ = ((size_t)1ULL);
v___x_4637_ = lean_usize_add(v_i_4629_, v___x_4636_);
v_i_4629_ = v___x_4637_;
v_b_4630_ = v_a_4635_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__3___boxed(lean_object* v_as_4639_, lean_object* v_sz_4640_, lean_object* v_i_4641_, lean_object* v_b_4642_){
_start:
{
size_t v_sz_boxed_4643_; size_t v_i_boxed_4644_; lean_object* v_res_4645_; 
v_sz_boxed_4643_ = lean_unbox_usize(v_sz_4640_);
lean_dec(v_sz_4640_);
v_i_boxed_4644_ = lean_unbox_usize(v_i_4641_);
lean_dec(v_i_4641_);
v_res_4645_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__3(v_as_4639_, v_sz_boxed_4643_, v_i_boxed_4644_, v_b_4642_);
lean_dec_ref(v_as_4639_);
return v_res_4645_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1(lean_object* v_m_4646_, lean_object* v_l_4647_){
_start:
{
lean_object* v_buckets_4648_; size_t v_sz_4649_; size_t v___x_4650_; lean_object* v___x_4651_; 
v_buckets_4648_ = lean_ctor_get(v_l_4647_, 1);
v_sz_4649_ = lean_array_size(v_buckets_4648_);
v___x_4650_ = ((size_t)0ULL);
v___x_4651_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__3(v_buckets_4648_, v_sz_4649_, v___x_4650_, v_m_4646_);
return v___x_4651_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1___boxed(lean_object* v_m_4652_, lean_object* v_l_4653_){
_start:
{
lean_object* v_res_4654_; 
v_res_4654_ = l_Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1(v_m_4652_, v_l_4653_);
lean_dec_ref(v_l_4653_);
return v_res_4654_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__0(lean_object* v_a_4655_, lean_object* v_a_4656_){
_start:
{
if (lean_obj_tag(v_a_4655_) == 0)
{
lean_object* v___x_4657_; 
v___x_4657_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4657_, 0, v_a_4656_);
return v___x_4657_;
}
else
{
lean_object* v_key_4658_; lean_object* v_value_4659_; lean_object* v_tail_4660_; lean_object* v_r_4661_; 
v_key_4658_ = lean_ctor_get(v_a_4655_, 0);
lean_inc(v_key_4658_);
v_value_4659_ = lean_ctor_get(v_a_4655_, 1);
lean_inc(v_value_4659_);
v_tail_4660_ = lean_ctor_get(v_a_4655_, 2);
lean_inc(v_tail_4660_);
lean_dec_ref_known(v_a_4655_, 3);
v_r_4661_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go_spec__0___redArg(v_a_4656_, v_key_4658_, v_value_4659_);
v_a_4655_ = v_tail_4660_;
v_a_4656_ = v_r_4661_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__2(lean_object* v_as_4663_, size_t v_sz_4664_, size_t v_i_4665_, lean_object* v_b_4666_){
_start:
{
uint8_t v___x_4667_; 
v___x_4667_ = lean_usize_dec_lt(v_i_4665_, v_sz_4664_);
if (v___x_4667_ == 0)
{
return v_b_4666_;
}
else
{
lean_object* v_a_4668_; lean_object* v___x_4669_; 
v_a_4668_ = lean_array_uget_borrowed(v_as_4663_, v_i_4665_);
lean_inc(v_a_4668_);
v___x_4669_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__0(v_a_4668_, v_b_4666_);
if (lean_obj_tag(v___x_4669_) == 0)
{
lean_object* v_a_4670_; 
v_a_4670_ = lean_ctor_get(v___x_4669_, 0);
lean_inc(v_a_4670_);
lean_dec_ref_known(v___x_4669_, 1);
return v_a_4670_;
}
else
{
lean_object* v_a_4671_; size_t v___x_4672_; size_t v___x_4673_; 
v_a_4671_ = lean_ctor_get(v___x_4669_, 0);
lean_inc(v_a_4671_);
lean_dec_ref_known(v___x_4669_, 1);
v___x_4672_ = ((size_t)1ULL);
v___x_4673_ = lean_usize_add(v_i_4665_, v___x_4672_);
v_i_4665_ = v___x_4673_;
v_b_4666_ = v_a_4671_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__2___boxed(lean_object* v_as_4675_, lean_object* v_sz_4676_, lean_object* v_i_4677_, lean_object* v_b_4678_){
_start:
{
size_t v_sz_boxed_4679_; size_t v_i_boxed_4680_; lean_object* v_res_4681_; 
v_sz_boxed_4679_ = lean_unbox_usize(v_sz_4676_);
lean_dec(v_sz_4676_);
v_i_boxed_4680_ = lean_unbox_usize(v_i_4677_);
lean_dec(v_i_4677_);
v_res_4681_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__2(v_as_4675_, v_sz_boxed_4679_, v_i_boxed_4680_, v_b_4678_);
lean_dec_ref(v_as_4675_);
return v_res_4681_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__8(lean_object* v_as_4682_, size_t v_i_4683_, size_t v_stop_4684_, lean_object* v_b_4685_){
_start:
{
lean_object* v___y_4687_; lean_object* v___y_4688_; uint8_t v___x_4693_; 
v___x_4693_ = lean_usize_dec_eq(v_i_4683_, v_stop_4684_);
if (v___x_4693_ == 0)
{
lean_object* v___x_4694_; lean_object* v_snd_4695_; lean_object* v_vars_4696_; lean_object* v_borrows_4697_; lean_object* v_vars_4698_; lean_object* v_borrows_4699_; lean_object* v___y_4701_; lean_object* v_size_4710_; lean_object* v_buckets_4711_; lean_object* v_size_4712_; uint8_t v___x_4713_; 
v___x_4694_ = lean_array_uget_borrowed(v_as_4682_, v_i_4683_);
v_snd_4695_ = lean_ctor_get(v___x_4694_, 1);
v_vars_4696_ = lean_ctor_get(v_b_4685_, 0);
lean_inc_ref(v_vars_4696_);
v_borrows_4697_ = lean_ctor_get(v_b_4685_, 1);
lean_inc_ref(v_borrows_4697_);
lean_dec_ref(v_b_4685_);
v_vars_4698_ = lean_ctor_get(v_snd_4695_, 0);
v_borrows_4699_ = lean_ctor_get(v_snd_4695_, 1);
v_size_4710_ = lean_ctor_get(v_vars_4696_, 0);
v_buckets_4711_ = lean_ctor_get(v_vars_4696_, 1);
v_size_4712_ = lean_ctor_get(v_vars_4698_, 0);
v___x_4713_ = lean_nat_dec_le(v_size_4710_, v_size_4712_);
if (v___x_4713_ == 0)
{
lean_object* v___x_4714_; 
v___x_4714_ = l_Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1(v_vars_4696_, v_vars_4698_);
v___y_4701_ = v___x_4714_;
goto v___jp_4700_;
}
else
{
size_t v_sz_4715_; size_t v___x_4716_; lean_object* v___x_4717_; 
lean_inc_ref(v_buckets_4711_);
lean_dec_ref(v_vars_4696_);
v_sz_4715_ = lean_array_size(v_buckets_4711_);
v___x_4716_ = ((size_t)0ULL);
lean_inc_ref(v_vars_4698_);
v___x_4717_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__2(v_buckets_4711_, v_sz_4715_, v___x_4716_, v_vars_4698_);
lean_dec_ref(v_buckets_4711_);
v___y_4701_ = v___x_4717_;
goto v___jp_4700_;
}
v___jp_4700_:
{
lean_object* v_size_4702_; lean_object* v_buckets_4703_; lean_object* v_size_4704_; uint8_t v___x_4705_; 
v_size_4702_ = lean_ctor_get(v_borrows_4697_, 0);
v_buckets_4703_ = lean_ctor_get(v_borrows_4697_, 1);
v_size_4704_ = lean_ctor_get(v_borrows_4699_, 0);
v___x_4705_ = lean_nat_dec_le(v_size_4702_, v_size_4704_);
if (v___x_4705_ == 0)
{
lean_object* v___x_4706_; 
v___x_4706_ = l_Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1(v_borrows_4697_, v_borrows_4699_);
v___y_4687_ = v___y_4701_;
v___y_4688_ = v___x_4706_;
goto v___jp_4686_;
}
else
{
size_t v_sz_4707_; size_t v___x_4708_; lean_object* v___x_4709_; 
lean_inc_ref(v_buckets_4703_);
lean_dec_ref(v_borrows_4697_);
v_sz_4707_ = lean_array_size(v_buckets_4703_);
v___x_4708_ = ((size_t)0ULL);
lean_inc_ref(v_borrows_4699_);
v___x_4709_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__2(v_buckets_4703_, v_sz_4707_, v___x_4708_, v_borrows_4699_);
lean_dec_ref(v_buckets_4703_);
v___y_4687_ = v___y_4701_;
v___y_4688_ = v___x_4709_;
goto v___jp_4686_;
}
}
}
else
{
return v_b_4685_;
}
v___jp_4686_:
{
lean_object* v___x_4689_; size_t v___x_4690_; size_t v___x_4691_; 
v___x_4689_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4689_, 0, v___y_4687_);
lean_ctor_set(v___x_4689_, 1, v___y_4688_);
v___x_4690_ = ((size_t)1ULL);
v___x_4691_ = lean_usize_add(v_i_4683_, v___x_4690_);
v_i_4683_ = v___x_4691_;
v_b_4685_ = v___x_4689_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__8___boxed(lean_object* v_as_4718_, lean_object* v_i_4719_, lean_object* v_stop_4720_, lean_object* v_b_4721_){
_start:
{
size_t v_i_boxed_4722_; size_t v_stop_boxed_4723_; lean_object* v_res_4724_; 
v_i_boxed_4722_ = lean_unbox_usize(v_i_4719_);
lean_dec(v_i_4719_);
v_stop_boxed_4723_ = lean_unbox_usize(v_stop_4720_);
lean_dec(v_stop_4720_);
v_res_4724_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__8(v_as_4718_, v_i_boxed_4722_, v_stop_boxed_4723_, v_b_4721_);
lean_dec_ref(v_as_4718_);
return v_res_4724_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__3(lean_object* v_as_4725_, size_t v_i_4726_, size_t v_stop_4727_, lean_object* v_b_4728_){
_start:
{
lean_object* v___y_4730_; uint8_t v___x_4734_; 
v___x_4734_ = lean_usize_dec_eq(v_i_4726_, v_stop_4727_);
if (v___x_4734_ == 0)
{
lean_object* v_resetTargets_4735_; lean_object* v_unconditionalBorrows_4736_; lean_object* v_derivedValMap_4737_; lean_object* v_varMap_4738_; lean_object* v_jpLiveVarMap_4739_; lean_object* v_idx_4740_; lean_object* v___x_4742_; uint8_t v_isShared_4743_; uint8_t v_isSharedCheck_4761_; 
v_resetTargets_4735_ = lean_ctor_get(v_b_4728_, 0);
v_unconditionalBorrows_4736_ = lean_ctor_get(v_b_4728_, 1);
v_derivedValMap_4737_ = lean_ctor_get(v_b_4728_, 2);
v_varMap_4738_ = lean_ctor_get(v_b_4728_, 3);
v_jpLiveVarMap_4739_ = lean_ctor_get(v_b_4728_, 4);
v_idx_4740_ = lean_ctor_get(v_b_4728_, 5);
v_isSharedCheck_4761_ = !lean_is_exclusive(v_b_4728_);
if (v_isSharedCheck_4761_ == 0)
{
v___x_4742_ = v_b_4728_;
v_isShared_4743_ = v_isSharedCheck_4761_;
goto v_resetjp_4741_;
}
else
{
lean_inc(v_idx_4740_);
lean_inc(v_jpLiveVarMap_4739_);
lean_inc(v_varMap_4738_);
lean_inc(v_derivedValMap_4737_);
lean_inc(v_unconditionalBorrows_4736_);
lean_inc(v_resetTargets_4735_);
lean_dec(v_b_4728_);
v___x_4742_ = lean_box(0);
v_isShared_4743_ = v_isSharedCheck_4761_;
goto v_resetjp_4741_;
}
v_resetjp_4741_:
{
lean_object* v___x_4744_; lean_object* v_fvarId_4745_; lean_object* v_type_4746_; uint8_t v_borrow_4747_; uint8_t v___x_4748_; uint8_t v___x_4749_; lean_object* v___x_4750_; lean_object* v___x_4751_; lean_object* v_varMap_4752_; lean_object* v___x_4753_; lean_object* v___x_4754_; lean_object* v_ctx_4756_; 
v___x_4744_ = lean_array_uget_borrowed(v_as_4725_, v_i_4726_);
v_fvarId_4745_ = lean_ctor_get(v___x_4744_, 0);
v_type_4746_ = lean_ctor_get(v___x_4744_, 2);
v_borrow_4747_ = lean_ctor_get_uint8(v___x_4744_, sizeof(void*)*3);
v___x_4748_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isPossibleRef(v_type_4746_);
v___x_4749_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isDefiniteRef(v_type_4746_);
v___x_4750_ = lean_box(0);
lean_inc(v_idx_4740_);
v___x_4751_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v___x_4751_, 0, v_idx_4740_);
lean_ctor_set(v___x_4751_, 1, v___x_4750_);
lean_ctor_set_uint8(v___x_4751_, sizeof(void*)*2, v___x_4748_);
lean_ctor_set_uint8(v___x_4751_, sizeof(void*)*2 + 1, v___x_4749_);
lean_ctor_set_uint8(v___x_4751_, sizeof(void*)*2 + 2, v___x_4734_);
lean_inc(v_fvarId_4745_);
v_varMap_4752_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_fvarId_4745_, v___x_4751_, v_varMap_4738_);
v___x_4753_ = lean_unsigned_to_nat(1u);
v___x_4754_ = lean_nat_add(v_idx_4740_, v___x_4753_);
lean_dec(v_idx_4740_);
if (v_isShared_4743_ == 0)
{
lean_ctor_set(v___x_4742_, 5, v___x_4754_);
lean_ctor_set(v___x_4742_, 3, v_varMap_4752_);
v_ctx_4756_ = v___x_4742_;
goto v_reusejp_4755_;
}
else
{
lean_object* v_reuseFailAlloc_4760_; 
v_reuseFailAlloc_4760_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_4760_, 0, v_resetTargets_4735_);
lean_ctor_set(v_reuseFailAlloc_4760_, 1, v_unconditionalBorrows_4736_);
lean_ctor_set(v_reuseFailAlloc_4760_, 2, v_derivedValMap_4737_);
lean_ctor_set(v_reuseFailAlloc_4760_, 3, v_varMap_4752_);
lean_ctor_set(v_reuseFailAlloc_4760_, 4, v_jpLiveVarMap_4739_);
lean_ctor_set(v_reuseFailAlloc_4760_, 5, v___x_4754_);
v_ctx_4756_ = v_reuseFailAlloc_4760_;
goto v_reusejp_4755_;
}
v_reusejp_4755_:
{
lean_object* v___x_4757_; lean_object* v_ctx_4758_; 
v___x_4757_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue___closed__0));
lean_inc(v_fvarId_4745_);
v_ctx_4758_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue(v_ctx_4756_, v___x_4757_, v_fvarId_4745_);
if (v_borrow_4747_ == 0)
{
v___y_4730_ = v_ctx_4758_;
goto v___jp_4729_;
}
else
{
if (v___x_4748_ == 0)
{
v___y_4730_ = v_ctx_4758_;
goto v___jp_4729_;
}
else
{
lean_object* v___x_4759_; 
lean_inc(v_fvarId_4745_);
v___x_4759_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addUnconditionalBorrow(v_ctx_4758_, v_fvarId_4745_);
v___y_4730_ = v___x_4759_;
goto v___jp_4729_;
}
}
}
}
}
else
{
return v_b_4728_;
}
v___jp_4729_:
{
size_t v___x_4731_; size_t v___x_4732_; 
v___x_4731_ = ((size_t)1ULL);
v___x_4732_ = lean_usize_add(v_i_4726_, v___x_4731_);
v_i_4726_ = v___x_4732_;
v_b_4728_ = v___y_4730_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__3___boxed(lean_object* v_as_4762_, lean_object* v_i_4763_, lean_object* v_stop_4764_, lean_object* v_b_4765_){
_start:
{
size_t v_i_boxed_4766_; size_t v_stop_boxed_4767_; lean_object* v_res_4768_; 
v_i_boxed_4766_ = lean_unbox_usize(v_i_4763_);
lean_dec(v_i_4763_);
v_stop_boxed_4767_ = lean_unbox_usize(v_stop_4764_);
lean_dec(v_stop_4764_);
v_res_4768_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__3(v_as_4762_, v_i_boxed_4766_, v_stop_boxed_4767_, v_b_4765_);
lean_dec_ref(v_as_4762_);
return v_res_4768_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__4_spec__7(lean_object* v_msg_4769_){
_start:
{
lean_object* v___x_4770_; lean_object* v___x_4771_; 
v___x_4770_ = l_Lean_Compiler_LCNF_instInhabitedLiveVars_default;
v___x_4771_ = lean_panic_fn_borrowed(v___x_4770_, v_msg_4769_);
return v___x_4771_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__4(lean_object* v_t_4772_, lean_object* v_k_4773_){
_start:
{
if (lean_obj_tag(v_t_4772_) == 0)
{
lean_object* v_k_4774_; lean_object* v_v_4775_; lean_object* v_l_4776_; lean_object* v_r_4777_; uint8_t v___x_4778_; 
v_k_4774_ = lean_ctor_get(v_t_4772_, 1);
v_v_4775_ = lean_ctor_get(v_t_4772_, 2);
v_l_4776_ = lean_ctor_get(v_t_4772_, 3);
v_r_4777_ = lean_ctor_get(v_t_4772_, 4);
v___x_4778_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_4773_, v_k_4774_);
switch(v___x_4778_)
{
case 0:
{
v_t_4772_ = v_l_4776_;
goto _start;
}
case 1:
{
lean_inc(v_v_4775_);
return v_v_4775_;
}
default: 
{
v_t_4772_ = v_r_4777_;
goto _start;
}
}
}
else
{
lean_object* v___x_4781_; lean_object* v___x_4782_; 
v___x_4781_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__3, &l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDescendants___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs_spec__1_spec__1_spec__2___closed__3);
v___x_4782_ = l_panic___at___00Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__4_spec__7(v___x_4781_);
return v___x_4782_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__4___boxed(lean_object* v_t_4783_, lean_object* v_k_4784_){
_start:
{
lean_object* v_res_4785_; 
v_res_4785_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__4(v_t_4783_, v_k_4784_);
lean_dec(v_k_4784_);
lean_dec(v_t_4783_);
return v_res_4785_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__7(lean_object* v_discr_4786_, size_t v_sz_4787_, size_t v_i_4788_, lean_object* v_bs_4789_, lean_object* v___y_4790_, lean_object* v___y_4791_, lean_object* v___y_4792_, lean_object* v___y_4793_, lean_object* v___y_4794_, lean_object* v___y_4795_){
_start:
{
uint8_t v___x_4797_; 
v___x_4797_ = lean_usize_dec_lt(v_i_4788_, v_sz_4787_);
if (v___x_4797_ == 0)
{
lean_object* v___x_4798_; 
lean_dec(v_discr_4786_);
v___x_4798_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4798_, 0, v_bs_4789_);
return v___x_4798_;
}
else
{
lean_object* v_v_4799_; lean_object* v_fst_4800_; lean_object* v_snd_4801_; lean_object* v___x_4802_; lean_object* v_bs_x27_4803_; lean_object* v_a_4805_; 
v_v_4799_ = lean_array_uget_borrowed(v_bs_4789_, v_i_4788_);
v_fst_4800_ = lean_ctor_get(v_v_4799_, 0);
lean_inc(v_fst_4800_);
v_snd_4801_ = lean_ctor_get(v_v_4799_, 1);
lean_inc(v_snd_4801_);
v___x_4802_ = lean_unsigned_to_nat(0u);
v_bs_x27_4803_ = lean_array_uset(v_bs_4789_, v_i_4788_, v___x_4802_);
if (lean_obj_tag(v_fst_4800_) == 1)
{
lean_object* v_info_4810_; lean_object* v_code_4811_; lean_object* v_resetTargets_4812_; lean_object* v_unconditionalBorrows_4813_; lean_object* v_derivedValMap_4814_; lean_object* v_varMap_4815_; lean_object* v_jpLiveVarMap_4816_; lean_object* v_idx_4817_; lean_object* v___y_4819_; lean_object* v___x_4834_; 
v_info_4810_ = lean_ctor_get(v_fst_4800_, 0);
v_code_4811_ = lean_ctor_get(v_fst_4800_, 1);
v_resetTargets_4812_ = lean_ctor_get(v___y_4790_, 0);
v_unconditionalBorrows_4813_ = lean_ctor_get(v___y_4790_, 1);
v_derivedValMap_4814_ = lean_ctor_get(v___y_4790_, 2);
v_varMap_4815_ = lean_ctor_get(v___y_4790_, 3);
v_jpLiveVarMap_4816_ = lean_ctor_get(v___y_4790_, 4);
v_idx_4817_ = lean_ctor_get(v___y_4790_, 5);
v___x_4834_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__0___redArg(v_varMap_4815_, v_discr_4786_);
if (lean_obj_tag(v___x_4834_) == 0)
{
lean_inc(v_varMap_4815_);
v___y_4819_ = v_varMap_4815_;
goto v___jp_4818_;
}
else
{
lean_object* v_val_4835_; lean_object* v___x_4837_; uint8_t v_isShared_4838_; uint8_t v_isSharedCheck_4856_; 
v_val_4835_ = lean_ctor_get(v___x_4834_, 0);
v_isSharedCheck_4856_ = !lean_is_exclusive(v___x_4834_);
if (v_isSharedCheck_4856_ == 0)
{
v___x_4837_ = v___x_4834_;
v_isShared_4838_ = v_isSharedCheck_4856_;
goto v_resetjp_4836_;
}
else
{
lean_inc(v_val_4835_);
lean_dec(v___x_4834_);
v___x_4837_ = lean_box(0);
v_isShared_4838_ = v_isSharedCheck_4856_;
goto v_resetjp_4836_;
}
v_resetjp_4836_:
{
uint8_t v_persistent_4839_; lean_object* v___x_4841_; uint8_t v_isShared_4842_; uint8_t v_isSharedCheck_4853_; 
v_persistent_4839_ = lean_ctor_get_uint8(v_val_4835_, sizeof(void*)*2 + 2);
v_isSharedCheck_4853_ = !lean_is_exclusive(v_val_4835_);
if (v_isSharedCheck_4853_ == 0)
{
lean_object* v_unused_4854_; lean_object* v_unused_4855_; 
v_unused_4854_ = lean_ctor_get(v_val_4835_, 1);
lean_dec(v_unused_4854_);
v_unused_4855_ = lean_ctor_get(v_val_4835_, 0);
lean_dec(v_unused_4855_);
v___x_4841_ = v_val_4835_;
v_isShared_4842_ = v_isSharedCheck_4853_;
goto v_resetjp_4840_;
}
else
{
lean_dec(v_val_4835_);
v___x_4841_ = lean_box(0);
v_isShared_4842_ = v_isSharedCheck_4853_;
goto v_resetjp_4840_;
}
v_resetjp_4840_:
{
uint8_t v___x_4843_; lean_object* v___x_4844_; lean_object* v___x_4845_; lean_object* v___x_4847_; 
v___x_4843_ = l_Lean_Compiler_LCNF_CtorInfo_isRef(v_info_4810_);
v___x_4844_ = lean_unsigned_to_nat(1u);
v___x_4845_ = lean_nat_add(v_idx_4817_, v___x_4844_);
lean_inc_ref(v_info_4810_);
if (v_isShared_4838_ == 0)
{
lean_ctor_set(v___x_4837_, 0, v_info_4810_);
v___x_4847_ = v___x_4837_;
goto v_reusejp_4846_;
}
else
{
lean_object* v_reuseFailAlloc_4852_; 
v_reuseFailAlloc_4852_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4852_, 0, v_info_4810_);
v___x_4847_ = v_reuseFailAlloc_4852_;
goto v_reusejp_4846_;
}
v_reusejp_4846_:
{
lean_object* v___x_4849_; 
if (v_isShared_4842_ == 0)
{
lean_ctor_set(v___x_4841_, 1, v___x_4847_);
lean_ctor_set(v___x_4841_, 0, v___x_4845_);
v___x_4849_ = v___x_4841_;
goto v_reusejp_4848_;
}
else
{
lean_object* v_reuseFailAlloc_4851_; 
v_reuseFailAlloc_4851_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v_reuseFailAlloc_4851_, 0, v___x_4845_);
lean_ctor_set(v_reuseFailAlloc_4851_, 1, v___x_4847_);
lean_ctor_set_uint8(v_reuseFailAlloc_4851_, sizeof(void*)*2 + 2, v_persistent_4839_);
v___x_4849_ = v_reuseFailAlloc_4851_;
goto v_reusejp_4848_;
}
v_reusejp_4848_:
{
lean_object* v___x_4850_; 
lean_ctor_set_uint8(v___x_4849_, sizeof(void*)*2, v___x_4843_);
lean_ctor_set_uint8(v___x_4849_, sizeof(void*)*2 + 1, v___x_4843_);
lean_inc(v_varMap_4815_);
lean_inc(v_discr_4786_);
v___x_4850_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_discr_4786_, v___x_4849_, v_varMap_4815_);
v___y_4819_ = v___x_4850_;
goto v___jp_4818_;
}
}
}
}
}
v___jp_4818_:
{
lean_object* v___x_4820_; lean_object* v___x_4821_; lean_object* v___x_4822_; lean_object* v___x_4823_; 
v___x_4820_ = lean_unsigned_to_nat(1u);
v___x_4821_ = lean_nat_add(v_idx_4817_, v___x_4820_);
lean_inc(v_jpLiveVarMap_4816_);
lean_inc(v_derivedValMap_4814_);
lean_inc(v_unconditionalBorrows_4813_);
lean_inc_ref(v_resetTargets_4812_);
v___x_4822_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_4822_, 0, v_resetTargets_4812_);
lean_ctor_set(v___x_4822_, 1, v_unconditionalBorrows_4813_);
lean_ctor_set(v___x_4822_, 2, v_derivedValMap_4814_);
lean_ctor_set(v___x_4822_, 3, v___y_4819_);
lean_ctor_set(v___x_4822_, 4, v_jpLiveVarMap_4816_);
lean_ctor_set(v___x_4822_, 5, v___x_4821_);
lean_inc_ref(v_code_4811_);
v___x_4823_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt(v_snd_4801_, v_code_4811_, v___x_4822_, v___y_4791_, v___y_4792_, v___y_4793_, v___y_4794_, v___y_4795_);
lean_dec_ref_known(v___x_4822_, 6);
lean_dec(v_snd_4801_);
if (lean_obj_tag(v___x_4823_) == 0)
{
lean_object* v_a_4824_; lean_object* v___x_4825_; 
v_a_4824_ = lean_ctor_get(v___x_4823_, 0);
lean_inc(v_a_4824_);
lean_dec_ref_known(v___x_4823_, 1);
v___x_4825_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_fst_4800_, v_a_4824_);
v_a_4805_ = v___x_4825_;
goto v___jp_4804_;
}
else
{
lean_object* v_a_4826_; lean_object* v___x_4828_; uint8_t v_isShared_4829_; uint8_t v_isSharedCheck_4833_; 
lean_dec_ref_known(v_fst_4800_, 2);
lean_dec_ref(v_bs_x27_4803_);
lean_dec(v_discr_4786_);
v_a_4826_ = lean_ctor_get(v___x_4823_, 0);
v_isSharedCheck_4833_ = !lean_is_exclusive(v___x_4823_);
if (v_isSharedCheck_4833_ == 0)
{
v___x_4828_ = v___x_4823_;
v_isShared_4829_ = v_isSharedCheck_4833_;
goto v_resetjp_4827_;
}
else
{
lean_inc(v_a_4826_);
lean_dec(v___x_4823_);
v___x_4828_ = lean_box(0);
v_isShared_4829_ = v_isSharedCheck_4833_;
goto v_resetjp_4827_;
}
v_resetjp_4827_:
{
lean_object* v___x_4831_; 
if (v_isShared_4829_ == 0)
{
v___x_4831_ = v___x_4828_;
goto v_reusejp_4830_;
}
else
{
lean_object* v_reuseFailAlloc_4832_; 
v_reuseFailAlloc_4832_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4832_, 0, v_a_4826_);
v___x_4831_ = v_reuseFailAlloc_4832_;
goto v_reusejp_4830_;
}
v_reusejp_4830_:
{
return v___x_4831_;
}
}
}
}
}
else
{
lean_object* v_code_4857_; lean_object* v___x_4858_; 
v_code_4857_ = lean_ctor_get(v_fst_4800_, 0);
lean_inc_ref(v_code_4857_);
v___x_4858_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addPrologForAlt(v_snd_4801_, v_code_4857_, v___y_4790_, v___y_4791_, v___y_4792_, v___y_4793_, v___y_4794_, v___y_4795_);
lean_dec(v_snd_4801_);
if (lean_obj_tag(v___x_4858_) == 0)
{
lean_object* v_a_4859_; lean_object* v___x_4860_; 
v_a_4859_ = lean_ctor_get(v___x_4858_, 0);
lean_inc(v_a_4859_);
lean_dec_ref_known(v___x_4858_, 1);
v___x_4860_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_fst_4800_, v_a_4859_);
v_a_4805_ = v___x_4860_;
goto v___jp_4804_;
}
else
{
lean_object* v_a_4861_; lean_object* v___x_4863_; uint8_t v_isShared_4864_; uint8_t v_isSharedCheck_4868_; 
lean_dec_ref_known(v_fst_4800_, 1);
lean_dec_ref(v_bs_x27_4803_);
lean_dec(v_discr_4786_);
v_a_4861_ = lean_ctor_get(v___x_4858_, 0);
v_isSharedCheck_4868_ = !lean_is_exclusive(v___x_4858_);
if (v_isSharedCheck_4868_ == 0)
{
v___x_4863_ = v___x_4858_;
v_isShared_4864_ = v_isSharedCheck_4868_;
goto v_resetjp_4862_;
}
else
{
lean_inc(v_a_4861_);
lean_dec(v___x_4858_);
v___x_4863_ = lean_box(0);
v_isShared_4864_ = v_isSharedCheck_4868_;
goto v_resetjp_4862_;
}
v_resetjp_4862_:
{
lean_object* v___x_4866_; 
if (v_isShared_4864_ == 0)
{
v___x_4866_ = v___x_4863_;
goto v_reusejp_4865_;
}
else
{
lean_object* v_reuseFailAlloc_4867_; 
v_reuseFailAlloc_4867_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4867_, 0, v_a_4861_);
v___x_4866_ = v_reuseFailAlloc_4867_;
goto v_reusejp_4865_;
}
v_reusejp_4865_:
{
return v___x_4866_;
}
}
}
}
v___jp_4804_:
{
size_t v___x_4806_; size_t v___x_4807_; lean_object* v___x_4808_; 
v___x_4806_ = ((size_t)1ULL);
v___x_4807_ = lean_usize_add(v_i_4788_, v___x_4806_);
v___x_4808_ = lean_array_uset(v_bs_x27_4803_, v_i_4788_, v_a_4805_);
v_i_4788_ = v___x_4807_;
v_bs_4789_ = v___x_4808_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__7___boxed(lean_object* v_discr_4869_, lean_object* v_sz_4870_, lean_object* v_i_4871_, lean_object* v_bs_4872_, lean_object* v___y_4873_, lean_object* v___y_4874_, lean_object* v___y_4875_, lean_object* v___y_4876_, lean_object* v___y_4877_, lean_object* v___y_4878_, lean_object* v___y_4879_){
_start:
{
size_t v_sz_boxed_4880_; size_t v_i_boxed_4881_; lean_object* v_res_4882_; 
v_sz_boxed_4880_ = lean_unbox_usize(v_sz_4870_);
lean_dec(v_sz_4870_);
v_i_boxed_4881_ = lean_unbox_usize(v_i_4871_);
lean_dec(v_i_4871_);
v_res_4882_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__7(v_discr_4869_, v_sz_boxed_4880_, v_i_boxed_4881_, v_bs_4872_, v___y_4873_, v___y_4874_, v___y_4875_, v___y_4876_, v___y_4877_, v___y_4878_);
lean_dec(v___y_4878_);
lean_dec_ref(v___y_4877_);
lean_dec(v___y_4876_);
lean_dec_ref(v___y_4875_);
lean_dec(v___y_4874_);
lean_dec_ref(v___y_4873_);
return v_res_4882_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc___closed__1(void){
_start:
{
lean_object* v___x_4884_; lean_object* v___x_4885_; lean_object* v___x_4886_; lean_object* v___x_4887_; lean_object* v___x_4888_; lean_object* v___x_4889_; 
v___x_4884_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go___closed__2));
v___x_4885_ = lean_unsigned_to_nat(59u);
v___x_4886_ = lean_unsigned_to_nat(655u);
v___x_4887_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc___closed__0));
v___x_4888_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets_go___closed__0));
v___x_4889_ = l_mkPanicMessageWithDecl(v___x_4888_, v___x_4887_, v___x_4886_, v___x_4885_, v___x_4884_);
return v___x_4889_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(lean_object* v_code_4890_, lean_object* v_a_4891_, lean_object* v_a_4892_, lean_object* v_a_4893_, lean_object* v_a_4894_, lean_object* v_a_4895_, lean_object* v_a_4896_){
_start:
{
switch(lean_obj_tag(v_code_4890_))
{
case 0:
{
lean_object* v_decl_4898_; lean_object* v_k_4899_; lean_object* v_fvarId_4900_; lean_object* v_type_4901_; lean_object* v_value_4902_; lean_object* v___y_4904_; 
v_decl_4898_ = lean_ctor_get(v_code_4890_, 0);
lean_inc_ref(v_decl_4898_);
v_k_4899_ = lean_ctor_get(v_code_4890_, 1);
v_fvarId_4900_ = lean_ctor_get(v_decl_4898_, 0);
v_type_4901_ = lean_ctor_get(v_decl_4898_, 2);
v_value_4902_ = lean_ctor_get(v_decl_4898_, 3);
if (lean_obj_tag(v_value_4902_) == 5)
{
lean_object* v_i_4923_; lean_object* v___x_4924_; 
v_i_4923_ = lean_ctor_get(v_value_4902_, 0);
lean_inc_ref(v_i_4923_);
v___x_4924_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4924_, 0, v_i_4923_);
v___y_4904_ = v___x_4924_;
goto v___jp_4903_;
}
else
{
lean_object* v___x_4925_; 
v___x_4925_ = lean_box(0);
v___y_4904_ = v___x_4925_;
goto v___jp_4903_;
}
v___jp_4903_:
{
lean_object* v_resetTargets_4905_; lean_object* v_unconditionalBorrows_4906_; lean_object* v_derivedValMap_4907_; lean_object* v_varMap_4908_; lean_object* v_jpLiveVarMap_4909_; lean_object* v_idx_4910_; uint8_t v___x_4911_; uint8_t v___x_4912_; uint8_t v___x_4913_; lean_object* v_varInfo_4914_; lean_object* v___x_4915_; lean_object* v___x_4916_; lean_object* v___x_4917_; lean_object* v_ctx_4918_; lean_object* v___x_4919_; lean_object* v___x_4920_; 
v_resetTargets_4905_ = lean_ctor_get(v_a_4891_, 0);
v_unconditionalBorrows_4906_ = lean_ctor_get(v_a_4891_, 1);
v_derivedValMap_4907_ = lean_ctor_get(v_a_4891_, 2);
v_varMap_4908_ = lean_ctor_get(v_a_4891_, 3);
v_jpLiveVarMap_4909_ = lean_ctor_get(v_a_4891_, 4);
v_idx_4910_ = lean_ctor_get(v_a_4891_, 5);
v___x_4911_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isPossibleRef(v_type_4901_);
v___x_4912_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isDefiniteRef(v_type_4901_);
v___x_4913_ = l_Lean_Compiler_LCNF_LetValue_isPersistent(v_value_4902_);
lean_inc(v_idx_4910_);
v_varInfo_4914_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v_varInfo_4914_, 0, v_idx_4910_);
lean_ctor_set(v_varInfo_4914_, 1, v___y_4904_);
lean_ctor_set_uint8(v_varInfo_4914_, sizeof(void*)*2, v___x_4911_);
lean_ctor_set_uint8(v_varInfo_4914_, sizeof(void*)*2 + 1, v___x_4912_);
lean_ctor_set_uint8(v_varInfo_4914_, sizeof(void*)*2 + 2, v___x_4913_);
lean_inc(v_varMap_4908_);
lean_inc(v_fvarId_4900_);
v___x_4915_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_fvarId_4900_, v_varInfo_4914_, v_varMap_4908_);
v___x_4916_ = lean_unsigned_to_nat(1u);
v___x_4917_ = lean_nat_add(v_idx_4910_, v___x_4916_);
lean_inc(v_jpLiveVarMap_4909_);
lean_inc(v_derivedValMap_4907_);
lean_inc(v_unconditionalBorrows_4906_);
lean_inc_ref(v_resetTargets_4905_);
v_ctx_4918_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_ctx_4918_, 0, v_resetTargets_4905_);
lean_ctor_set(v_ctx_4918_, 1, v_unconditionalBorrows_4906_);
lean_ctor_set(v_ctx_4918_, 2, v_derivedValMap_4907_);
lean_ctor_set(v_ctx_4918_, 3, v___x_4915_);
lean_ctor_set(v_ctx_4918_, 4, v_jpLiveVarMap_4909_);
lean_ctor_set(v_ctx_4918_, 5, v___x_4917_);
lean_inc_ref(v_decl_4898_);
v___x_4919_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetDecl(v_ctx_4918_, v_decl_4898_);
lean_inc_ref(v_k_4899_);
v___x_4920_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(v_k_4899_, v___x_4919_, v_a_4892_, v_a_4893_, v_a_4894_, v_a_4895_, v_a_4896_);
if (lean_obj_tag(v___x_4920_) == 0)
{
lean_object* v_a_4921_; lean_object* v___x_4922_; 
v_a_4921_ = lean_ctor_get(v___x_4920_, 0);
lean_inc(v_a_4921_);
lean_dec_ref_known(v___x_4920_, 1);
v___x_4922_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc(v_code_4890_, v_decl_4898_, v_a_4921_, v___x_4919_, v_a_4892_, v_a_4893_, v_a_4894_, v_a_4895_, v_a_4896_);
lean_dec_ref(v___x_4919_);
return v___x_4922_;
}
else
{
lean_dec_ref(v___x_4919_);
lean_dec_ref_known(v_code_4890_, 2);
lean_dec_ref(v_decl_4898_);
return v___x_4920_;
}
}
}
case 2:
{
lean_object* v_decl_4926_; lean_object* v_k_4927_; lean_object* v_fst_4929_; lean_object* v_snd_4930_; lean_object* v_params_4979_; lean_object* v_type_4980_; lean_object* v_value_4981_; uint8_t v___x_4982_; lean_object* v___x_4983_; lean_object* v___x_4984_; uint8_t v___x_4985_; 
v_decl_4926_ = lean_ctor_get(v_code_4890_, 0);
v_k_4927_ = lean_ctor_get(v_code_4890_, 1);
v_params_4979_ = lean_ctor_get(v_decl_4926_, 2);
v_type_4980_ = lean_ctor_get(v_decl_4926_, 3);
v_value_4981_ = lean_ctor_get(v_decl_4926_, 4);
v___x_4982_ = 1;
v___x_4983_ = lean_unsigned_to_nat(0u);
v___x_4984_ = lean_array_get_size(v_params_4979_);
v___x_4985_ = lean_nat_dec_lt(v___x_4983_, v___x_4984_);
if (v___x_4985_ == 0)
{
lean_object* v___x_4986_; lean_object* v___x_4987_; lean_object* v___x_4988_; lean_object* v___x_4989_; lean_object* v___x_4990_; 
v___x_4986_ = lean_st_ref_get(v_a_4892_);
v___x_4987_ = lean_st_ref_take(v_a_4892_);
lean_dec(v___x_4987_);
v___x_4988_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2, &l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2_once, _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2);
v___x_4989_ = lean_st_ref_put(v_a_4892_, v___x_4988_);
lean_inc_ref(v_value_4981_);
v___x_4990_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(v_value_4981_, v_a_4891_, v_a_4892_, v_a_4893_, v_a_4894_, v_a_4895_, v_a_4896_);
if (lean_obj_tag(v___x_4990_) == 0)
{
lean_object* v_a_4991_; lean_object* v___x_4992_; 
v_a_4991_ = lean_ctor_get(v___x_4990_, 0);
lean_inc(v_a_4991_);
lean_dec_ref_known(v___x_4990_, 1);
v___x_4992_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams(v_params_4979_, v_a_4991_, v_a_4891_, v_a_4892_, v_a_4893_, v_a_4894_, v_a_4895_, v_a_4896_);
if (lean_obj_tag(v___x_4992_) == 0)
{
lean_object* v_a_4993_; lean_object* v___x_4994_; 
v_a_4993_ = lean_ctor_get(v___x_4992_, 0);
lean_inc(v_a_4993_);
lean_dec_ref_known(v___x_4992_, 1);
lean_inc_ref(v_params_4979_);
lean_inc_ref(v_type_4980_);
lean_inc_ref(v_decl_4926_);
v___x_4994_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v___x_4982_, v_decl_4926_, v_type_4980_, v_params_4979_, v_a_4993_, v_a_4894_);
if (lean_obj_tag(v___x_4994_) == 0)
{
lean_object* v_a_4995_; lean_object* v___x_4996_; lean_object* v___x_4997_; lean_object* v___x_4998_; 
v_a_4995_ = lean_ctor_get(v___x_4994_, 0);
lean_inc(v_a_4995_);
lean_dec_ref_known(v___x_4994_, 1);
v___x_4996_ = lean_st_ref_get(v_a_4892_);
v___x_4997_ = lean_st_ref_take(v_a_4892_);
lean_dec(v___x_4997_);
v___x_4998_ = lean_st_ref_put(v_a_4892_, v___x_4986_);
v_fst_4929_ = v_a_4995_;
v_snd_4930_ = v___x_4996_;
goto v___jp_4928_;
}
else
{
lean_object* v_a_4999_; lean_object* v___x_5001_; uint8_t v_isShared_5002_; uint8_t v_isSharedCheck_5006_; 
lean_dec(v___x_4986_);
lean_dec_ref_known(v_code_4890_, 2);
v_a_4999_ = lean_ctor_get(v___x_4994_, 0);
v_isSharedCheck_5006_ = !lean_is_exclusive(v___x_4994_);
if (v_isSharedCheck_5006_ == 0)
{
v___x_5001_ = v___x_4994_;
v_isShared_5002_ = v_isSharedCheck_5006_;
goto v_resetjp_5000_;
}
else
{
lean_inc(v_a_4999_);
lean_dec(v___x_4994_);
v___x_5001_ = lean_box(0);
v_isShared_5002_ = v_isSharedCheck_5006_;
goto v_resetjp_5000_;
}
v_resetjp_5000_:
{
lean_object* v___x_5004_; 
if (v_isShared_5002_ == 0)
{
v___x_5004_ = v___x_5001_;
goto v_reusejp_5003_;
}
else
{
lean_object* v_reuseFailAlloc_5005_; 
v_reuseFailAlloc_5005_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5005_, 0, v_a_4999_);
v___x_5004_ = v_reuseFailAlloc_5005_;
goto v_reusejp_5003_;
}
v_reusejp_5003_:
{
return v___x_5004_;
}
}
}
}
else
{
lean_dec(v___x_4986_);
lean_dec_ref_known(v_code_4890_, 2);
return v___x_4992_;
}
}
else
{
lean_dec(v___x_4986_);
lean_dec_ref_known(v_code_4890_, 2);
return v___x_4990_;
}
}
else
{
size_t v___x_5007_; size_t v___x_5008_; lean_object* v___x_5009_; lean_object* v___x_5010_; lean_object* v___x_5011_; lean_object* v___x_5012_; lean_object* v___x_5013_; lean_object* v___x_5014_; 
v___x_5007_ = ((size_t)0ULL);
v___x_5008_ = lean_usize_of_nat(v___x_4984_);
lean_inc_ref(v_a_4891_);
v___x_5009_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__3(v_params_4979_, v___x_5007_, v___x_5008_, v_a_4891_);
v___x_5010_ = lean_st_ref_get(v_a_4892_);
v___x_5011_ = lean_st_ref_take(v_a_4892_);
lean_dec(v___x_5011_);
v___x_5012_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2, &l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2_once, _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2);
v___x_5013_ = lean_st_ref_put(v_a_4892_, v___x_5012_);
lean_inc_ref(v_value_4981_);
v___x_5014_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(v_value_4981_, v___x_5009_, v_a_4892_, v_a_4893_, v_a_4894_, v_a_4895_, v_a_4896_);
if (lean_obj_tag(v___x_5014_) == 0)
{
lean_object* v_a_5015_; lean_object* v___x_5016_; 
v_a_5015_ = lean_ctor_get(v___x_5014_, 0);
lean_inc(v_a_5015_);
lean_dec_ref_known(v___x_5014_, 1);
v___x_5016_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams(v_params_4979_, v_a_5015_, v___x_5009_, v_a_4892_, v_a_4893_, v_a_4894_, v_a_4895_, v_a_4896_);
lean_dec_ref(v___x_5009_);
if (lean_obj_tag(v___x_5016_) == 0)
{
lean_object* v_a_5017_; lean_object* v___x_5018_; 
v_a_5017_ = lean_ctor_get(v___x_5016_, 0);
lean_inc(v_a_5017_);
lean_dec_ref_known(v___x_5016_, 1);
lean_inc_ref(v_params_4979_);
lean_inc_ref(v_type_4980_);
lean_inc_ref(v_decl_4926_);
v___x_5018_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v___x_4982_, v_decl_4926_, v_type_4980_, v_params_4979_, v_a_5017_, v_a_4894_);
if (lean_obj_tag(v___x_5018_) == 0)
{
lean_object* v_a_5019_; lean_object* v___x_5020_; lean_object* v___x_5021_; lean_object* v___x_5022_; 
v_a_5019_ = lean_ctor_get(v___x_5018_, 0);
lean_inc(v_a_5019_);
lean_dec_ref_known(v___x_5018_, 1);
v___x_5020_ = lean_st_ref_get(v_a_4892_);
v___x_5021_ = lean_st_ref_take(v_a_4892_);
lean_dec(v___x_5021_);
v___x_5022_ = lean_st_ref_put(v_a_4892_, v___x_5010_);
v_fst_4929_ = v_a_5019_;
v_snd_4930_ = v___x_5020_;
goto v___jp_4928_;
}
else
{
lean_object* v_a_5023_; lean_object* v___x_5025_; uint8_t v_isShared_5026_; uint8_t v_isSharedCheck_5030_; 
lean_dec(v___x_5010_);
lean_dec_ref_known(v_code_4890_, 2);
v_a_5023_ = lean_ctor_get(v___x_5018_, 0);
v_isSharedCheck_5030_ = !lean_is_exclusive(v___x_5018_);
if (v_isSharedCheck_5030_ == 0)
{
v___x_5025_ = v___x_5018_;
v_isShared_5026_ = v_isSharedCheck_5030_;
goto v_resetjp_5024_;
}
else
{
lean_inc(v_a_5023_);
lean_dec(v___x_5018_);
v___x_5025_ = lean_box(0);
v_isShared_5026_ = v_isSharedCheck_5030_;
goto v_resetjp_5024_;
}
v_resetjp_5024_:
{
lean_object* v___x_5028_; 
if (v_isShared_5026_ == 0)
{
v___x_5028_ = v___x_5025_;
goto v_reusejp_5027_;
}
else
{
lean_object* v_reuseFailAlloc_5029_; 
v_reuseFailAlloc_5029_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5029_, 0, v_a_5023_);
v___x_5028_ = v_reuseFailAlloc_5029_;
goto v_reusejp_5027_;
}
v_reusejp_5027_:
{
return v___x_5028_;
}
}
}
}
else
{
lean_dec(v___x_5010_);
lean_dec_ref_known(v_code_4890_, 2);
return v___x_5016_;
}
}
else
{
lean_dec(v___x_5010_);
lean_dec_ref(v___x_5009_);
lean_dec_ref_known(v_code_4890_, 2);
return v___x_5014_;
}
}
v___jp_4928_:
{
lean_object* v_fvarId_4931_; lean_object* v_resetTargets_4932_; lean_object* v_unconditionalBorrows_4933_; lean_object* v_derivedValMap_4934_; lean_object* v_varMap_4935_; lean_object* v_jpLiveVarMap_4936_; lean_object* v_idx_4937_; lean_object* v___x_4938_; lean_object* v___x_4939_; lean_object* v___x_4940_; 
v_fvarId_4931_ = lean_ctor_get(v_fst_4929_, 0);
v_resetTargets_4932_ = lean_ctor_get(v_a_4891_, 0);
v_unconditionalBorrows_4933_ = lean_ctor_get(v_a_4891_, 1);
v_derivedValMap_4934_ = lean_ctor_get(v_a_4891_, 2);
v_varMap_4935_ = lean_ctor_get(v_a_4891_, 3);
v_jpLiveVarMap_4936_ = lean_ctor_get(v_a_4891_, 4);
v_idx_4937_ = lean_ctor_get(v_a_4891_, 5);
lean_inc(v_jpLiveVarMap_4936_);
lean_inc(v_fvarId_4931_);
v___x_4938_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_fvarId_4931_, v_snd_4930_, v_jpLiveVarMap_4936_);
lean_inc(v_idx_4937_);
lean_inc(v_varMap_4935_);
lean_inc(v_derivedValMap_4934_);
lean_inc(v_unconditionalBorrows_4933_);
lean_inc_ref(v_resetTargets_4932_);
v___x_4939_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_4939_, 0, v_resetTargets_4932_);
lean_ctor_set(v___x_4939_, 1, v_unconditionalBorrows_4933_);
lean_ctor_set(v___x_4939_, 2, v_derivedValMap_4934_);
lean_ctor_set(v___x_4939_, 3, v_varMap_4935_);
lean_ctor_set(v___x_4939_, 4, v___x_4938_);
lean_ctor_set(v___x_4939_, 5, v_idx_4937_);
lean_inc_ref(v_k_4927_);
v___x_4940_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(v_k_4927_, v___x_4939_, v_a_4892_, v_a_4893_, v_a_4894_, v_a_4895_, v_a_4896_);
lean_dec_ref_known(v___x_4939_, 6);
if (lean_obj_tag(v___x_4940_) == 0)
{
lean_object* v_a_4941_; lean_object* v___x_4943_; uint8_t v_isShared_4944_; uint8_t v_isSharedCheck_4978_; 
v_a_4941_ = lean_ctor_get(v___x_4940_, 0);
v_isSharedCheck_4978_ = !lean_is_exclusive(v___x_4940_);
if (v_isSharedCheck_4978_ == 0)
{
v___x_4943_ = v___x_4940_;
v_isShared_4944_ = v_isSharedCheck_4978_;
goto v_resetjp_4942_;
}
else
{
lean_inc(v_a_4941_);
lean_dec(v___x_4940_);
v___x_4943_ = lean_box(0);
v_isShared_4944_ = v_isSharedCheck_4978_;
goto v_resetjp_4942_;
}
v_resetjp_4942_:
{
size_t v___x_4945_; size_t v___x_4946_; uint8_t v___x_4947_; 
v___x_4945_ = lean_ptr_addr(v_k_4927_);
v___x_4946_ = lean_ptr_addr(v_a_4941_);
v___x_4947_ = lean_usize_dec_eq(v___x_4945_, v___x_4946_);
if (v___x_4947_ == 0)
{
lean_object* v___x_4949_; uint8_t v_isShared_4950_; uint8_t v_isSharedCheck_4957_; 
v_isSharedCheck_4957_ = !lean_is_exclusive(v_code_4890_);
if (v_isSharedCheck_4957_ == 0)
{
lean_object* v_unused_4958_; lean_object* v_unused_4959_; 
v_unused_4958_ = lean_ctor_get(v_code_4890_, 1);
lean_dec(v_unused_4958_);
v_unused_4959_ = lean_ctor_get(v_code_4890_, 0);
lean_dec(v_unused_4959_);
v___x_4949_ = v_code_4890_;
v_isShared_4950_ = v_isSharedCheck_4957_;
goto v_resetjp_4948_;
}
else
{
lean_dec(v_code_4890_);
v___x_4949_ = lean_box(0);
v_isShared_4950_ = v_isSharedCheck_4957_;
goto v_resetjp_4948_;
}
v_resetjp_4948_:
{
lean_object* v___x_4952_; 
if (v_isShared_4950_ == 0)
{
lean_ctor_set(v___x_4949_, 1, v_a_4941_);
lean_ctor_set(v___x_4949_, 0, v_fst_4929_);
v___x_4952_ = v___x_4949_;
goto v_reusejp_4951_;
}
else
{
lean_object* v_reuseFailAlloc_4956_; 
v_reuseFailAlloc_4956_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4956_, 0, v_fst_4929_);
lean_ctor_set(v_reuseFailAlloc_4956_, 1, v_a_4941_);
v___x_4952_ = v_reuseFailAlloc_4956_;
goto v_reusejp_4951_;
}
v_reusejp_4951_:
{
lean_object* v___x_4954_; 
if (v_isShared_4944_ == 0)
{
lean_ctor_set(v___x_4943_, 0, v___x_4952_);
v___x_4954_ = v___x_4943_;
goto v_reusejp_4953_;
}
else
{
lean_object* v_reuseFailAlloc_4955_; 
v_reuseFailAlloc_4955_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4955_, 0, v___x_4952_);
v___x_4954_ = v_reuseFailAlloc_4955_;
goto v_reusejp_4953_;
}
v_reusejp_4953_:
{
return v___x_4954_;
}
}
}
}
else
{
size_t v___x_4960_; size_t v___x_4961_; uint8_t v___x_4962_; 
v___x_4960_ = lean_ptr_addr(v_decl_4926_);
v___x_4961_ = lean_ptr_addr(v_fst_4929_);
v___x_4962_ = lean_usize_dec_eq(v___x_4960_, v___x_4961_);
if (v___x_4962_ == 0)
{
lean_object* v___x_4964_; uint8_t v_isShared_4965_; uint8_t v_isSharedCheck_4972_; 
v_isSharedCheck_4972_ = !lean_is_exclusive(v_code_4890_);
if (v_isSharedCheck_4972_ == 0)
{
lean_object* v_unused_4973_; lean_object* v_unused_4974_; 
v_unused_4973_ = lean_ctor_get(v_code_4890_, 1);
lean_dec(v_unused_4973_);
v_unused_4974_ = lean_ctor_get(v_code_4890_, 0);
lean_dec(v_unused_4974_);
v___x_4964_ = v_code_4890_;
v_isShared_4965_ = v_isSharedCheck_4972_;
goto v_resetjp_4963_;
}
else
{
lean_dec(v_code_4890_);
v___x_4964_ = lean_box(0);
v_isShared_4965_ = v_isSharedCheck_4972_;
goto v_resetjp_4963_;
}
v_resetjp_4963_:
{
lean_object* v___x_4967_; 
if (v_isShared_4965_ == 0)
{
lean_ctor_set(v___x_4964_, 1, v_a_4941_);
lean_ctor_set(v___x_4964_, 0, v_fst_4929_);
v___x_4967_ = v___x_4964_;
goto v_reusejp_4966_;
}
else
{
lean_object* v_reuseFailAlloc_4971_; 
v_reuseFailAlloc_4971_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4971_, 0, v_fst_4929_);
lean_ctor_set(v_reuseFailAlloc_4971_, 1, v_a_4941_);
v___x_4967_ = v_reuseFailAlloc_4971_;
goto v_reusejp_4966_;
}
v_reusejp_4966_:
{
lean_object* v___x_4969_; 
if (v_isShared_4944_ == 0)
{
lean_ctor_set(v___x_4943_, 0, v___x_4967_);
v___x_4969_ = v___x_4943_;
goto v_reusejp_4968_;
}
else
{
lean_object* v_reuseFailAlloc_4970_; 
v_reuseFailAlloc_4970_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4970_, 0, v___x_4967_);
v___x_4969_ = v_reuseFailAlloc_4970_;
goto v_reusejp_4968_;
}
v_reusejp_4968_:
{
return v___x_4969_;
}
}
}
}
else
{
lean_object* v___x_4976_; 
lean_dec(v_a_4941_);
lean_dec_ref(v_fst_4929_);
if (v_isShared_4944_ == 0)
{
lean_ctor_set(v___x_4943_, 0, v_code_4890_);
v___x_4976_ = v___x_4943_;
goto v_reusejp_4975_;
}
else
{
lean_object* v_reuseFailAlloc_4977_; 
v_reuseFailAlloc_4977_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4977_, 0, v_code_4890_);
v___x_4976_ = v_reuseFailAlloc_4977_;
goto v_reusejp_4975_;
}
v_reusejp_4975_:
{
return v___x_4976_;
}
}
}
}
}
else
{
lean_dec_ref(v_fst_4929_);
lean_dec_ref_known(v_code_4890_, 2);
return v___x_4940_;
}
}
}
case 3:
{
lean_object* v_fvarId_5031_; lean_object* v_args_5032_; lean_object* v_jpLiveVarMap_5033_; lean_object* v___x_5034_; lean_object* v___x_5035_; 
v_fvarId_5031_ = lean_ctor_get(v_code_4890_, 0);
v_args_5032_ = lean_ctor_get(v_code_4890_, 1);
lean_inc_ref(v_args_5032_);
v_jpLiveVarMap_5033_ = lean_ctor_get(v_a_4891_, 4);
v___x_5034_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__4(v_jpLiveVarMap_5033_, v_fvarId_5031_);
v___x_5035_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows___redArg(v___x_5034_, v_a_4891_);
if (lean_obj_tag(v___x_5035_) == 0)
{
lean_object* v_a_5036_; lean_object* v___x_5037_; lean_object* v___x_5038_; uint8_t v___x_5039_; lean_object* v___x_5040_; 
v_a_5036_ = lean_ctor_get(v___x_5035_, 0);
lean_inc(v_a_5036_);
lean_dec_ref_known(v___x_5035_, 1);
v___x_5037_ = lean_st_ref_take(v_a_4892_);
lean_dec(v___x_5037_);
v___x_5038_ = lean_st_ref_put(v_a_4892_, v_a_5036_);
v___x_5039_ = 1;
v___x_5040_ = l_Lean_Compiler_LCNF_findFunDecl_x3f___redArg(v___x_5039_, v_fvarId_5031_, v_a_4894_);
if (lean_obj_tag(v___x_5040_) == 0)
{
lean_object* v_a_5041_; lean_object* v___y_5043_; 
v_a_5041_ = lean_ctor_get(v___x_5040_, 0);
lean_inc(v_a_5041_);
lean_dec_ref_known(v___x_5040_, 1);
if (lean_obj_tag(v_a_5041_) == 0)
{
lean_object* v___x_5064_; lean_object* v___x_5065_; 
v___x_5064_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__11, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__11_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc___closed__11);
v___x_5065_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__5(v___x_5064_);
v___y_5043_ = v___x_5065_;
goto v___jp_5042_;
}
else
{
lean_object* v_val_5066_; 
v_val_5066_ = lean_ctor_get(v_a_5041_, 0);
lean_inc(v_val_5066_);
lean_dec_ref_known(v_a_5041_, 1);
v___y_5043_ = v_val_5066_;
goto v___jp_5042_;
}
v___jp_5042_:
{
lean_object* v_params_5044_; lean_object* v___x_5045_; 
v_params_5044_ = lean_ctor_get(v___y_5043_, 2);
lean_inc_ref(v_params_5044_);
lean_dec_ref(v___y_5043_);
v___x_5045_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addIncBefore(v_args_5032_, v_params_5044_, v_code_4890_, v_a_4891_, v_a_4892_, v_a_4893_, v_a_4894_, v_a_4895_, v_a_4896_);
if (lean_obj_tag(v___x_5045_) == 0)
{
lean_object* v_a_5046_; lean_object* v___x_5047_; 
v_a_5046_ = lean_ctor_get(v___x_5045_, 0);
lean_inc(v_a_5046_);
lean_dec_ref_known(v___x_5045_, 1);
v___x_5047_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useArgs(v_args_5032_, v_a_4891_, v_a_4892_, v_a_4893_, v_a_4894_, v_a_4895_, v_a_4896_);
lean_dec_ref(v_args_5032_);
if (lean_obj_tag(v___x_5047_) == 0)
{
lean_object* v___x_5049_; uint8_t v_isShared_5050_; uint8_t v_isSharedCheck_5054_; 
v_isSharedCheck_5054_ = !lean_is_exclusive(v___x_5047_);
if (v_isSharedCheck_5054_ == 0)
{
lean_object* v_unused_5055_; 
v_unused_5055_ = lean_ctor_get(v___x_5047_, 0);
lean_dec(v_unused_5055_);
v___x_5049_ = v___x_5047_;
v_isShared_5050_ = v_isSharedCheck_5054_;
goto v_resetjp_5048_;
}
else
{
lean_dec(v___x_5047_);
v___x_5049_ = lean_box(0);
v_isShared_5050_ = v_isSharedCheck_5054_;
goto v_resetjp_5048_;
}
v_resetjp_5048_:
{
lean_object* v___x_5052_; 
if (v_isShared_5050_ == 0)
{
lean_ctor_set(v___x_5049_, 0, v_a_5046_);
v___x_5052_ = v___x_5049_;
goto v_reusejp_5051_;
}
else
{
lean_object* v_reuseFailAlloc_5053_; 
v_reuseFailAlloc_5053_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5053_, 0, v_a_5046_);
v___x_5052_ = v_reuseFailAlloc_5053_;
goto v_reusejp_5051_;
}
v_reusejp_5051_:
{
return v___x_5052_;
}
}
}
else
{
lean_object* v_a_5056_; lean_object* v___x_5058_; uint8_t v_isShared_5059_; uint8_t v_isSharedCheck_5063_; 
lean_dec(v_a_5046_);
v_a_5056_ = lean_ctor_get(v___x_5047_, 0);
v_isSharedCheck_5063_ = !lean_is_exclusive(v___x_5047_);
if (v_isSharedCheck_5063_ == 0)
{
v___x_5058_ = v___x_5047_;
v_isShared_5059_ = v_isSharedCheck_5063_;
goto v_resetjp_5057_;
}
else
{
lean_inc(v_a_5056_);
lean_dec(v___x_5047_);
v___x_5058_ = lean_box(0);
v_isShared_5059_ = v_isSharedCheck_5063_;
goto v_resetjp_5057_;
}
v_resetjp_5057_:
{
lean_object* v___x_5061_; 
if (v_isShared_5059_ == 0)
{
v___x_5061_ = v___x_5058_;
goto v_reusejp_5060_;
}
else
{
lean_object* v_reuseFailAlloc_5062_; 
v_reuseFailAlloc_5062_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5062_, 0, v_a_5056_);
v___x_5061_ = v_reuseFailAlloc_5062_;
goto v_reusejp_5060_;
}
v_reusejp_5060_:
{
return v___x_5061_;
}
}
}
}
else
{
lean_dec_ref(v_args_5032_);
return v___x_5045_;
}
}
}
else
{
lean_object* v_a_5067_; lean_object* v___x_5069_; uint8_t v_isShared_5070_; uint8_t v_isSharedCheck_5074_; 
lean_dec_ref(v_args_5032_);
lean_dec_ref_known(v_code_4890_, 2);
v_a_5067_ = lean_ctor_get(v___x_5040_, 0);
v_isSharedCheck_5074_ = !lean_is_exclusive(v___x_5040_);
if (v_isSharedCheck_5074_ == 0)
{
v___x_5069_ = v___x_5040_;
v_isShared_5070_ = v_isSharedCheck_5074_;
goto v_resetjp_5068_;
}
else
{
lean_inc(v_a_5067_);
lean_dec(v___x_5040_);
v___x_5069_ = lean_box(0);
v_isShared_5070_ = v_isSharedCheck_5074_;
goto v_resetjp_5068_;
}
v_resetjp_5068_:
{
lean_object* v___x_5072_; 
if (v_isShared_5070_ == 0)
{
v___x_5072_ = v___x_5069_;
goto v_reusejp_5071_;
}
else
{
lean_object* v_reuseFailAlloc_5073_; 
v_reuseFailAlloc_5073_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5073_, 0, v_a_5067_);
v___x_5072_ = v_reuseFailAlloc_5073_;
goto v_reusejp_5071_;
}
v_reusejp_5071_:
{
return v___x_5072_;
}
}
}
}
else
{
lean_object* v_a_5075_; lean_object* v___x_5077_; uint8_t v_isShared_5078_; uint8_t v_isSharedCheck_5082_; 
lean_dec_ref(v_args_5032_);
lean_dec_ref_known(v_code_4890_, 2);
v_a_5075_ = lean_ctor_get(v___x_5035_, 0);
v_isSharedCheck_5082_ = !lean_is_exclusive(v___x_5035_);
if (v_isSharedCheck_5082_ == 0)
{
v___x_5077_ = v___x_5035_;
v_isShared_5078_ = v_isSharedCheck_5082_;
goto v_resetjp_5076_;
}
else
{
lean_inc(v_a_5075_);
lean_dec(v___x_5035_);
v___x_5077_ = lean_box(0);
v_isShared_5078_ = v_isSharedCheck_5082_;
goto v_resetjp_5076_;
}
v_resetjp_5076_:
{
lean_object* v___x_5080_; 
if (v_isShared_5078_ == 0)
{
v___x_5080_ = v___x_5077_;
goto v_reusejp_5079_;
}
else
{
lean_object* v_reuseFailAlloc_5081_; 
v_reuseFailAlloc_5081_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5081_, 0, v_a_5075_);
v___x_5080_ = v_reuseFailAlloc_5081_;
goto v_reusejp_5079_;
}
v_reusejp_5079_:
{
return v___x_5080_;
}
}
}
}
case 4:
{
lean_object* v_cases_5083_; lean_object* v_typeName_5084_; lean_object* v_resultType_5085_; lean_object* v_discr_5086_; lean_object* v_alts_5087_; size_t v_sz_5088_; size_t v___x_5089_; lean_object* v___x_5090_; 
v_cases_5083_ = lean_ctor_get(v_code_4890_, 0);
v_typeName_5084_ = lean_ctor_get(v_cases_5083_, 0);
v_resultType_5085_ = lean_ctor_get(v_cases_5083_, 1);
v_discr_5086_ = lean_ctor_get(v_cases_5083_, 2);
v_alts_5087_ = lean_ctor_get(v_cases_5083_, 3);
v_sz_5088_ = lean_array_size(v_alts_5087_);
v___x_5089_ = ((size_t)0ULL);
lean_inc_ref(v_alts_5087_);
lean_inc_ref(v_cases_5083_);
v___x_5090_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__6(v_cases_5083_, v_sz_5088_, v___x_5089_, v_alts_5087_, v_a_4891_, v_a_4892_, v_a_4893_, v_a_4894_, v_a_4895_, v_a_4896_);
if (lean_obj_tag(v___x_5090_) == 0)
{
lean_object* v_a_5091_; lean_object* v___y_5093_; lean_object* v___x_5138_; lean_object* v___x_5139_; lean_object* v___x_5140_; uint8_t v___x_5141_; 
v_a_5091_ = lean_ctor_get(v___x_5090_, 0);
lean_inc(v_a_5091_);
lean_dec_ref_known(v___x_5090_, 1);
v___x_5138_ = lean_unsigned_to_nat(0u);
v___x_5139_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2, &l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2_once, _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2);
v___x_5140_ = lean_array_get_size(v_a_5091_);
v___x_5141_ = lean_nat_dec_lt(v___x_5138_, v___x_5140_);
if (v___x_5141_ == 0)
{
v___y_5093_ = v___x_5139_;
goto v___jp_5092_;
}
else
{
size_t v___x_5142_; lean_object* v___x_5143_; 
v___x_5142_ = lean_usize_of_nat(v___x_5140_);
v___x_5143_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__8(v_a_5091_, v___x_5089_, v___x_5142_, v___x_5139_);
v___y_5093_ = v___x_5143_;
goto v___jp_5092_;
}
v___jp_5092_:
{
lean_object* v___x_5094_; lean_object* v___x_5095_; lean_object* v___x_5096_; 
v___x_5094_ = lean_st_ref_take(v_a_4892_);
lean_dec(v___x_5094_);
v___x_5095_ = lean_st_ref_put(v_a_4892_, v___y_5093_);
lean_inc(v_discr_5086_);
v___x_5096_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(v_discr_5086_, v_a_4891_, v_a_4892_);
if (lean_obj_tag(v___x_5096_) == 0)
{
size_t v_sz_5097_; lean_object* v___x_5098_; 
lean_dec_ref_known(v___x_5096_, 1);
v_sz_5097_ = lean_array_size(v_a_5091_);
lean_inc(v_discr_5086_);
v___x_5098_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__7(v_discr_5086_, v_sz_5097_, v___x_5089_, v_a_5091_, v_a_4891_, v_a_4892_, v_a_4893_, v_a_4894_, v_a_4895_, v_a_4896_);
if (lean_obj_tag(v___x_5098_) == 0)
{
lean_object* v_a_5099_; lean_object* v___x_5101_; uint8_t v_isShared_5102_; uint8_t v_isSharedCheck_5121_; 
v_a_5099_ = lean_ctor_get(v___x_5098_, 0);
v_isSharedCheck_5121_ = !lean_is_exclusive(v___x_5098_);
if (v_isSharedCheck_5121_ == 0)
{
v___x_5101_ = v___x_5098_;
v_isShared_5102_ = v_isSharedCheck_5121_;
goto v_resetjp_5100_;
}
else
{
lean_inc(v_a_5099_);
lean_dec(v___x_5098_);
v___x_5101_ = lean_box(0);
v_isShared_5102_ = v_isSharedCheck_5121_;
goto v_resetjp_5100_;
}
v_resetjp_5100_:
{
size_t v___x_5103_; size_t v___x_5104_; uint8_t v___x_5105_; 
v___x_5103_ = lean_ptr_addr(v_alts_5087_);
v___x_5104_ = lean_ptr_addr(v_a_5099_);
v___x_5105_ = lean_usize_dec_eq(v___x_5103_, v___x_5104_);
if (v___x_5105_ == 0)
{
lean_object* v___x_5107_; uint8_t v_isShared_5108_; uint8_t v_isSharedCheck_5116_; 
lean_inc(v_discr_5086_);
lean_inc_ref(v_resultType_5085_);
lean_inc(v_typeName_5084_);
v_isSharedCheck_5116_ = !lean_is_exclusive(v_code_4890_);
if (v_isSharedCheck_5116_ == 0)
{
lean_object* v_unused_5117_; 
v_unused_5117_ = lean_ctor_get(v_code_4890_, 0);
lean_dec(v_unused_5117_);
v___x_5107_ = v_code_4890_;
v_isShared_5108_ = v_isSharedCheck_5116_;
goto v_resetjp_5106_;
}
else
{
lean_dec(v_code_4890_);
v___x_5107_ = lean_box(0);
v_isShared_5108_ = v_isSharedCheck_5116_;
goto v_resetjp_5106_;
}
v_resetjp_5106_:
{
lean_object* v___x_5109_; lean_object* v___x_5111_; 
v___x_5109_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_5109_, 0, v_typeName_5084_);
lean_ctor_set(v___x_5109_, 1, v_resultType_5085_);
lean_ctor_set(v___x_5109_, 2, v_discr_5086_);
lean_ctor_set(v___x_5109_, 3, v_a_5099_);
if (v_isShared_5108_ == 0)
{
lean_ctor_set(v___x_5107_, 0, v___x_5109_);
v___x_5111_ = v___x_5107_;
goto v_reusejp_5110_;
}
else
{
lean_object* v_reuseFailAlloc_5115_; 
v_reuseFailAlloc_5115_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5115_, 0, v___x_5109_);
v___x_5111_ = v_reuseFailAlloc_5115_;
goto v_reusejp_5110_;
}
v_reusejp_5110_:
{
lean_object* v___x_5113_; 
if (v_isShared_5102_ == 0)
{
lean_ctor_set(v___x_5101_, 0, v___x_5111_);
v___x_5113_ = v___x_5101_;
goto v_reusejp_5112_;
}
else
{
lean_object* v_reuseFailAlloc_5114_; 
v_reuseFailAlloc_5114_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5114_, 0, v___x_5111_);
v___x_5113_ = v_reuseFailAlloc_5114_;
goto v_reusejp_5112_;
}
v_reusejp_5112_:
{
return v___x_5113_;
}
}
}
}
else
{
lean_object* v___x_5119_; 
lean_dec(v_a_5099_);
if (v_isShared_5102_ == 0)
{
lean_ctor_set(v___x_5101_, 0, v_code_4890_);
v___x_5119_ = v___x_5101_;
goto v_reusejp_5118_;
}
else
{
lean_object* v_reuseFailAlloc_5120_; 
v_reuseFailAlloc_5120_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5120_, 0, v_code_4890_);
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
else
{
lean_object* v_a_5122_; lean_object* v___x_5124_; uint8_t v_isShared_5125_; uint8_t v_isSharedCheck_5129_; 
lean_dec_ref_known(v_code_4890_, 1);
v_a_5122_ = lean_ctor_get(v___x_5098_, 0);
v_isSharedCheck_5129_ = !lean_is_exclusive(v___x_5098_);
if (v_isSharedCheck_5129_ == 0)
{
v___x_5124_ = v___x_5098_;
v_isShared_5125_ = v_isSharedCheck_5129_;
goto v_resetjp_5123_;
}
else
{
lean_inc(v_a_5122_);
lean_dec(v___x_5098_);
v___x_5124_ = lean_box(0);
v_isShared_5125_ = v_isSharedCheck_5129_;
goto v_resetjp_5123_;
}
v_resetjp_5123_:
{
lean_object* v___x_5127_; 
if (v_isShared_5125_ == 0)
{
v___x_5127_ = v___x_5124_;
goto v_reusejp_5126_;
}
else
{
lean_object* v_reuseFailAlloc_5128_; 
v_reuseFailAlloc_5128_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5128_, 0, v_a_5122_);
v___x_5127_ = v_reuseFailAlloc_5128_;
goto v_reusejp_5126_;
}
v_reusejp_5126_:
{
return v___x_5127_;
}
}
}
}
else
{
lean_object* v_a_5130_; lean_object* v___x_5132_; uint8_t v_isShared_5133_; uint8_t v_isSharedCheck_5137_; 
lean_dec(v_a_5091_);
lean_dec_ref_known(v_code_4890_, 1);
v_a_5130_ = lean_ctor_get(v___x_5096_, 0);
v_isSharedCheck_5137_ = !lean_is_exclusive(v___x_5096_);
if (v_isSharedCheck_5137_ == 0)
{
v___x_5132_ = v___x_5096_;
v_isShared_5133_ = v_isSharedCheck_5137_;
goto v_resetjp_5131_;
}
else
{
lean_inc(v_a_5130_);
lean_dec(v___x_5096_);
v___x_5132_ = lean_box(0);
v_isShared_5133_ = v_isSharedCheck_5137_;
goto v_resetjp_5131_;
}
v_resetjp_5131_:
{
lean_object* v___x_5135_; 
if (v_isShared_5133_ == 0)
{
v___x_5135_ = v___x_5132_;
goto v_reusejp_5134_;
}
else
{
lean_object* v_reuseFailAlloc_5136_; 
v_reuseFailAlloc_5136_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5136_, 0, v_a_5130_);
v___x_5135_ = v_reuseFailAlloc_5136_;
goto v_reusejp_5134_;
}
v_reusejp_5134_:
{
return v___x_5135_;
}
}
}
}
}
else
{
lean_object* v_a_5144_; lean_object* v___x_5146_; uint8_t v_isShared_5147_; uint8_t v_isSharedCheck_5151_; 
lean_dec_ref_known(v_code_4890_, 1);
v_a_5144_ = lean_ctor_get(v___x_5090_, 0);
v_isSharedCheck_5151_ = !lean_is_exclusive(v___x_5090_);
if (v_isSharedCheck_5151_ == 0)
{
v___x_5146_ = v___x_5090_;
v_isShared_5147_ = v_isSharedCheck_5151_;
goto v_resetjp_5145_;
}
else
{
lean_inc(v_a_5144_);
lean_dec(v___x_5090_);
v___x_5146_ = lean_box(0);
v_isShared_5147_ = v_isSharedCheck_5151_;
goto v_resetjp_5145_;
}
v_resetjp_5145_:
{
lean_object* v___x_5149_; 
if (v_isShared_5147_ == 0)
{
v___x_5149_ = v___x_5146_;
goto v_reusejp_5148_;
}
else
{
lean_object* v_reuseFailAlloc_5150_; 
v_reuseFailAlloc_5150_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5150_, 0, v_a_5144_);
v___x_5149_ = v_reuseFailAlloc_5150_;
goto v_reusejp_5148_;
}
v_reusejp_5148_:
{
return v___x_5149_;
}
}
}
}
case 5:
{
lean_object* v_fvarId_5152_; lean_object* v___x_5153_; lean_object* v___x_5154_; 
v_fvarId_5152_ = lean_ctor_get(v_code_4890_, 0);
v___x_5153_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2, &l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2_once, _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2);
v___x_5154_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows___redArg(v___x_5153_, v_a_4891_);
if (lean_obj_tag(v___x_5154_) == 0)
{
lean_object* v_a_5155_; lean_object* v___x_5156_; lean_object* v___x_5157_; lean_object* v_varMap_5158_; lean_object* v___x_5159_; lean_object* v___x_5160_; 
v_a_5155_ = lean_ctor_get(v___x_5154_, 0);
lean_inc(v_a_5155_);
lean_dec_ref_known(v___x_5154_, 1);
v___x_5156_ = lean_st_ref_take(v_a_4892_);
lean_dec(v___x_5156_);
v___x_5157_ = lean_st_ref_put(v_a_4892_, v_a_5155_);
v_varMap_5158_ = lean_ctor_get(v_a_4891_, 3);
v___x_5159_ = l_Std_DTreeMap_Internal_Impl_Const_get_x21___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDec_spec__0(v_varMap_5158_, v_fvarId_5152_);
lean_inc(v_fvarId_5152_);
v___x_5160_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(v_fvarId_5152_, v_a_4891_, v_a_4892_);
if (lean_obj_tag(v___x_5160_) == 0)
{
lean_object* v___x_5162_; uint8_t v_isShared_5163_; uint8_t v_isSharedCheck_5184_; 
v_isSharedCheck_5184_ = !lean_is_exclusive(v___x_5160_);
if (v_isSharedCheck_5184_ == 0)
{
lean_object* v_unused_5185_; 
v_unused_5185_ = lean_ctor_get(v___x_5160_, 0);
lean_dec(v_unused_5185_);
v___x_5162_ = v___x_5160_;
v_isShared_5163_ = v_isSharedCheck_5184_;
goto v_resetjp_5161_;
}
else
{
lean_dec(v___x_5160_);
v___x_5162_ = lean_box(0);
v_isShared_5163_ = v_isSharedCheck_5184_;
goto v_resetjp_5161_;
}
v_resetjp_5161_:
{
lean_object* v___x_5164_; uint8_t v_isPossibleRef_5165_; 
v___x_5164_ = lean_st_ref_get(v_a_4892_);
v_isPossibleRef_5165_ = lean_ctor_get_uint8(v___x_5159_, sizeof(void*)*2);
if (v_isPossibleRef_5165_ == 0)
{
lean_object* v___x_5167_; 
lean_dec(v___x_5164_);
lean_dec_ref(v___x_5159_);
if (v_isShared_5163_ == 0)
{
lean_ctor_set(v___x_5162_, 0, v_code_4890_);
v___x_5167_ = v___x_5162_;
goto v_reusejp_5166_;
}
else
{
lean_object* v_reuseFailAlloc_5168_; 
v_reuseFailAlloc_5168_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5168_, 0, v_code_4890_);
v___x_5167_ = v_reuseFailAlloc_5168_;
goto v_reusejp_5166_;
}
v_reusejp_5166_:
{
return v___x_5167_;
}
}
else
{
uint8_t v_isDefiniteRef_5169_; uint8_t v_persistent_5170_; lean_object* v_borrows_5171_; uint8_t v___x_5172_; 
v_isDefiniteRef_5169_ = lean_ctor_get_uint8(v___x_5159_, sizeof(void*)*2 + 1);
v_persistent_5170_ = lean_ctor_get_uint8(v___x_5159_, sizeof(void*)*2 + 2);
lean_dec_ref(v___x_5159_);
v_borrows_5171_ = lean_ctor_get(v___x_5164_, 1);
lean_inc_ref(v_borrows_5171_);
lean_dec(v___x_5164_);
v___x_5172_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedValue_spec__2___redArg(v_borrows_5171_, v_fvarId_5152_);
lean_dec_ref(v_borrows_5171_);
if (v___x_5172_ == 0)
{
lean_object* v___x_5174_; 
if (v_isShared_5163_ == 0)
{
lean_ctor_set(v___x_5162_, 0, v_code_4890_);
v___x_5174_ = v___x_5162_;
goto v_reusejp_5173_;
}
else
{
lean_object* v_reuseFailAlloc_5175_; 
v_reuseFailAlloc_5175_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5175_, 0, v_code_4890_);
v___x_5174_ = v_reuseFailAlloc_5175_;
goto v_reusejp_5173_;
}
v_reusejp_5173_:
{
return v___x_5174_;
}
}
else
{
lean_object* v___x_5176_; uint8_t v___y_5178_; 
lean_inc(v_fvarId_5152_);
v___x_5176_ = lean_unsigned_to_nat(1u);
if (v_isDefiniteRef_5169_ == 0)
{
v___y_5178_ = v___x_5172_;
goto v___jp_5177_;
}
else
{
uint8_t v___x_5183_; 
v___x_5183_ = 0;
v___y_5178_ = v___x_5183_;
goto v___jp_5177_;
}
v___jp_5177_:
{
lean_object* v___x_5179_; lean_object* v___x_5181_; 
v___x_5179_ = lean_alloc_ctor(11, 3, 2);
lean_ctor_set(v___x_5179_, 0, v_fvarId_5152_);
lean_ctor_set(v___x_5179_, 1, v___x_5176_);
lean_ctor_set(v___x_5179_, 2, v_code_4890_);
lean_ctor_set_uint8(v___x_5179_, sizeof(void*)*3, v___y_5178_);
lean_ctor_set_uint8(v___x_5179_, sizeof(void*)*3 + 1, v_persistent_5170_);
if (v_isShared_5163_ == 0)
{
lean_ctor_set(v___x_5162_, 0, v___x_5179_);
v___x_5181_ = v___x_5162_;
goto v_reusejp_5180_;
}
else
{
lean_object* v_reuseFailAlloc_5182_; 
v_reuseFailAlloc_5182_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5182_, 0, v___x_5179_);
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
}
}
else
{
lean_object* v_a_5186_; lean_object* v___x_5188_; uint8_t v_isShared_5189_; uint8_t v_isSharedCheck_5193_; 
lean_dec_ref(v___x_5159_);
lean_dec_ref_known(v_code_4890_, 1);
v_a_5186_ = lean_ctor_get(v___x_5160_, 0);
v_isSharedCheck_5193_ = !lean_is_exclusive(v___x_5160_);
if (v_isSharedCheck_5193_ == 0)
{
v___x_5188_ = v___x_5160_;
v_isShared_5189_ = v_isSharedCheck_5193_;
goto v_resetjp_5187_;
}
else
{
lean_inc(v_a_5186_);
lean_dec(v___x_5160_);
v___x_5188_ = lean_box(0);
v_isShared_5189_ = v_isSharedCheck_5193_;
goto v_resetjp_5187_;
}
v_resetjp_5187_:
{
lean_object* v___x_5191_; 
if (v_isShared_5189_ == 0)
{
v___x_5191_ = v___x_5188_;
goto v_reusejp_5190_;
}
else
{
lean_object* v_reuseFailAlloc_5192_; 
v_reuseFailAlloc_5192_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5192_, 0, v_a_5186_);
v___x_5191_ = v_reuseFailAlloc_5192_;
goto v_reusejp_5190_;
}
v_reusejp_5190_:
{
return v___x_5191_;
}
}
}
}
else
{
lean_object* v_a_5194_; lean_object* v___x_5196_; uint8_t v_isShared_5197_; uint8_t v_isSharedCheck_5201_; 
lean_dec_ref_known(v_code_4890_, 1);
v_a_5194_ = lean_ctor_get(v___x_5154_, 0);
v_isSharedCheck_5201_ = !lean_is_exclusive(v___x_5154_);
if (v_isSharedCheck_5201_ == 0)
{
v___x_5196_ = v___x_5154_;
v_isShared_5197_ = v_isSharedCheck_5201_;
goto v_resetjp_5195_;
}
else
{
lean_inc(v_a_5194_);
lean_dec(v___x_5154_);
v___x_5196_ = lean_box(0);
v_isShared_5197_ = v_isSharedCheck_5201_;
goto v_resetjp_5195_;
}
v_resetjp_5195_:
{
lean_object* v___x_5199_; 
if (v_isShared_5197_ == 0)
{
v___x_5199_ = v___x_5196_;
goto v_reusejp_5198_;
}
else
{
lean_object* v_reuseFailAlloc_5200_; 
v_reuseFailAlloc_5200_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5200_, 0, v_a_5194_);
v___x_5199_ = v_reuseFailAlloc_5200_;
goto v_reusejp_5198_;
}
v_reusejp_5198_:
{
return v___x_5199_;
}
}
}
}
case 6:
{
lean_object* v___x_5202_; lean_object* v___x_5203_; 
v___x_5202_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2, &l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2_once, _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2);
v___x_5203_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addBorrows___redArg(v___x_5202_, v_a_4891_);
if (lean_obj_tag(v___x_5203_) == 0)
{
lean_object* v_a_5204_; lean_object* v___x_5206_; uint8_t v_isShared_5207_; uint8_t v_isSharedCheck_5213_; 
v_a_5204_ = lean_ctor_get(v___x_5203_, 0);
v_isSharedCheck_5213_ = !lean_is_exclusive(v___x_5203_);
if (v_isSharedCheck_5213_ == 0)
{
v___x_5206_ = v___x_5203_;
v_isShared_5207_ = v_isSharedCheck_5213_;
goto v_resetjp_5205_;
}
else
{
lean_inc(v_a_5204_);
lean_dec(v___x_5203_);
v___x_5206_ = lean_box(0);
v_isShared_5207_ = v_isSharedCheck_5213_;
goto v_resetjp_5205_;
}
v_resetjp_5205_:
{
lean_object* v___x_5208_; lean_object* v___x_5209_; lean_object* v___x_5211_; 
v___x_5208_ = lean_st_ref_take(v_a_4892_);
lean_dec(v___x_5208_);
v___x_5209_ = lean_st_ref_put(v_a_4892_, v_a_5204_);
if (v_isShared_5207_ == 0)
{
lean_ctor_set(v___x_5206_, 0, v_code_4890_);
v___x_5211_ = v___x_5206_;
goto v_reusejp_5210_;
}
else
{
lean_object* v_reuseFailAlloc_5212_; 
v_reuseFailAlloc_5212_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5212_, 0, v_code_4890_);
v___x_5211_ = v_reuseFailAlloc_5212_;
goto v_reusejp_5210_;
}
v_reusejp_5210_:
{
return v___x_5211_;
}
}
}
else
{
lean_object* v_a_5214_; lean_object* v___x_5216_; uint8_t v_isShared_5217_; uint8_t v_isSharedCheck_5221_; 
lean_dec_ref_known(v_code_4890_, 1);
v_a_5214_ = lean_ctor_get(v___x_5203_, 0);
v_isSharedCheck_5221_ = !lean_is_exclusive(v___x_5203_);
if (v_isSharedCheck_5221_ == 0)
{
v___x_5216_ = v___x_5203_;
v_isShared_5217_ = v_isSharedCheck_5221_;
goto v_resetjp_5215_;
}
else
{
lean_inc(v_a_5214_);
lean_dec(v___x_5203_);
v___x_5216_ = lean_box(0);
v_isShared_5217_ = v_isSharedCheck_5221_;
goto v_resetjp_5215_;
}
v_resetjp_5215_:
{
lean_object* v___x_5219_; 
if (v_isShared_5217_ == 0)
{
v___x_5219_ = v___x_5216_;
goto v_reusejp_5218_;
}
else
{
lean_object* v_reuseFailAlloc_5220_; 
v_reuseFailAlloc_5220_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5220_, 0, v_a_5214_);
v___x_5219_ = v_reuseFailAlloc_5220_;
goto v_reusejp_5218_;
}
v_reusejp_5218_:
{
return v___x_5219_;
}
}
}
}
case 8:
{
lean_object* v_fvarId_5222_; lean_object* v_i_5223_; lean_object* v_y_5224_; lean_object* v_k_5225_; lean_object* v___x_5226_; 
v_fvarId_5222_ = lean_ctor_get(v_code_4890_, 0);
v_i_5223_ = lean_ctor_get(v_code_4890_, 1);
v_y_5224_ = lean_ctor_get(v_code_4890_, 2);
v_k_5225_ = lean_ctor_get(v_code_4890_, 3);
lean_inc_ref(v_k_5225_);
v___x_5226_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(v_k_5225_, v_a_4891_, v_a_4892_, v_a_4893_, v_a_4894_, v_a_4895_, v_a_4896_);
if (lean_obj_tag(v___x_5226_) == 0)
{
lean_object* v_a_5227_; lean_object* v___x_5228_; 
v_a_5227_ = lean_ctor_get(v___x_5226_, 0);
lean_inc(v_a_5227_);
lean_dec_ref_known(v___x_5226_, 1);
lean_inc(v_fvarId_5222_);
v___x_5228_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(v_fvarId_5222_, v_a_4891_, v_a_4892_);
if (lean_obj_tag(v___x_5228_) == 0)
{
lean_object* v___x_5230_; uint8_t v_isShared_5231_; uint8_t v_isSharedCheck_5252_; 
v_isSharedCheck_5252_ = !lean_is_exclusive(v___x_5228_);
if (v_isSharedCheck_5252_ == 0)
{
lean_object* v_unused_5253_; 
v_unused_5253_ = lean_ctor_get(v___x_5228_, 0);
lean_dec(v_unused_5253_);
v___x_5230_ = v___x_5228_;
v_isShared_5231_ = v_isSharedCheck_5252_;
goto v_resetjp_5229_;
}
else
{
lean_dec(v___x_5228_);
v___x_5230_ = lean_box(0);
v_isShared_5231_ = v_isSharedCheck_5252_;
goto v_resetjp_5229_;
}
v_resetjp_5229_:
{
size_t v___x_5232_; size_t v___x_5233_; uint8_t v___x_5234_; 
v___x_5232_ = lean_ptr_addr(v_k_5225_);
v___x_5233_ = lean_ptr_addr(v_a_5227_);
v___x_5234_ = lean_usize_dec_eq(v___x_5232_, v___x_5233_);
if (v___x_5234_ == 0)
{
lean_object* v___x_5236_; uint8_t v_isShared_5237_; uint8_t v_isSharedCheck_5244_; 
lean_inc(v_y_5224_);
lean_inc(v_i_5223_);
lean_inc(v_fvarId_5222_);
v_isSharedCheck_5244_ = !lean_is_exclusive(v_code_4890_);
if (v_isSharedCheck_5244_ == 0)
{
lean_object* v_unused_5245_; lean_object* v_unused_5246_; lean_object* v_unused_5247_; lean_object* v_unused_5248_; 
v_unused_5245_ = lean_ctor_get(v_code_4890_, 3);
lean_dec(v_unused_5245_);
v_unused_5246_ = lean_ctor_get(v_code_4890_, 2);
lean_dec(v_unused_5246_);
v_unused_5247_ = lean_ctor_get(v_code_4890_, 1);
lean_dec(v_unused_5247_);
v_unused_5248_ = lean_ctor_get(v_code_4890_, 0);
lean_dec(v_unused_5248_);
v___x_5236_ = v_code_4890_;
v_isShared_5237_ = v_isSharedCheck_5244_;
goto v_resetjp_5235_;
}
else
{
lean_dec(v_code_4890_);
v___x_5236_ = lean_box(0);
v_isShared_5237_ = v_isSharedCheck_5244_;
goto v_resetjp_5235_;
}
v_resetjp_5235_:
{
lean_object* v___x_5239_; 
if (v_isShared_5237_ == 0)
{
lean_ctor_set(v___x_5236_, 3, v_a_5227_);
v___x_5239_ = v___x_5236_;
goto v_reusejp_5238_;
}
else
{
lean_object* v_reuseFailAlloc_5243_; 
v_reuseFailAlloc_5243_ = lean_alloc_ctor(8, 4, 0);
lean_ctor_set(v_reuseFailAlloc_5243_, 0, v_fvarId_5222_);
lean_ctor_set(v_reuseFailAlloc_5243_, 1, v_i_5223_);
lean_ctor_set(v_reuseFailAlloc_5243_, 2, v_y_5224_);
lean_ctor_set(v_reuseFailAlloc_5243_, 3, v_a_5227_);
v___x_5239_ = v_reuseFailAlloc_5243_;
goto v_reusejp_5238_;
}
v_reusejp_5238_:
{
lean_object* v___x_5241_; 
if (v_isShared_5231_ == 0)
{
lean_ctor_set(v___x_5230_, 0, v___x_5239_);
v___x_5241_ = v___x_5230_;
goto v_reusejp_5240_;
}
else
{
lean_object* v_reuseFailAlloc_5242_; 
v_reuseFailAlloc_5242_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5242_, 0, v___x_5239_);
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
lean_object* v___x_5250_; 
lean_dec(v_a_5227_);
if (v_isShared_5231_ == 0)
{
lean_ctor_set(v___x_5230_, 0, v_code_4890_);
v___x_5250_ = v___x_5230_;
goto v_reusejp_5249_;
}
else
{
lean_object* v_reuseFailAlloc_5251_; 
v_reuseFailAlloc_5251_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5251_, 0, v_code_4890_);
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
lean_object* v_a_5254_; lean_object* v___x_5256_; uint8_t v_isShared_5257_; uint8_t v_isSharedCheck_5261_; 
lean_dec(v_a_5227_);
lean_dec_ref_known(v_code_4890_, 4);
v_a_5254_ = lean_ctor_get(v___x_5228_, 0);
v_isSharedCheck_5261_ = !lean_is_exclusive(v___x_5228_);
if (v_isSharedCheck_5261_ == 0)
{
v___x_5256_ = v___x_5228_;
v_isShared_5257_ = v_isSharedCheck_5261_;
goto v_resetjp_5255_;
}
else
{
lean_inc(v_a_5254_);
lean_dec(v___x_5228_);
v___x_5256_ = lean_box(0);
v_isShared_5257_ = v_isSharedCheck_5261_;
goto v_resetjp_5255_;
}
v_resetjp_5255_:
{
lean_object* v___x_5259_; 
if (v_isShared_5257_ == 0)
{
v___x_5259_ = v___x_5256_;
goto v_reusejp_5258_;
}
else
{
lean_object* v_reuseFailAlloc_5260_; 
v_reuseFailAlloc_5260_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5260_, 0, v_a_5254_);
v___x_5259_ = v_reuseFailAlloc_5260_;
goto v_reusejp_5258_;
}
v_reusejp_5258_:
{
return v___x_5259_;
}
}
}
}
else
{
lean_dec_ref_known(v_code_4890_, 4);
return v___x_5226_;
}
}
case 9:
{
lean_object* v_fvarId_5262_; lean_object* v_i_5263_; lean_object* v_offset_5264_; lean_object* v_y_5265_; lean_object* v_ty_5266_; lean_object* v_k_5267_; lean_object* v___x_5268_; 
v_fvarId_5262_ = lean_ctor_get(v_code_4890_, 0);
v_i_5263_ = lean_ctor_get(v_code_4890_, 1);
v_offset_5264_ = lean_ctor_get(v_code_4890_, 2);
v_y_5265_ = lean_ctor_get(v_code_4890_, 3);
v_ty_5266_ = lean_ctor_get(v_code_4890_, 4);
v_k_5267_ = lean_ctor_get(v_code_4890_, 5);
lean_inc_ref(v_k_5267_);
v___x_5268_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(v_k_5267_, v_a_4891_, v_a_4892_, v_a_4893_, v_a_4894_, v_a_4895_, v_a_4896_);
if (lean_obj_tag(v___x_5268_) == 0)
{
lean_object* v_a_5269_; lean_object* v___x_5270_; 
v_a_5269_ = lean_ctor_get(v___x_5268_, 0);
lean_inc(v_a_5269_);
lean_dec_ref_known(v___x_5268_, 1);
lean_inc(v_fvarId_5262_);
v___x_5270_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useVar___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_useLetValue_spec__0___redArg(v_fvarId_5262_, v_a_4891_, v_a_4892_);
if (lean_obj_tag(v___x_5270_) == 0)
{
lean_object* v___x_5272_; uint8_t v_isShared_5273_; uint8_t v_isSharedCheck_5296_; 
v_isSharedCheck_5296_ = !lean_is_exclusive(v___x_5270_);
if (v_isSharedCheck_5296_ == 0)
{
lean_object* v_unused_5297_; 
v_unused_5297_ = lean_ctor_get(v___x_5270_, 0);
lean_dec(v_unused_5297_);
v___x_5272_ = v___x_5270_;
v_isShared_5273_ = v_isSharedCheck_5296_;
goto v_resetjp_5271_;
}
else
{
lean_dec(v___x_5270_);
v___x_5272_ = lean_box(0);
v_isShared_5273_ = v_isSharedCheck_5296_;
goto v_resetjp_5271_;
}
v_resetjp_5271_:
{
size_t v___x_5274_; size_t v___x_5275_; uint8_t v___x_5276_; 
v___x_5274_ = lean_ptr_addr(v_k_5267_);
v___x_5275_ = lean_ptr_addr(v_a_5269_);
v___x_5276_ = lean_usize_dec_eq(v___x_5274_, v___x_5275_);
if (v___x_5276_ == 0)
{
lean_object* v___x_5278_; uint8_t v_isShared_5279_; uint8_t v_isSharedCheck_5286_; 
lean_inc_ref(v_ty_5266_);
lean_inc(v_y_5265_);
lean_inc(v_offset_5264_);
lean_inc(v_i_5263_);
lean_inc(v_fvarId_5262_);
v_isSharedCheck_5286_ = !lean_is_exclusive(v_code_4890_);
if (v_isSharedCheck_5286_ == 0)
{
lean_object* v_unused_5287_; lean_object* v_unused_5288_; lean_object* v_unused_5289_; lean_object* v_unused_5290_; lean_object* v_unused_5291_; lean_object* v_unused_5292_; 
v_unused_5287_ = lean_ctor_get(v_code_4890_, 5);
lean_dec(v_unused_5287_);
v_unused_5288_ = lean_ctor_get(v_code_4890_, 4);
lean_dec(v_unused_5288_);
v_unused_5289_ = lean_ctor_get(v_code_4890_, 3);
lean_dec(v_unused_5289_);
v_unused_5290_ = lean_ctor_get(v_code_4890_, 2);
lean_dec(v_unused_5290_);
v_unused_5291_ = lean_ctor_get(v_code_4890_, 1);
lean_dec(v_unused_5291_);
v_unused_5292_ = lean_ctor_get(v_code_4890_, 0);
lean_dec(v_unused_5292_);
v___x_5278_ = v_code_4890_;
v_isShared_5279_ = v_isSharedCheck_5286_;
goto v_resetjp_5277_;
}
else
{
lean_dec(v_code_4890_);
v___x_5278_ = lean_box(0);
v_isShared_5279_ = v_isSharedCheck_5286_;
goto v_resetjp_5277_;
}
v_resetjp_5277_:
{
lean_object* v___x_5281_; 
if (v_isShared_5279_ == 0)
{
lean_ctor_set(v___x_5278_, 5, v_a_5269_);
v___x_5281_ = v___x_5278_;
goto v_reusejp_5280_;
}
else
{
lean_object* v_reuseFailAlloc_5285_; 
v_reuseFailAlloc_5285_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v_reuseFailAlloc_5285_, 0, v_fvarId_5262_);
lean_ctor_set(v_reuseFailAlloc_5285_, 1, v_i_5263_);
lean_ctor_set(v_reuseFailAlloc_5285_, 2, v_offset_5264_);
lean_ctor_set(v_reuseFailAlloc_5285_, 3, v_y_5265_);
lean_ctor_set(v_reuseFailAlloc_5285_, 4, v_ty_5266_);
lean_ctor_set(v_reuseFailAlloc_5285_, 5, v_a_5269_);
v___x_5281_ = v_reuseFailAlloc_5285_;
goto v_reusejp_5280_;
}
v_reusejp_5280_:
{
lean_object* v___x_5283_; 
if (v_isShared_5273_ == 0)
{
lean_ctor_set(v___x_5272_, 0, v___x_5281_);
v___x_5283_ = v___x_5272_;
goto v_reusejp_5282_;
}
else
{
lean_object* v_reuseFailAlloc_5284_; 
v_reuseFailAlloc_5284_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5284_, 0, v___x_5281_);
v___x_5283_ = v_reuseFailAlloc_5284_;
goto v_reusejp_5282_;
}
v_reusejp_5282_:
{
return v___x_5283_;
}
}
}
}
else
{
lean_object* v___x_5294_; 
lean_dec(v_a_5269_);
if (v_isShared_5273_ == 0)
{
lean_ctor_set(v___x_5272_, 0, v_code_4890_);
v___x_5294_ = v___x_5272_;
goto v_reusejp_5293_;
}
else
{
lean_object* v_reuseFailAlloc_5295_; 
v_reuseFailAlloc_5295_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5295_, 0, v_code_4890_);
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
lean_object* v_a_5298_; lean_object* v___x_5300_; uint8_t v_isShared_5301_; uint8_t v_isSharedCheck_5305_; 
lean_dec(v_a_5269_);
lean_dec_ref_known(v_code_4890_, 6);
v_a_5298_ = lean_ctor_get(v___x_5270_, 0);
v_isSharedCheck_5305_ = !lean_is_exclusive(v___x_5270_);
if (v_isSharedCheck_5305_ == 0)
{
v___x_5300_ = v___x_5270_;
v_isShared_5301_ = v_isSharedCheck_5305_;
goto v_resetjp_5299_;
}
else
{
lean_inc(v_a_5298_);
lean_dec(v___x_5270_);
v___x_5300_ = lean_box(0);
v_isShared_5301_ = v_isSharedCheck_5305_;
goto v_resetjp_5299_;
}
v_resetjp_5299_:
{
lean_object* v___x_5303_; 
if (v_isShared_5301_ == 0)
{
v___x_5303_ = v___x_5300_;
goto v_reusejp_5302_;
}
else
{
lean_object* v_reuseFailAlloc_5304_; 
v_reuseFailAlloc_5304_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5304_, 0, v_a_5298_);
v___x_5303_ = v_reuseFailAlloc_5304_;
goto v_reusejp_5302_;
}
v_reusejp_5302_:
{
return v___x_5303_;
}
}
}
}
else
{
lean_dec_ref_known(v_code_4890_, 6);
return v___x_5268_;
}
}
default: 
{
lean_object* v___x_5306_; lean_object* v___x_5307_; 
lean_dec_ref(v_code_4890_);
v___x_5306_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc___closed__1, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc___closed__1_once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc___closed__1);
v___x_5307_ = l_panic___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_LetDecl_explicitRc_spec__2(v___x_5306_, v_a_4891_, v_a_4892_, v_a_4893_, v_a_4894_, v_a_4895_, v_a_4896_);
return v___x_5307_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__6(lean_object* v_cases_5308_, size_t v_sz_5309_, size_t v_i_5310_, lean_object* v_bs_5311_, lean_object* v___y_5312_, lean_object* v___y_5313_, lean_object* v___y_5314_, lean_object* v___y_5315_, lean_object* v___y_5316_, lean_object* v___y_5317_){
_start:
{
uint8_t v___x_5319_; 
v___x_5319_ = lean_usize_dec_lt(v_i_5310_, v_sz_5309_);
if (v___x_5319_ == 0)
{
lean_object* v___x_5320_; 
lean_dec_ref(v_cases_5308_);
v___x_5320_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5320_, 0, v_bs_5311_);
return v___x_5320_;
}
else
{
lean_object* v_v_5321_; lean_object* v___x_5322_; lean_object* v_bs_x27_5323_; lean_object* v___x_5324_; lean_object* v_a_5326_; lean_object* v___x_5335_; lean_object* v___x_5336_; lean_object* v___x_5337_; 
v_v_5321_ = lean_array_uget(v_bs_5311_, v_i_5310_);
v___x_5322_ = lean_unsigned_to_nat(0u);
v_bs_x27_5323_ = lean_array_uset(v_bs_5311_, v_i_5310_, v___x_5322_);
v___x_5324_ = lean_st_ref_get(v___y_5313_);
v___x_5335_ = lean_st_ref_take(v___y_5313_);
lean_dec(v___x_5335_);
v___x_5336_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2, &l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2_once, _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2);
v___x_5337_ = lean_st_ref_put(v___y_5313_, v___x_5336_);
if (lean_obj_tag(v_v_5321_) == 1)
{
lean_object* v_info_5338_; lean_object* v_code_5339_; lean_object* v_discr_5340_; lean_object* v_resetTargets_5341_; lean_object* v_unconditionalBorrows_5342_; lean_object* v_derivedValMap_5343_; lean_object* v_varMap_5344_; lean_object* v_jpLiveVarMap_5345_; lean_object* v_idx_5346_; lean_object* v___y_5348_; lean_object* v___x_5363_; 
v_info_5338_ = lean_ctor_get(v_v_5321_, 0);
v_code_5339_ = lean_ctor_get(v_v_5321_, 1);
v_discr_5340_ = lean_ctor_get(v_cases_5308_, 2);
v_resetTargets_5341_ = lean_ctor_get(v___y_5312_, 0);
v_unconditionalBorrows_5342_ = lean_ctor_get(v___y_5312_, 1);
v_derivedValMap_5343_ = lean_ctor_get(v___y_5312_, 2);
v_varMap_5344_ = lean_ctor_get(v___y_5312_, 3);
v_jpLiveVarMap_5345_ = lean_ctor_get(v___y_5312_, 4);
v_idx_5346_ = lean_ctor_get(v___y_5312_, 5);
v___x_5363_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Context_addDerivedLetValue_spec__0___redArg(v_varMap_5344_, v_discr_5340_);
if (lean_obj_tag(v___x_5363_) == 0)
{
lean_inc(v_varMap_5344_);
v___y_5348_ = v_varMap_5344_;
goto v___jp_5347_;
}
else
{
lean_object* v_val_5364_; lean_object* v___x_5366_; uint8_t v_isShared_5367_; uint8_t v_isSharedCheck_5385_; 
v_val_5364_ = lean_ctor_get(v___x_5363_, 0);
v_isSharedCheck_5385_ = !lean_is_exclusive(v___x_5363_);
if (v_isSharedCheck_5385_ == 0)
{
v___x_5366_ = v___x_5363_;
v_isShared_5367_ = v_isSharedCheck_5385_;
goto v_resetjp_5365_;
}
else
{
lean_inc(v_val_5364_);
lean_dec(v___x_5363_);
v___x_5366_ = lean_box(0);
v_isShared_5367_ = v_isSharedCheck_5385_;
goto v_resetjp_5365_;
}
v_resetjp_5365_:
{
uint8_t v_persistent_5368_; lean_object* v___x_5370_; uint8_t v_isShared_5371_; uint8_t v_isSharedCheck_5382_; 
v_persistent_5368_ = lean_ctor_get_uint8(v_val_5364_, sizeof(void*)*2 + 2);
v_isSharedCheck_5382_ = !lean_is_exclusive(v_val_5364_);
if (v_isSharedCheck_5382_ == 0)
{
lean_object* v_unused_5383_; lean_object* v_unused_5384_; 
v_unused_5383_ = lean_ctor_get(v_val_5364_, 1);
lean_dec(v_unused_5383_);
v_unused_5384_ = lean_ctor_get(v_val_5364_, 0);
lean_dec(v_unused_5384_);
v___x_5370_ = v_val_5364_;
v_isShared_5371_ = v_isSharedCheck_5382_;
goto v_resetjp_5369_;
}
else
{
lean_dec(v_val_5364_);
v___x_5370_ = lean_box(0);
v_isShared_5371_ = v_isSharedCheck_5382_;
goto v_resetjp_5369_;
}
v_resetjp_5369_:
{
uint8_t v___x_5372_; lean_object* v___x_5373_; lean_object* v___x_5374_; lean_object* v___x_5376_; 
v___x_5372_ = l_Lean_Compiler_LCNF_CtorInfo_isRef(v_info_5338_);
v___x_5373_ = lean_unsigned_to_nat(1u);
v___x_5374_ = lean_nat_add(v_idx_5346_, v___x_5373_);
lean_inc_ref(v_info_5338_);
if (v_isShared_5367_ == 0)
{
lean_ctor_set(v___x_5366_, 0, v_info_5338_);
v___x_5376_ = v___x_5366_;
goto v_reusejp_5375_;
}
else
{
lean_object* v_reuseFailAlloc_5381_; 
v_reuseFailAlloc_5381_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5381_, 0, v_info_5338_);
v___x_5376_ = v_reuseFailAlloc_5381_;
goto v_reusejp_5375_;
}
v_reusejp_5375_:
{
lean_object* v___x_5378_; 
if (v_isShared_5371_ == 0)
{
lean_ctor_set(v___x_5370_, 1, v___x_5376_);
lean_ctor_set(v___x_5370_, 0, v___x_5374_);
v___x_5378_ = v___x_5370_;
goto v_reusejp_5377_;
}
else
{
lean_object* v_reuseFailAlloc_5380_; 
v_reuseFailAlloc_5380_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v_reuseFailAlloc_5380_, 0, v___x_5374_);
lean_ctor_set(v_reuseFailAlloc_5380_, 1, v___x_5376_);
lean_ctor_set_uint8(v_reuseFailAlloc_5380_, sizeof(void*)*2 + 2, v_persistent_5368_);
v___x_5378_ = v_reuseFailAlloc_5380_;
goto v_reusejp_5377_;
}
v_reusejp_5377_:
{
lean_object* v___x_5379_; 
lean_ctor_set_uint8(v___x_5378_, sizeof(void*)*2, v___x_5372_);
lean_ctor_set_uint8(v___x_5378_, sizeof(void*)*2 + 1, v___x_5372_);
lean_inc(v_varMap_5344_);
lean_inc(v_discr_5340_);
v___x_5379_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_discr_5340_, v___x_5378_, v_varMap_5344_);
v___y_5348_ = v___x_5379_;
goto v___jp_5347_;
}
}
}
}
}
v___jp_5347_:
{
lean_object* v___x_5349_; lean_object* v___x_5350_; lean_object* v___x_5351_; lean_object* v___x_5352_; 
v___x_5349_ = lean_unsigned_to_nat(1u);
v___x_5350_ = lean_nat_add(v_idx_5346_, v___x_5349_);
lean_inc(v_jpLiveVarMap_5345_);
lean_inc(v_derivedValMap_5343_);
lean_inc(v_unconditionalBorrows_5342_);
lean_inc_ref(v_resetTargets_5341_);
v___x_5351_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_5351_, 0, v_resetTargets_5341_);
lean_ctor_set(v___x_5351_, 1, v_unconditionalBorrows_5342_);
lean_ctor_set(v___x_5351_, 2, v_derivedValMap_5343_);
lean_ctor_set(v___x_5351_, 3, v___y_5348_);
lean_ctor_set(v___x_5351_, 4, v_jpLiveVarMap_5345_);
lean_ctor_set(v___x_5351_, 5, v___x_5350_);
lean_inc_ref(v_code_5339_);
v___x_5352_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(v_code_5339_, v___x_5351_, v___y_5313_, v___y_5314_, v___y_5315_, v___y_5316_, v___y_5317_);
lean_dec_ref_known(v___x_5351_, 6);
if (lean_obj_tag(v___x_5352_) == 0)
{
lean_object* v_a_5353_; lean_object* v___x_5354_; 
v_a_5353_ = lean_ctor_get(v___x_5352_, 0);
lean_inc(v_a_5353_);
lean_dec_ref_known(v___x_5352_, 1);
v___x_5354_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_v_5321_, v_a_5353_);
v_a_5326_ = v___x_5354_;
goto v___jp_5325_;
}
else
{
lean_object* v_a_5355_; lean_object* v___x_5357_; uint8_t v_isShared_5358_; uint8_t v_isSharedCheck_5362_; 
lean_dec_ref_known(v_v_5321_, 2);
lean_dec(v___x_5324_);
lean_dec_ref(v_bs_x27_5323_);
lean_dec_ref(v_cases_5308_);
v_a_5355_ = lean_ctor_get(v___x_5352_, 0);
v_isSharedCheck_5362_ = !lean_is_exclusive(v___x_5352_);
if (v_isSharedCheck_5362_ == 0)
{
v___x_5357_ = v___x_5352_;
v_isShared_5358_ = v_isSharedCheck_5362_;
goto v_resetjp_5356_;
}
else
{
lean_inc(v_a_5355_);
lean_dec(v___x_5352_);
v___x_5357_ = lean_box(0);
v_isShared_5358_ = v_isSharedCheck_5362_;
goto v_resetjp_5356_;
}
v_resetjp_5356_:
{
lean_object* v___x_5360_; 
if (v_isShared_5358_ == 0)
{
v___x_5360_ = v___x_5357_;
goto v_reusejp_5359_;
}
else
{
lean_object* v_reuseFailAlloc_5361_; 
v_reuseFailAlloc_5361_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5361_, 0, v_a_5355_);
v___x_5360_ = v_reuseFailAlloc_5361_;
goto v_reusejp_5359_;
}
v_reusejp_5359_:
{
return v___x_5360_;
}
}
}
}
}
else
{
lean_object* v_code_5386_; lean_object* v___x_5387_; 
v_code_5386_ = lean_ctor_get(v_v_5321_, 0);
lean_inc_ref(v_code_5386_);
v___x_5387_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(v_code_5386_, v___y_5312_, v___y_5313_, v___y_5314_, v___y_5315_, v___y_5316_, v___y_5317_);
if (lean_obj_tag(v___x_5387_) == 0)
{
lean_object* v_a_5388_; lean_object* v___x_5389_; 
v_a_5388_ = lean_ctor_get(v___x_5387_, 0);
lean_inc(v_a_5388_);
lean_dec_ref_known(v___x_5387_, 1);
v___x_5389_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_v_5321_, v_a_5388_);
v_a_5326_ = v___x_5389_;
goto v___jp_5325_;
}
else
{
lean_object* v_a_5390_; lean_object* v___x_5392_; uint8_t v_isShared_5393_; uint8_t v_isSharedCheck_5397_; 
lean_dec_ref_known(v_v_5321_, 1);
lean_dec(v___x_5324_);
lean_dec_ref(v_bs_x27_5323_);
lean_dec_ref(v_cases_5308_);
v_a_5390_ = lean_ctor_get(v___x_5387_, 0);
v_isSharedCheck_5397_ = !lean_is_exclusive(v___x_5387_);
if (v_isSharedCheck_5397_ == 0)
{
v___x_5392_ = v___x_5387_;
v_isShared_5393_ = v_isSharedCheck_5397_;
goto v_resetjp_5391_;
}
else
{
lean_inc(v_a_5390_);
lean_dec(v___x_5387_);
v___x_5392_ = lean_box(0);
v_isShared_5393_ = v_isSharedCheck_5397_;
goto v_resetjp_5391_;
}
v_resetjp_5391_:
{
lean_object* v___x_5395_; 
if (v_isShared_5393_ == 0)
{
v___x_5395_ = v___x_5392_;
goto v_reusejp_5394_;
}
else
{
lean_object* v_reuseFailAlloc_5396_; 
v_reuseFailAlloc_5396_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5396_, 0, v_a_5390_);
v___x_5395_ = v_reuseFailAlloc_5396_;
goto v_reusejp_5394_;
}
v_reusejp_5394_:
{
return v___x_5395_;
}
}
}
}
v___jp_5325_:
{
lean_object* v___x_5327_; lean_object* v___x_5328_; lean_object* v___x_5329_; lean_object* v___x_5330_; size_t v___x_5331_; size_t v___x_5332_; lean_object* v___x_5333_; 
v___x_5327_ = lean_st_ref_get(v___y_5313_);
v___x_5328_ = lean_st_ref_take(v___y_5313_);
lean_dec(v___x_5328_);
v___x_5329_ = lean_st_ref_put(v___y_5313_, v___x_5324_);
v___x_5330_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5330_, 0, v_a_5326_);
lean_ctor_set(v___x_5330_, 1, v___x_5327_);
v___x_5331_ = ((size_t)1ULL);
v___x_5332_ = lean_usize_add(v_i_5310_, v___x_5331_);
v___x_5333_ = lean_array_uset(v_bs_x27_5323_, v_i_5310_, v___x_5330_);
v_i_5310_ = v___x_5332_;
v_bs_5311_ = v___x_5333_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__6___boxed(lean_object* v_cases_5398_, lean_object* v_sz_5399_, lean_object* v_i_5400_, lean_object* v_bs_5401_, lean_object* v___y_5402_, lean_object* v___y_5403_, lean_object* v___y_5404_, lean_object* v___y_5405_, lean_object* v___y_5406_, lean_object* v___y_5407_, lean_object* v___y_5408_){
_start:
{
size_t v_sz_boxed_5409_; size_t v_i_boxed_5410_; lean_object* v_res_5411_; 
v_sz_boxed_5409_ = lean_unbox_usize(v_sz_5399_);
lean_dec(v_sz_5399_);
v_i_boxed_5410_ = lean_unbox_usize(v_i_5400_);
lean_dec(v_i_5400_);
v_res_5411_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__6(v_cases_5398_, v_sz_boxed_5409_, v_i_boxed_5410_, v_bs_5401_, v___y_5402_, v___y_5403_, v___y_5404_, v___y_5405_, v___y_5406_, v___y_5407_);
lean_dec(v___y_5407_);
lean_dec_ref(v___y_5406_);
lean_dec(v___y_5405_);
lean_dec_ref(v___y_5404_);
lean_dec(v___y_5403_);
lean_dec_ref(v___y_5402_);
return v_res_5411_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc___boxed(lean_object* v_code_5412_, lean_object* v_a_5413_, lean_object* v_a_5414_, lean_object* v_a_5415_, lean_object* v_a_5416_, lean_object* v_a_5417_, lean_object* v_a_5418_, lean_object* v_a_5419_){
_start:
{
lean_object* v_res_5420_; 
v_res_5420_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(v_code_5412_, v_a_5413_, v_a_5414_, v_a_5415_, v_a_5416_, v_a_5417_, v_a_5418_);
lean_dec(v_a_5418_);
lean_dec_ref(v_a_5417_);
lean_dec(v_a_5416_);
lean_dec_ref(v_a_5415_);
lean_dec(v_a_5414_);
lean_dec_ref(v_a_5413_);
return v_res_5420_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__1(lean_object* v_00_u03b2_5421_, lean_object* v_m_5422_, lean_object* v_a_5423_, lean_object* v_b_5424_){
_start:
{
lean_object* v___x_5425_; 
v___x_5425_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__1___redArg(v_m_5422_, v_a_5423_, v_b_5424_);
return v___x_5425_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__1_spec__3(lean_object* v_00_u03b2_5426_, lean_object* v_a_5427_, lean_object* v_b_5428_, lean_object* v_x_5429_){
_start:
{
lean_object* v___x_5430_; 
v___x_5430_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_DHashMap_Internal_Raw_u2080_insertMany___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__1_spec__1_spec__3___redArg(v_a_5427_, v_b_5428_, v_x_5429_);
return v___x_5430_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_go(lean_object* v_decl_5431_, lean_object* v_code_5432_, lean_object* v_a_5433_, lean_object* v_a_5434_, lean_object* v_a_5435_, lean_object* v_a_5436_, lean_object* v_a_5437_, lean_object* v_a_5438_){
_start:
{
lean_object* v_toSignature_5440_; lean_object* v_params_5441_; lean_object* v___x_5442_; lean_object* v___x_5443_; uint8_t v___x_5444_; 
v_toSignature_5440_ = lean_ctor_get(v_decl_5431_, 0);
v_params_5441_ = lean_ctor_get(v_toSignature_5440_, 3);
v___x_5442_ = lean_unsigned_to_nat(0u);
v___x_5443_ = lean_array_get_size(v_params_5441_);
v___x_5444_ = lean_nat_dec_lt(v___x_5442_, v___x_5443_);
if (v___x_5444_ == 0)
{
lean_object* v___x_5445_; 
v___x_5445_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(v_code_5432_, v_a_5433_, v_a_5434_, v_a_5435_, v_a_5436_, v_a_5437_, v_a_5438_);
if (lean_obj_tag(v___x_5445_) == 0)
{
lean_object* v_a_5446_; lean_object* v___x_5447_; 
v_a_5446_ = lean_ctor_get(v___x_5445_, 0);
lean_inc(v_a_5446_);
lean_dec_ref_known(v___x_5445_, 1);
v___x_5447_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams(v_params_5441_, v_a_5446_, v_a_5433_, v_a_5434_, v_a_5435_, v_a_5436_, v_a_5437_, v_a_5438_);
return v___x_5447_;
}
else
{
return v___x_5445_;
}
}
else
{
size_t v___x_5448_; size_t v___x_5449_; lean_object* v___x_5450_; lean_object* v___x_5451_; 
v___x_5448_ = ((size_t)0ULL);
v___x_5449_ = lean_usize_of_nat(v___x_5443_);
lean_inc_ref(v_a_5433_);
v___x_5450_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc_spec__3(v_params_5441_, v___x_5448_, v___x_5449_, v_a_5433_);
v___x_5451_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Code_explicitRc(v_code_5432_, v___x_5450_, v_a_5434_, v_a_5435_, v_a_5436_, v_a_5437_, v_a_5438_);
if (lean_obj_tag(v___x_5451_) == 0)
{
lean_object* v_a_5452_; lean_object* v___x_5453_; 
v_a_5452_ = lean_ctor_get(v___x_5451_, 0);
lean_inc(v_a_5452_);
lean_dec_ref_known(v___x_5451_, 1);
v___x_5453_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_addDecForDeadParams(v_params_5441_, v_a_5452_, v___x_5450_, v_a_5434_, v_a_5435_, v_a_5436_, v_a_5437_, v_a_5438_);
lean_dec_ref(v___x_5450_);
return v___x_5453_;
}
else
{
lean_dec_ref(v___x_5450_);
return v___x_5451_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_go___boxed(lean_object* v_decl_5454_, lean_object* v_code_5455_, lean_object* v_a_5456_, lean_object* v_a_5457_, lean_object* v_a_5458_, lean_object* v_a_5459_, lean_object* v_a_5460_, lean_object* v_a_5461_, lean_object* v_a_5462_){
_start:
{
lean_object* v_res_5463_; 
v_res_5463_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_go(v_decl_5454_, v_code_5455_, v_a_5456_, v_a_5457_, v_a_5458_, v_a_5459_, v_a_5460_, v_a_5461_);
lean_dec(v_a_5461_);
lean_dec_ref(v_a_5460_);
lean_dec(v_a_5459_);
lean_dec_ref(v_a_5458_);
lean_dec(v_a_5457_);
lean_dec_ref(v_a_5456_);
lean_dec_ref(v_decl_5454_);
return v_res_5463_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_spec__0___redArg(lean_object* v_f_5464_, lean_object* v_v_5465_, lean_object* v___y_5466_, lean_object* v___y_5467_, lean_object* v___y_5468_, lean_object* v___y_5469_){
_start:
{
if (lean_obj_tag(v_v_5465_) == 0)
{
lean_object* v_code_5471_; lean_object* v___x_5473_; uint8_t v_isShared_5474_; uint8_t v_isSharedCheck_5495_; 
v_code_5471_ = lean_ctor_get(v_v_5465_, 0);
v_isSharedCheck_5495_ = !lean_is_exclusive(v_v_5465_);
if (v_isSharedCheck_5495_ == 0)
{
v___x_5473_ = v_v_5465_;
v_isShared_5474_ = v_isSharedCheck_5495_;
goto v_resetjp_5472_;
}
else
{
lean_inc(v_code_5471_);
lean_dec(v_v_5465_);
v___x_5473_ = lean_box(0);
v_isShared_5474_ = v_isSharedCheck_5495_;
goto v_resetjp_5472_;
}
v_resetjp_5472_:
{
lean_object* v___x_5475_; 
lean_inc(v___y_5469_);
lean_inc_ref(v___y_5468_);
lean_inc(v___y_5467_);
lean_inc_ref(v___y_5466_);
v___x_5475_ = lean_apply_6(v_f_5464_, v_code_5471_, v___y_5466_, v___y_5467_, v___y_5468_, v___y_5469_, lean_box(0));
if (lean_obj_tag(v___x_5475_) == 0)
{
lean_object* v_a_5476_; lean_object* v___x_5478_; uint8_t v_isShared_5479_; uint8_t v_isSharedCheck_5486_; 
v_a_5476_ = lean_ctor_get(v___x_5475_, 0);
v_isSharedCheck_5486_ = !lean_is_exclusive(v___x_5475_);
if (v_isSharedCheck_5486_ == 0)
{
v___x_5478_ = v___x_5475_;
v_isShared_5479_ = v_isSharedCheck_5486_;
goto v_resetjp_5477_;
}
else
{
lean_inc(v_a_5476_);
lean_dec(v___x_5475_);
v___x_5478_ = lean_box(0);
v_isShared_5479_ = v_isSharedCheck_5486_;
goto v_resetjp_5477_;
}
v_resetjp_5477_:
{
lean_object* v___x_5481_; 
if (v_isShared_5474_ == 0)
{
lean_ctor_set(v___x_5473_, 0, v_a_5476_);
v___x_5481_ = v___x_5473_;
goto v_reusejp_5480_;
}
else
{
lean_object* v_reuseFailAlloc_5485_; 
v_reuseFailAlloc_5485_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5485_, 0, v_a_5476_);
v___x_5481_ = v_reuseFailAlloc_5485_;
goto v_reusejp_5480_;
}
v_reusejp_5480_:
{
lean_object* v___x_5483_; 
if (v_isShared_5479_ == 0)
{
lean_ctor_set(v___x_5478_, 0, v___x_5481_);
v___x_5483_ = v___x_5478_;
goto v_reusejp_5482_;
}
else
{
lean_object* v_reuseFailAlloc_5484_; 
v_reuseFailAlloc_5484_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5484_, 0, v___x_5481_);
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
else
{
lean_object* v_a_5487_; lean_object* v___x_5489_; uint8_t v_isShared_5490_; uint8_t v_isSharedCheck_5494_; 
lean_del_object(v___x_5473_);
v_a_5487_ = lean_ctor_get(v___x_5475_, 0);
v_isSharedCheck_5494_ = !lean_is_exclusive(v___x_5475_);
if (v_isSharedCheck_5494_ == 0)
{
v___x_5489_ = v___x_5475_;
v_isShared_5490_ = v_isSharedCheck_5494_;
goto v_resetjp_5488_;
}
else
{
lean_inc(v_a_5487_);
lean_dec(v___x_5475_);
v___x_5489_ = lean_box(0);
v_isShared_5490_ = v_isSharedCheck_5494_;
goto v_resetjp_5488_;
}
v_resetjp_5488_:
{
lean_object* v___x_5492_; 
if (v_isShared_5490_ == 0)
{
v___x_5492_ = v___x_5489_;
goto v_reusejp_5491_;
}
else
{
lean_object* v_reuseFailAlloc_5493_; 
v_reuseFailAlloc_5493_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5493_, 0, v_a_5487_);
v___x_5492_ = v_reuseFailAlloc_5493_;
goto v_reusejp_5491_;
}
v_reusejp_5491_:
{
return v___x_5492_;
}
}
}
}
}
else
{
lean_object* v___x_5496_; 
lean_dec_ref(v_f_5464_);
v___x_5496_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5496_, 0, v_v_5465_);
return v___x_5496_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_spec__0___redArg___boxed(lean_object* v_f_5497_, lean_object* v_v_5498_, lean_object* v___y_5499_, lean_object* v___y_5500_, lean_object* v___y_5501_, lean_object* v___y_5502_, lean_object* v___y_5503_){
_start:
{
lean_object* v_res_5504_; 
v_res_5504_ = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_spec__0___redArg(v_f_5497_, v_v_5498_, v___y_5499_, v___y_5500_, v___y_5501_, v___y_5502_);
lean_dec(v___y_5502_);
lean_dec_ref(v___y_5501_);
lean_dec(v___y_5500_);
lean_dec_ref(v___y_5499_);
return v_res_5504_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_spec__0(uint8_t v_pu_5505_, lean_object* v_f_5506_, lean_object* v_v_5507_, lean_object* v___y_5508_, lean_object* v___y_5509_, lean_object* v___y_5510_, lean_object* v___y_5511_){
_start:
{
lean_object* v___x_5513_; 
v___x_5513_ = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_spec__0___redArg(v_f_5506_, v_v_5507_, v___y_5508_, v___y_5509_, v___y_5510_, v___y_5511_);
return v___x_5513_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_spec__0___boxed(lean_object* v_pu_5514_, lean_object* v_f_5515_, lean_object* v_v_5516_, lean_object* v___y_5517_, lean_object* v___y_5518_, lean_object* v___y_5519_, lean_object* v___y_5520_, lean_object* v___y_5521_){
_start:
{
uint8_t v_pu_boxed_5522_; lean_object* v_res_5523_; 
v_pu_boxed_5522_ = lean_unbox(v_pu_5514_);
v_res_5523_ = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_spec__0(v_pu_boxed_5522_, v_f_5515_, v_v_5516_, v___y_5517_, v___y_5518_, v___y_5519_, v___y_5520_);
lean_dec(v___y_5520_);
lean_dec_ref(v___y_5519_);
lean_dec(v___y_5518_);
lean_dec_ref(v___y_5517_);
return v_res_5523_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc___lam__0(lean_object* v_decl_5524_, lean_object* v_code_5525_, lean_object* v___y_5526_, lean_object* v___y_5527_, lean_object* v___y_5528_, lean_object* v___y_5529_){
_start:
{
lean_object* v___x_5531_; lean_object* v___x_5532_; lean_object* v___x_5533_; lean_object* v___x_5534_; lean_object* v___x_5535_; lean_object* v___x_5536_; lean_object* v___x_5537_; lean_object* v___x_5538_; 
lean_inc_ref(v_code_5525_);
v___x_5531_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_collectResetTargets(v_code_5525_);
v___x_5532_ = lean_box(0);
v___x_5533_ = lean_box(1);
v___x_5534_ = lean_unsigned_to_nat(0u);
v___x_5535_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_5535_, 0, v___x_5531_);
lean_ctor_set(v___x_5535_, 1, v___x_5532_);
lean_ctor_set(v___x_5535_, 2, v___x_5533_);
lean_ctor_set(v___x_5535_, 3, v___x_5533_);
lean_ctor_set(v___x_5535_, 4, v___x_5533_);
lean_ctor_set(v___x_5535_, 5, v___x_5534_);
v___x_5536_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2, &l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2_once, _init_l_Lean_Compiler_LCNF_instInhabitedLiveVars_default___closed__2);
v___x_5537_ = lean_st_mk_ref(v___x_5536_);
v___x_5538_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_go(v_decl_5524_, v_code_5525_, v___x_5535_, v___x_5537_, v___y_5526_, v___y_5527_, v___y_5528_, v___y_5529_);
lean_dec_ref_known(v___x_5535_, 6);
if (lean_obj_tag(v___x_5538_) == 0)
{
lean_object* v_a_5539_; lean_object* v___x_5541_; uint8_t v_isShared_5542_; uint8_t v_isSharedCheck_5547_; 
v_a_5539_ = lean_ctor_get(v___x_5538_, 0);
v_isSharedCheck_5547_ = !lean_is_exclusive(v___x_5538_);
if (v_isSharedCheck_5547_ == 0)
{
v___x_5541_ = v___x_5538_;
v_isShared_5542_ = v_isSharedCheck_5547_;
goto v_resetjp_5540_;
}
else
{
lean_inc(v_a_5539_);
lean_dec(v___x_5538_);
v___x_5541_ = lean_box(0);
v_isShared_5542_ = v_isSharedCheck_5547_;
goto v_resetjp_5540_;
}
v_resetjp_5540_:
{
lean_object* v___x_5543_; lean_object* v___x_5545_; 
v___x_5543_ = lean_st_ref_get(v___x_5537_);
lean_dec(v___x_5537_);
lean_dec(v___x_5543_);
if (v_isShared_5542_ == 0)
{
v___x_5545_ = v___x_5541_;
goto v_reusejp_5544_;
}
else
{
lean_object* v_reuseFailAlloc_5546_; 
v_reuseFailAlloc_5546_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5546_, 0, v_a_5539_);
v___x_5545_ = v_reuseFailAlloc_5546_;
goto v_reusejp_5544_;
}
v_reusejp_5544_:
{
return v___x_5545_;
}
}
}
else
{
lean_dec(v___x_5537_);
return v___x_5538_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc___lam__0___boxed(lean_object* v_decl_5548_, lean_object* v_code_5549_, lean_object* v___y_5550_, lean_object* v___y_5551_, lean_object* v___y_5552_, lean_object* v___y_5553_, lean_object* v___y_5554_){
_start:
{
lean_object* v_res_5555_; 
v_res_5555_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc___lam__0(v_decl_5548_, v_code_5549_, v___y_5550_, v___y_5551_, v___y_5552_, v___y_5553_);
lean_dec(v___y_5553_);
lean_dec_ref(v___y_5552_);
lean_dec(v___y_5551_);
lean_dec_ref(v___y_5550_);
lean_dec_ref(v_decl_5548_);
return v_res_5555_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc(lean_object* v_decl_5556_, lean_object* v_a_5557_, lean_object* v_a_5558_, lean_object* v_a_5559_, lean_object* v_a_5560_){
_start:
{
lean_object* v_toSignature_5562_; lean_object* v_value_5563_; uint8_t v_recursive_5564_; lean_object* v_inlineAttr_x3f_5565_; lean_object* v___f_5566_; lean_object* v___x_5567_; 
v_toSignature_5562_ = lean_ctor_get(v_decl_5556_, 0);
lean_inc_ref(v_toSignature_5562_);
v_value_5563_ = lean_ctor_get(v_decl_5556_, 1);
lean_inc_ref(v_value_5563_);
v_recursive_5564_ = lean_ctor_get_uint8(v_decl_5556_, sizeof(void*)*3);
v_inlineAttr_x3f_5565_ = lean_ctor_get(v_decl_5556_, 2);
lean_inc(v_inlineAttr_x3f_5565_);
v___f_5566_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc___lam__0___boxed), 7, 1);
lean_closure_set(v___f_5566_, 0, v_decl_5556_);
v___x_5567_ = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc_spec__0___redArg(v___f_5566_, v_value_5563_, v_a_5557_, v_a_5558_, v_a_5559_, v_a_5560_);
if (lean_obj_tag(v___x_5567_) == 0)
{
lean_object* v_a_5568_; lean_object* v___x_5570_; uint8_t v_isShared_5571_; uint8_t v_isSharedCheck_5576_; 
v_a_5568_ = lean_ctor_get(v___x_5567_, 0);
v_isSharedCheck_5576_ = !lean_is_exclusive(v___x_5567_);
if (v_isSharedCheck_5576_ == 0)
{
v___x_5570_ = v___x_5567_;
v_isShared_5571_ = v_isSharedCheck_5576_;
goto v_resetjp_5569_;
}
else
{
lean_inc(v_a_5568_);
lean_dec(v___x_5567_);
v___x_5570_ = lean_box(0);
v_isShared_5571_ = v_isSharedCheck_5576_;
goto v_resetjp_5569_;
}
v_resetjp_5569_:
{
lean_object* v___x_5572_; lean_object* v___x_5574_; 
v___x_5572_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_5572_, 0, v_toSignature_5562_);
lean_ctor_set(v___x_5572_, 1, v_a_5568_);
lean_ctor_set(v___x_5572_, 2, v_inlineAttr_x3f_5565_);
lean_ctor_set_uint8(v___x_5572_, sizeof(void*)*3, v_recursive_5564_);
if (v_isShared_5571_ == 0)
{
lean_ctor_set(v___x_5570_, 0, v___x_5572_);
v___x_5574_ = v___x_5570_;
goto v_reusejp_5573_;
}
else
{
lean_object* v_reuseFailAlloc_5575_; 
v_reuseFailAlloc_5575_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5575_, 0, v___x_5572_);
v___x_5574_ = v_reuseFailAlloc_5575_;
goto v_reusejp_5573_;
}
v_reusejp_5573_:
{
return v___x_5574_;
}
}
}
else
{
lean_object* v_a_5577_; lean_object* v___x_5579_; uint8_t v_isShared_5580_; uint8_t v_isSharedCheck_5584_; 
lean_dec(v_inlineAttr_x3f_5565_);
lean_dec_ref(v_toSignature_5562_);
v_a_5577_ = lean_ctor_get(v___x_5567_, 0);
v_isSharedCheck_5584_ = !lean_is_exclusive(v___x_5567_);
if (v_isSharedCheck_5584_ == 0)
{
v___x_5579_ = v___x_5567_;
v_isShared_5580_ = v_isSharedCheck_5584_;
goto v_resetjp_5578_;
}
else
{
lean_inc(v_a_5577_);
lean_dec(v___x_5567_);
v___x_5579_ = lean_box(0);
v_isShared_5580_ = v_isSharedCheck_5584_;
goto v_resetjp_5578_;
}
v_resetjp_5578_:
{
lean_object* v___x_5582_; 
if (v_isShared_5580_ == 0)
{
v___x_5582_ = v___x_5579_;
goto v_reusejp_5581_;
}
else
{
lean_object* v_reuseFailAlloc_5583_; 
v_reuseFailAlloc_5583_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5583_, 0, v_a_5577_);
v___x_5582_ = v_reuseFailAlloc_5583_;
goto v_reusejp_5581_;
}
v_reusejp_5581_:
{
return v___x_5582_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc___boxed(lean_object* v_decl_5585_, lean_object* v_a_5586_, lean_object* v_a_5587_, lean_object* v_a_5588_, lean_object* v_a_5589_, lean_object* v_a_5590_){
_start:
{
lean_object* v_res_5591_; 
v_res_5591_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc(v_decl_5585_, v_a_5586_, v_a_5587_, v_a_5588_, v_a_5589_);
lean_dec(v_a_5589_);
lean_dec_ref(v_a_5588_);
lean_dec(v_a_5587_);
lean_dec_ref(v_a_5586_);
return v_res_5591_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_runExplicitRc_spec__0(size_t v_sz_5592_, size_t v_i_5593_, lean_object* v_bs_5594_, lean_object* v___y_5595_, lean_object* v___y_5596_, lean_object* v___y_5597_, lean_object* v___y_5598_){
_start:
{
uint8_t v___x_5600_; 
v___x_5600_ = lean_usize_dec_lt(v_i_5593_, v_sz_5592_);
if (v___x_5600_ == 0)
{
lean_object* v___x_5601_; 
v___x_5601_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5601_, 0, v_bs_5594_);
return v___x_5601_;
}
else
{
lean_object* v_v_5602_; lean_object* v___x_5603_; lean_object* v_bs_x27_5604_; lean_object* v___x_5605_; 
v_v_5602_ = lean_array_uget(v_bs_5594_, v_i_5593_);
v___x_5603_ = lean_unsigned_to_nat(0u);
v_bs_x27_5604_ = lean_array_uset(v_bs_5594_, v_i_5593_, v___x_5603_);
v___x_5605_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_Decl_explicitRc(v_v_5602_, v___y_5595_, v___y_5596_, v___y_5597_, v___y_5598_);
if (lean_obj_tag(v___x_5605_) == 0)
{
lean_object* v_a_5606_; size_t v___x_5607_; size_t v___x_5608_; lean_object* v___x_5609_; 
v_a_5606_ = lean_ctor_get(v___x_5605_, 0);
lean_inc(v_a_5606_);
lean_dec_ref_known(v___x_5605_, 1);
v___x_5607_ = ((size_t)1ULL);
v___x_5608_ = lean_usize_add(v_i_5593_, v___x_5607_);
v___x_5609_ = lean_array_uset(v_bs_x27_5604_, v_i_5593_, v_a_5606_);
v_i_5593_ = v___x_5608_;
v_bs_5594_ = v___x_5609_;
goto _start;
}
else
{
lean_object* v_a_5611_; lean_object* v___x_5613_; uint8_t v_isShared_5614_; uint8_t v_isSharedCheck_5618_; 
lean_dec_ref(v_bs_x27_5604_);
v_a_5611_ = lean_ctor_get(v___x_5605_, 0);
v_isSharedCheck_5618_ = !lean_is_exclusive(v___x_5605_);
if (v_isSharedCheck_5618_ == 0)
{
v___x_5613_ = v___x_5605_;
v_isShared_5614_ = v_isSharedCheck_5618_;
goto v_resetjp_5612_;
}
else
{
lean_inc(v_a_5611_);
lean_dec(v___x_5605_);
v___x_5613_ = lean_box(0);
v_isShared_5614_ = v_isSharedCheck_5618_;
goto v_resetjp_5612_;
}
v_resetjp_5612_:
{
lean_object* v___x_5616_; 
if (v_isShared_5614_ == 0)
{
v___x_5616_ = v___x_5613_;
goto v_reusejp_5615_;
}
else
{
lean_object* v_reuseFailAlloc_5617_; 
v_reuseFailAlloc_5617_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5617_, 0, v_a_5611_);
v___x_5616_ = v_reuseFailAlloc_5617_;
goto v_reusejp_5615_;
}
v_reusejp_5615_:
{
return v___x_5616_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_runExplicitRc_spec__0___boxed(lean_object* v_sz_5619_, lean_object* v_i_5620_, lean_object* v_bs_5621_, lean_object* v___y_5622_, lean_object* v___y_5623_, lean_object* v___y_5624_, lean_object* v___y_5625_, lean_object* v___y_5626_){
_start:
{
size_t v_sz_boxed_5627_; size_t v_i_boxed_5628_; lean_object* v_res_5629_; 
v_sz_boxed_5627_ = lean_unbox_usize(v_sz_5619_);
lean_dec(v_sz_5619_);
v_i_boxed_5628_ = lean_unbox_usize(v_i_5620_);
lean_dec(v_i_5620_);
v_res_5629_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_runExplicitRc_spec__0(v_sz_boxed_5627_, v_i_boxed_5628_, v_bs_5621_, v___y_5622_, v___y_5623_, v___y_5624_, v___y_5625_);
lean_dec(v___y_5625_);
lean_dec_ref(v___y_5624_);
lean_dec(v___y_5623_);
lean_dec_ref(v___y_5622_);
return v_res_5629_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_runExplicitRc(lean_object* v_decls_5630_, lean_object* v_a_5631_, lean_object* v_a_5632_, lean_object* v_a_5633_, lean_object* v_a_5634_){
_start:
{
size_t v_sz_5636_; size_t v___x_5637_; lean_object* v___x_5638_; 
v_sz_5636_ = lean_array_size(v_decls_5630_);
v___x_5637_ = ((size_t)0ULL);
v___x_5638_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_runExplicitRc_spec__0(v_sz_5636_, v___x_5637_, v_decls_5630_, v_a_5631_, v_a_5632_, v_a_5633_, v_a_5634_);
return v___x_5638_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_runExplicitRc___boxed(lean_object* v_decls_5639_, lean_object* v_a_5640_, lean_object* v_a_5641_, lean_object* v_a_5642_, lean_object* v_a_5643_, lean_object* v_a_5644_){
_start:
{
lean_object* v_res_5645_; 
v_res_5645_ = l_Lean_Compiler_LCNF_runExplicitRc(v_decls_5639_, v_a_5640_, v_a_5641_, v_a_5642_, v_a_5643_);
lean_dec(v_a_5643_);
lean_dec_ref(v_a_5642_);
lean_dec(v_a_5641_);
lean_dec_ref(v_a_5640_);
return v_res_5645_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_explicitRc___closed__3(void){
_start:
{
lean_object* v___x_5650_; lean_object* v___x_5651_; uint8_t v___x_5652_; lean_object* v___x_5653_; lean_object* v___x_5654_; 
v___x_5650_ = lean_unsigned_to_nat(0u);
v___x_5651_ = ((lean_object*)(l_Lean_Compiler_LCNF_explicitRc___closed__2));
v___x_5652_ = 2;
v___x_5653_ = ((lean_object*)(l_Lean_Compiler_LCNF_explicitRc___closed__1));
v___x_5654_ = l_Lean_Compiler_LCNF_Pass_mkPerDeclaration(v___x_5653_, v___x_5652_, v___x_5651_, v___x_5650_);
return v___x_5654_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_explicitRc(void){
_start:
{
lean_object* v___x_5655_; 
v___x_5655_ = lean_obj_once(&l_Lean_Compiler_LCNF_explicitRc___closed__3, &l_Lean_Compiler_LCNF_explicitRc___closed__3_once, _init_l_Lean_Compiler_LCNF_explicitRc___closed__3);
return v___x_5655_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_5711_; lean_object* v___x_5712_; lean_object* v___x_5713_; 
v___x_5711_ = lean_unsigned_to_nat(3791338971u);
v___x_5712_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_));
v___x_5713_ = l_Lean_Name_num___override(v___x_5712_, v___x_5711_);
return v___x_5713_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_5715_; lean_object* v___x_5716_; lean_object* v___x_5717_; 
v___x_5715_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_));
v___x_5716_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_);
v___x_5717_ = l_Lean_Name_str___override(v___x_5716_, v___x_5715_);
return v___x_5717_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_5719_; lean_object* v___x_5720_; lean_object* v___x_5721_; 
v___x_5719_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_));
v___x_5720_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_);
v___x_5721_ = l_Lean_Name_str___override(v___x_5720_, v___x_5719_);
return v___x_5721_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_5722_; lean_object* v___x_5723_; lean_object* v___x_5724_; 
v___x_5722_ = lean_unsigned_to_nat(2u);
v___x_5723_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_);
v___x_5724_ = l_Lean_Name_num___override(v___x_5723_, v___x_5722_);
return v___x_5724_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_5726_; uint8_t v___x_5727_; lean_object* v___x_5728_; lean_object* v___x_5729_; 
v___x_5726_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_));
v___x_5727_ = 1;
v___x_5728_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_);
v___x_5729_ = l_Lean_registerTraceClass(v___x_5726_, v___x_5727_, v___x_5728_);
return v___x_5729_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2____boxed(lean_object* v_a_5730_){
_start:
{
lean_object* v_res_5731_; 
v_res_5731_ = l___private_Lean_Compiler_LCNF_ExplicitRC_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ExplicitRC_3791338971____hygCtx___hyg_2_();
return v_res_5731_;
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
