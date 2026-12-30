// Lean compiler output
// Module: Lean.Compiler.IR.ToIR
// Imports: public import Lean.Compiler.IR.CompilerM public import Lean.Compiler.IR.ToIRType public import Lean.Compiler.LCNF.PhaseExt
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
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint64_t l_Lean_instHashableFVarId_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t l_Lean_instBEqFVarId_beq(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_IR_toIRType(lean_object*);
uint8_t l_Lean_IR_IRType_isScalar(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_IR_instInhabitedArg_default;
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Compiler_LCNF_instBEqArg_beq___redArg(lean_object*, lean_object*);
lean_object* lean_uint8_to_nat(uint8_t);
lean_object* lean_uint16_to_nat(uint16_t);
lean_object* lean_uint32_to_nat(uint32_t);
lean_object* lean_uint64_to_nat(uint64_t);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* l_Lean_Environment_mainModule(lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_pop(lean_object*);
lean_object* lean_usize_to_nat(size_t);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_instMonadEIO___redArg();
lean_object* l_StateRefT_x27_instMonad___redArg(lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_IR_instInhabitedFnBody_default__1;
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* l_Lean_IR_nameToIRType(lean_object*);
extern lean_object* l_Lean_IR_instInhabitedParam_default;
uint8_t l_Lean_Compiler_LCNF_Code_isReturnOfValues(uint8_t, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Compiler_LCNF_getResultLayout_x3f___redArg(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t l_List_isEmpty___redArg(lean_object*);
lean_object* l_Lean_IR_mkDummyExternDecl(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_IR_declMapExt;
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_object*, lean_object*, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
static lean_once_cell_t l_Lean_IR_ToIR_M_run___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IR_ToIR_M_run___redArg___closed__0;
static lean_once_cell_t l_Lean_IR_ToIR_M_run___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IR_ToIR_M_run___redArg___closed__1;
static lean_once_cell_t l_Lean_IR_ToIR_M_run___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IR_ToIR_M_run___redArg___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_M_run___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_M_run___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_M_run(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_M_run___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0_spec__0_spec__1(lean_object*);
static const lean_string_object l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 43, .m_capacity = 43, .m_length = 42, .m_data = "Std.Data.DHashMap.Internal.AssocList.Basic"};
static const lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0_spec__0___closed__0 = (const lean_object*)&l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0_spec__0___closed__0_value;
static const lean_string_object l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "Std.DHashMap.Internal.AssocList.get!"};
static const lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0_spec__0___closed__1 = (const lean_object*)&l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0_spec__0___closed__1_value;
static const lean_string_object l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "key is not present in hash table"};
static const lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0_spec__0___closed__2 = (const lean_object*)&l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0_spec__0___closed__2_value;
static lean_once_cell_t l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0_spec__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0_spec__0___closed__3;
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_getFVarValue___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_getFVarValue___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_getFVarValue(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_getFVarValue___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getJoinPointValue_spec__0_spec__0_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getJoinPointValue_spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getJoinPointValue_spec__0_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getJoinPointValue_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getJoinPointValue_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_getJoinPointValue___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_getJoinPointValue___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_getJoinPointValue(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_getJoinPointValue___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_freshVar___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_freshVar___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_freshVar(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_freshVar___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_freshJP___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_freshJP___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_freshJP(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_freshJP___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__1_spec__2_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_bindVar___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_bindVar___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_bindVar(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_bindVar___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__1_spec__2_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_bindJoinPoint___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_bindJoinPoint___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_bindJoinPoint(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_bindJoinPoint___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_bindErased___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_bindErased___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_bindErased(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_bindErased___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_addDecl___redArg___lam__0(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_IR_ToIR_addDecl___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IR_ToIR_addDecl___redArg___closed__0;
static lean_once_cell_t l_Lean_IR_ToIR_addDecl___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IR_ToIR_addDecl___redArg___closed__1;
static lean_once_cell_t l_Lean_IR_ToIR_addDecl___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IR_ToIR_addDecl___redArg___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_addDecl___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_addDecl___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_addDecl(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_addDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_getDeclModule___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_getDeclModule___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_getDeclModule(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_getDeclModule___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLitValue(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_lowerArg___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerArg___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_lowerArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_lowerParam___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerParam___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_lowerParam(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerParam___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerCtorInfo(lean_object*);
static lean_once_cell_t l_panic___at___00Lean_IR_ToIR_lowerReturnValues_spec__2___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Lean_IR_ToIR_lowerReturnValues_spec__2___closed__0;
static const lean_closure_object l_panic___at___00Lean_IR_ToIR_lowerReturnValues_spec__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_IR_ToIR_lowerReturnValues_spec__2___closed__1 = (const lean_object*)&l_panic___at___00Lean_IR_ToIR_lowerReturnValues_spec__2___closed__1_value;
static const lean_closure_object l_panic___at___00Lean_IR_ToIR_lowerReturnValues_spec__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_IR_ToIR_lowerReturnValues_spec__2___closed__2 = (const lean_object*)&l_panic___at___00Lean_IR_ToIR_lowerReturnValues_spec__2___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_IR_ToIR_lowerReturnValues_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_IR_ToIR_lowerReturnValues_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerReturnValues_spec__0___redArg(size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerReturnValues_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_IR_ToIR_lowerReturnValues_spec__1_spec__1___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_IR_ToIR_lowerReturnValues_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_IR_ToIR_lowerReturnValues_spec__1(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_IR_ToIR_lowerReturnValues_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_IR_ToIR_lowerReturnValues___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "UInt8"};
static const lean_object* l_Lean_IR_ToIR_lowerReturnValues___closed__0 = (const lean_object*)&l_Lean_IR_ToIR_lowerReturnValues___closed__0_value;
static const lean_ctor_object l_Lean_IR_ToIR_lowerReturnValues___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_IR_ToIR_lowerReturnValues___closed__0_value),LEAN_SCALAR_PTR_LITERAL(144, 254, 64, 72, 7, 99, 197, 218)}};
static const lean_object* l_Lean_IR_ToIR_lowerReturnValues___closed__1 = (const lean_object*)&l_Lean_IR_ToIR_lowerReturnValues___closed__1_value;
static const lean_string_object l_Lean_IR_ToIR_lowerReturnValues___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Lean.Compiler.IR.ToIR"};
static const lean_object* l_Lean_IR_ToIR_lowerReturnValues___closed__2 = (const lean_object*)&l_Lean_IR_ToIR_lowerReturnValues___closed__2_value;
static const lean_string_object l_Lean_IR_ToIR_lowerReturnValues___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "Lean.IR.ToIR.lowerReturnValues"};
static const lean_object* l_Lean_IR_ToIR_lowerReturnValues___closed__3 = (const lean_object*)&l_Lean_IR_ToIR_lowerReturnValues___closed__3_value;
static const lean_string_object l_Lean_IR_ToIR_lowerReturnValues___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l_Lean_IR_ToIR_lowerReturnValues___closed__4 = (const lean_object*)&l_Lean_IR_ToIR_lowerReturnValues___closed__4_value;
static lean_once_cell_t l_Lean_IR_ToIR_lowerReturnValues___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IR_ToIR_lowerReturnValues___closed__5;
static lean_once_cell_t l_Lean_IR_ToIR_lowerReturnValues___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IR_ToIR_lowerReturnValues___closed__6;
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_lowerReturnValues(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerReturnValues___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerReturnValues_spec__0(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerReturnValues_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_IR_ToIR_lowerReturnValues_spec__1_spec__1(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_IR_ToIR_lowerReturnValues_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__3___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_lowerLet___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_lowerLet___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_lowerLet___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_lowerLet___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_lowerLet___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_lowerLet___lam__6(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_lowerLet___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_lowerLet___lam__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_lowerLet___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_IR_ToIR_lowerCode_spec__4___redArg(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_IR_ToIR_lowerCode_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__1___redArg(size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_lowerLet___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_withGetFVarValue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_lowerLet(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_IR_ToIR_lowerCode___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 38, .m_data = "all local functions should be λ-lifted"};
static const lean_object* l_Lean_IR_ToIR_lowerCode___closed__1 = (const lean_object*)&l_Lean_IR_ToIR_lowerCode___closed__1_value;
static const lean_string_object l_Lean_IR_ToIR_lowerCode___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "Lean.IR.ToIR.lowerCode"};
static const lean_object* l_Lean_IR_ToIR_lowerCode___closed__0 = (const lean_object*)&l_Lean_IR_ToIR_lowerCode___closed__0_value;
static lean_once_cell_t l_Lean_IR_ToIR_lowerCode___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IR_ToIR_lowerCode___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_lowerAlt(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__2(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_IR_ToIR_lowerCode___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IR_ToIR_lowerCode___closed__3;
static lean_once_cell_t l_Lean_IR_ToIR_lowerCode___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IR_ToIR_lowerCode___closed__4;
static lean_once_cell_t l_Lean_IR_ToIR_lowerCode___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IR_ToIR_lowerCode___closed__5;
static lean_once_cell_t l_Lean_IR_ToIR_lowerCode___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IR_ToIR_lowerCode___closed__6;
static lean_once_cell_t l_Lean_IR_ToIR_lowerCode___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IR_ToIR_lowerCode___closed__7;
static lean_once_cell_t l_Lean_IR_ToIR_lowerCode___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IR_ToIR_lowerCode___closed__8;
static lean_once_cell_t l_Lean_IR_ToIR_lowerCode___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IR_ToIR_lowerCode___closed__9;
static lean_once_cell_t l_Lean_IR_ToIR_lowerCode___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IR_ToIR_lowerCode___closed__10;
static lean_once_cell_t l_Lean_IR_ToIR_lowerCode___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IR_ToIR_lowerCode___closed__11;
static lean_once_cell_t l_Lean_IR_ToIR_lowerCode___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IR_ToIR_lowerCode___closed__12;
static const lean_string_object l_Lean_IR_ToIR_lowerCode___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "obj"};
static const lean_object* l_Lean_IR_ToIR_lowerCode___closed__13 = (const lean_object*)&l_Lean_IR_ToIR_lowerCode___closed__13_value;
static const lean_ctor_object l_Lean_IR_ToIR_lowerCode___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_IR_ToIR_lowerCode___closed__13_value),LEAN_SCALAR_PTR_LITERAL(240, 235, 44, 74, 242, 121, 239, 90)}};
static const lean_object* l_Lean_IR_ToIR_lowerCode___closed__14 = (const lean_object*)&l_Lean_IR_ToIR_lowerCode___closed__14_value;
static lean_once_cell_t l_Lean_IR_ToIR_lowerCode___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IR_ToIR_lowerCode___closed__15;
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_lowerCode(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_mkErased___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_mkErased___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_withGetFVarValue___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerAlt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerCode___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_mkErased(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_mkErased___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__1(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__3(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_IR_ToIR_lowerCode_spec__4(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_IR_ToIR_lowerCode_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_lowerDecl(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_IR_toIR_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_IR_toIR_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_IR_toIR___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_IR_toIR___closed__0 = (const lean_object*)&l_Lean_IR_toIR___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_IR_toIR(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_toIR___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_l_Lean_IR_ToIR_M_run___redArg___closed__0(void){
_start:
{
lean_object* v___x_1_; lean_object* v___x_2_; lean_object* v___x_3_; 
v___x_1_ = lean_box(0);
v___x_2_ = lean_unsigned_to_nat(16u);
v___x_3_ = lean_mk_array(v___x_2_, v___x_1_);
return v___x_3_;
}
}
static lean_object* _init_l_Lean_IR_ToIR_M_run___redArg___closed__1(void){
_start:
{
lean_object* v___x_4_; lean_object* v___x_5_; lean_object* v___x_6_; 
v___x_4_ = lean_obj_once(&l_Lean_IR_ToIR_M_run___redArg___closed__0, &l_Lean_IR_ToIR_M_run___redArg___closed__0_once, _init_l_Lean_IR_ToIR_M_run___redArg___closed__0);
v___x_5_ = lean_unsigned_to_nat(0u);
v___x_6_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6_, 0, v___x_5_);
lean_ctor_set(v___x_6_, 1, v___x_4_);
return v___x_6_;
}
}
static lean_object* _init_l_Lean_IR_ToIR_M_run___redArg___closed__2(void){
_start:
{
lean_object* v___x_7_; lean_object* v___x_8_; lean_object* v___x_9_; lean_object* v___x_10_; 
v___x_7_ = lean_unsigned_to_nat(1u);
v___x_8_ = lean_obj_once(&l_Lean_IR_ToIR_M_run___redArg___closed__1, &l_Lean_IR_ToIR_M_run___redArg___closed__1_once, _init_l_Lean_IR_ToIR_M_run___redArg___closed__1);
v___x_9_ = lean_box(0);
v___x_10_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_10_, 0, v___x_9_);
lean_ctor_set(v___x_10_, 1, v___x_8_);
lean_ctor_set(v___x_10_, 2, v___x_8_);
lean_ctor_set(v___x_10_, 3, v___x_7_);
lean_ctor_set(v___x_10_, 4, v___x_7_);
return v___x_10_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_M_run___redArg(lean_object* v_x_11_, lean_object* v_a_12_, lean_object* v_a_13_){
_start:
{
lean_object* v___x_15_; lean_object* v___x_16_; lean_object* v___x_17_; 
v___x_15_ = lean_obj_once(&l_Lean_IR_ToIR_M_run___redArg___closed__2, &l_Lean_IR_ToIR_M_run___redArg___closed__2_once, _init_l_Lean_IR_ToIR_M_run___redArg___closed__2);
v___x_16_ = lean_st_mk_ref(v___x_15_);
lean_inc(v_a_13_);
lean_inc_ref(v_a_12_);
lean_inc(v___x_16_);
v___x_17_ = lean_apply_4(v_x_11_, v___x_16_, v_a_12_, v_a_13_, lean_box(0));
if (lean_ptr_tag(v___x_17_) == 0)
{
lean_object* v_a_18_; lean_object* v___x_19_; uint8_t v_tag_20_; 
v_a_18_ = lean_ctor_get(v___x_17_, 0);
lean_inc(v_a_18_);
lean_dec_ref_known(v___x_17_, 1);
v___x_19_ = lean_st_ref_get(v___x_16_);
lean_dec(v___x_16_);
lean_dec(v___x_19_);
v_tag_20_ = 0;
struct lean_results_1 _res = {v_a_18_, v_tag_20_};
return _res;
}
else
{
lean_dec(v___x_16_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_17_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_17_);
lean_dec_ref(v___x_17_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_M_run___redArg___boxed(lean_object* v_x_21_, lean_object* v_a_22_, lean_object* v_a_23_, lean_object* v_a_24_){
_start:
{
lean_object* v_res_25_; 
{
struct lean_results_1 _res = l_Lean_IR_ToIR_M_run___redArg(v_x_21_, v_a_22_, v_a_23_);
v_res_25_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_25_, 0, _res.v0);
}
lean_dec(v_a_23_);
lean_dec_ref(v_a_22_);
return v_res_25_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_M_run(lean_object* v_00_u03b1_26_, lean_object* v_x_27_, lean_object* v_a_28_, lean_object* v_a_29_){
_start:
{
return l_Lean_IR_ToIR_M_run___redArg(v_x_27_, v_a_28_, v_a_29_);
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_M_run___boxed(lean_object* v_00_u03b1_33_, lean_object* v_x_34_, lean_object* v_a_35_, lean_object* v_a_36_, lean_object* v_a_37_){
_start:
{
lean_object* v_res_38_; 
{
struct lean_results_1 _res = l_Lean_IR_ToIR_M_run(v_00_u03b1_33_, v_x_34_, v_a_35_, v_a_36_);
v_res_38_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_38_, 0, _res.v0);
}
lean_dec(v_a_36_);
lean_dec_ref(v_a_35_);
return v_res_38_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0_spec__0_spec__1(lean_object* v_msg_39_){
_start:
{
lean_object* v___x_40_; lean_object* v___x_41_; 
v___x_40_ = l_Lean_IR_instInhabitedArg_default;
v___x_41_ = lean_panic_fn_borrowed(v___x_40_, v_msg_39_);
return v___x_41_;
}
}
static lean_object* _init_l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0_spec__0___closed__3(void){
_start:
{
lean_object* v___x_45_; lean_object* v___x_46_; lean_object* v___x_47_; lean_object* v___x_48_; lean_object* v___x_49_; lean_object* v___x_50_; 
v___x_45_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0_spec__0___closed__2));
v___x_46_ = lean_unsigned_to_nat(11u);
v___x_47_ = lean_unsigned_to_nat(163u);
v___x_48_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0_spec__0___closed__1));
v___x_49_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0_spec__0___closed__0));
v___x_50_ = l_mkPanicMessageWithDecl(v___x_49_, v___x_48_, v___x_47_, v___x_46_, v___x_45_);
return v___x_50_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0_spec__0(lean_object* v_a_51_, lean_object* v_x_52_){
_start:
{
if (!lean_is_scalar(v_x_52_))
{
lean_object* v_key_55_; lean_object* v_value_56_; lean_object* v_tail_57_; uint8_t v___x_58_; 
v_key_55_ = lean_ctor_get(v_x_52_, 0);
v_value_56_ = lean_ctor_get(v_x_52_, 1);
v_tail_57_ = lean_ctor_get(v_x_52_, 2);
v___x_58_ = l_Lean_instBEqFVarId_beq(v_key_55_, v_a_51_);
if (v___x_58_ == 0)
{
v_x_52_ = v_tail_57_;
goto _start;
}
else
{
lean_inc(v_value_56_);
return v_value_56_;
}
}
else
{
lean_object* v___x_53_; lean_object* v___x_54_; 
v___x_53_ = lean_obj_once(&l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0_spec__0___closed__3, &l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0_spec__0___closed__3_once, _init_l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0_spec__0___closed__3);
v___x_54_ = l_panic___at___00Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0_spec__0_spec__1(v___x_53_);
return v___x_54_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0_spec__0___boxed(lean_object* v_a_60_, lean_object* v_x_61_){
_start:
{
lean_object* v_res_62_; 
v_res_62_ = l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0_spec__0(v_a_60_, v_x_61_);
lean_dec(v_x_61_);
lean_dec(v_a_60_);
return v_res_62_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0(lean_object* v_m_63_, lean_object* v_a_64_){
_start:
{
lean_object* v_buckets_65_; lean_object* v___x_66_; uint64_t v___x_67_; uint64_t v___x_68_; uint64_t v___x_69_; uint64_t v_fold_70_; uint64_t v___x_71_; uint64_t v___x_72_; uint64_t v___x_73_; size_t v___x_74_; size_t v___x_75_; size_t v___x_76_; size_t v___x_77_; size_t v___x_78_; lean_object* v___x_79_; lean_object* v___x_80_; 
v_buckets_65_ = lean_ctor_get(v_m_63_, 1);
v___x_66_ = lean_array_get_size(v_buckets_65_);
v___x_67_ = l_Lean_instHashableFVarId_hash(v_a_64_);
v___x_68_ = 32ULL;
v___x_69_ = lean_uint64_shift_right(v___x_67_, v___x_68_);
v_fold_70_ = lean_uint64_xor(v___x_67_, v___x_69_);
v___x_71_ = 16ULL;
v___x_72_ = lean_uint64_shift_right(v_fold_70_, v___x_71_);
v___x_73_ = lean_uint64_xor(v_fold_70_, v___x_72_);
v___x_74_ = lean_uint64_to_usize(v___x_73_);
v___x_75_ = lean_usize_of_nat(v___x_66_);
v___x_76_ = ((size_t)1ULL);
v___x_77_ = lean_usize_sub(v___x_75_, v___x_76_);
v___x_78_ = lean_usize_land(v___x_74_, v___x_77_);
v___x_79_ = lean_array_uget_borrowed(v_buckets_65_, v___x_78_);
v___x_80_ = l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0_spec__0(v_a_64_, v___x_79_);
return v___x_80_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0___boxed(lean_object* v_m_81_, lean_object* v_a_82_){
_start:
{
lean_object* v_res_83_; 
v_res_83_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0(v_m_81_, v_a_82_);
lean_dec(v_a_82_);
lean_dec_ref(v_m_81_);
return v_res_83_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_getFVarValue___redArg(lean_object* v_fvarId_84_, lean_object* v_a_85_){
_start:
{
lean_object* v___x_87_; lean_object* v_vars_88_; lean_object* v___x_89_; uint8_t v_tag_90_; 
v___x_87_ = lean_st_ref_get(v_a_85_);
v_vars_88_ = lean_ctor_get(v___x_87_, 1);
lean_inc_ref(v_vars_88_);
lean_dec(v___x_87_);
v___x_89_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0(v_vars_88_, v_fvarId_84_);
lean_dec_ref(v_vars_88_);
v_tag_90_ = 0;
struct lean_results_1 _res = {v___x_89_, v_tag_90_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_getFVarValue___redArg___boxed(lean_object* v_fvarId_91_, lean_object* v_a_92_, lean_object* v_a_93_){
_start:
{
lean_object* v_res_94_; 
{
struct lean_results_1 _res = l_Lean_IR_ToIR_getFVarValue___redArg(v_fvarId_91_, v_a_92_);
v_res_94_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_94_, 0, _res.v0);
}
lean_dec(v_a_92_);
lean_dec(v_fvarId_91_);
return v_res_94_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_getFVarValue(lean_object* v_fvarId_95_, lean_object* v_a_96_, lean_object* v_a_97_, lean_object* v_a_98_){
_start:
{
return l_Lean_IR_ToIR_getFVarValue___redArg(v_fvarId_95_, v_a_96_);
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_getFVarValue___boxed(lean_object* v_fvarId_102_, lean_object* v_a_103_, lean_object* v_a_104_, lean_object* v_a_105_, lean_object* v_a_106_){
_start:
{
lean_object* v_res_107_; 
{
struct lean_results_1 _res = l_Lean_IR_ToIR_getFVarValue(v_fvarId_102_, v_a_103_, v_a_104_, v_a_105_);
v_res_107_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_107_, 0, _res.v0);
}
lean_dec(v_a_105_);
lean_dec_ref(v_a_104_);
lean_dec(v_a_103_);
lean_dec(v_fvarId_102_);
return v_res_107_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getJoinPointValue_spec__0_spec__0_spec__1(lean_object* v_msg_108_){
_start:
{
lean_object* v___x_109_; lean_object* v___x_110_; 
v___x_109_ = lean_unsigned_to_nat(0u);
v___x_110_ = lean_panic_fn_borrowed(v___x_109_, v_msg_108_);
return v___x_110_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getJoinPointValue_spec__0_spec__0(lean_object* v_a_111_, lean_object* v_x_112_){
_start:
{
if (!lean_is_scalar(v_x_112_))
{
lean_object* v_key_115_; lean_object* v_value_116_; lean_object* v_tail_117_; uint8_t v___x_118_; 
v_key_115_ = lean_ctor_get(v_x_112_, 0);
v_value_116_ = lean_ctor_get(v_x_112_, 1);
v_tail_117_ = lean_ctor_get(v_x_112_, 2);
v___x_118_ = l_Lean_instBEqFVarId_beq(v_key_115_, v_a_111_);
if (v___x_118_ == 0)
{
v_x_112_ = v_tail_117_;
goto _start;
}
else
{
lean_inc(v_value_116_);
return v_value_116_;
}
}
else
{
lean_object* v___x_113_; lean_object* v___x_114_; 
v___x_113_ = lean_obj_once(&l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0_spec__0___closed__3, &l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0_spec__0___closed__3_once, _init_l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0_spec__0___closed__3);
v___x_114_ = l_panic___at___00Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getJoinPointValue_spec__0_spec__0_spec__1(v___x_113_);
return v___x_114_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getJoinPointValue_spec__0_spec__0___boxed(lean_object* v_a_120_, lean_object* v_x_121_){
_start:
{
lean_object* v_res_122_; 
v_res_122_ = l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getJoinPointValue_spec__0_spec__0(v_a_120_, v_x_121_);
lean_dec(v_x_121_);
lean_dec(v_a_120_);
return v_res_122_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getJoinPointValue_spec__0(lean_object* v_m_123_, lean_object* v_a_124_){
_start:
{
lean_object* v_buckets_125_; lean_object* v___x_126_; uint64_t v___x_127_; uint64_t v___x_128_; uint64_t v___x_129_; uint64_t v_fold_130_; uint64_t v___x_131_; uint64_t v___x_132_; uint64_t v___x_133_; size_t v___x_134_; size_t v___x_135_; size_t v___x_136_; size_t v___x_137_; size_t v___x_138_; lean_object* v___x_139_; lean_object* v___x_140_; 
v_buckets_125_ = lean_ctor_get(v_m_123_, 1);
v___x_126_ = lean_array_get_size(v_buckets_125_);
v___x_127_ = l_Lean_instHashableFVarId_hash(v_a_124_);
v___x_128_ = 32ULL;
v___x_129_ = lean_uint64_shift_right(v___x_127_, v___x_128_);
v_fold_130_ = lean_uint64_xor(v___x_127_, v___x_129_);
v___x_131_ = 16ULL;
v___x_132_ = lean_uint64_shift_right(v_fold_130_, v___x_131_);
v___x_133_ = lean_uint64_xor(v_fold_130_, v___x_132_);
v___x_134_ = lean_uint64_to_usize(v___x_133_);
v___x_135_ = lean_usize_of_nat(v___x_126_);
v___x_136_ = ((size_t)1ULL);
v___x_137_ = lean_usize_sub(v___x_135_, v___x_136_);
v___x_138_ = lean_usize_land(v___x_134_, v___x_137_);
v___x_139_ = lean_array_uget_borrowed(v_buckets_125_, v___x_138_);
v___x_140_ = l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getJoinPointValue_spec__0_spec__0(v_a_124_, v___x_139_);
return v___x_140_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getJoinPointValue_spec__0___boxed(lean_object* v_m_141_, lean_object* v_a_142_){
_start:
{
lean_object* v_res_143_; 
v_res_143_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getJoinPointValue_spec__0(v_m_141_, v_a_142_);
lean_dec(v_a_142_);
lean_dec_ref(v_m_141_);
return v_res_143_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_getJoinPointValue___redArg(lean_object* v_fvarId_144_, lean_object* v_a_145_){
_start:
{
lean_object* v___x_147_; lean_object* v_joinPoints_148_; lean_object* v___x_149_; uint8_t v_tag_150_; 
v___x_147_ = lean_st_ref_get(v_a_145_);
v_joinPoints_148_ = lean_ctor_get(v___x_147_, 2);
lean_inc_ref(v_joinPoints_148_);
lean_dec(v___x_147_);
v___x_149_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getJoinPointValue_spec__0(v_joinPoints_148_, v_fvarId_144_);
lean_dec_ref(v_joinPoints_148_);
v_tag_150_ = 0;
struct lean_results_1 _res = {v___x_149_, v_tag_150_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_getJoinPointValue___redArg___boxed(lean_object* v_fvarId_151_, lean_object* v_a_152_, lean_object* v_a_153_){
_start:
{
lean_object* v_res_154_; 
{
struct lean_results_1 _res = l_Lean_IR_ToIR_getJoinPointValue___redArg(v_fvarId_151_, v_a_152_);
v_res_154_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_154_, 0, _res.v0);
}
lean_dec(v_a_152_);
lean_dec(v_fvarId_151_);
return v_res_154_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_getJoinPointValue(lean_object* v_fvarId_155_, lean_object* v_a_156_, lean_object* v_a_157_, lean_object* v_a_158_){
_start:
{
return l_Lean_IR_ToIR_getJoinPointValue___redArg(v_fvarId_155_, v_a_156_);
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_getJoinPointValue___boxed(lean_object* v_fvarId_162_, lean_object* v_a_163_, lean_object* v_a_164_, lean_object* v_a_165_, lean_object* v_a_166_){
_start:
{
lean_object* v_res_167_; 
{
struct lean_results_1 _res = l_Lean_IR_ToIR_getJoinPointValue(v_fvarId_162_, v_a_163_, v_a_164_, v_a_165_);
v_res_167_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_167_, 0, _res.v0);
}
lean_dec(v_a_165_);
lean_dec_ref(v_a_164_);
lean_dec(v_a_163_);
lean_dec(v_fvarId_162_);
return v_res_167_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_freshVar___redArg(lean_object* v_a_168_){
_start:
{
lean_object* v___x_170_; lean_object* v_resultLayout_x3f_171_; lean_object* v_vars_172_; lean_object* v_joinPoints_173_; lean_object* v_nextVarId_174_; lean_object* v_nextJpId_175_; lean_object* v___x_177_; uint8_t v_isShared_178_; uint8_t v_isSharedCheck_186_; 
v___x_170_ = lean_st_ref_take(v_a_168_);
v_resultLayout_x3f_171_ = lean_ctor_get(v___x_170_, 0);
v_vars_172_ = lean_ctor_get(v___x_170_, 1);
v_joinPoints_173_ = lean_ctor_get(v___x_170_, 2);
v_nextVarId_174_ = lean_ctor_get(v___x_170_, 3);
v_nextJpId_175_ = lean_ctor_get(v___x_170_, 4);
v_isSharedCheck_186_ = !lean_is_exclusive(v___x_170_);
if (v_isSharedCheck_186_ == 0)
{
v___x_177_ = v___x_170_;
v_isShared_178_ = v_isSharedCheck_186_;
goto v_resetjp_176_;
}
else
{
lean_inc(v_nextJpId_175_);
lean_inc(v_nextVarId_174_);
lean_inc(v_joinPoints_173_);
lean_inc(v_vars_172_);
lean_inc(v_resultLayout_x3f_171_);
lean_dec(v___x_170_);
v___x_177_ = lean_box(0);
v_isShared_178_ = v_isSharedCheck_186_;
goto v_resetjp_176_;
}
v_resetjp_176_:
{
lean_object* v___x_179_; lean_object* v___x_180_; lean_object* v___x_182_; 
v___x_179_ = lean_unsigned_to_nat(1u);
v___x_180_ = lean_nat_add(v_nextVarId_174_, v___x_179_);
if (v_isShared_178_ == 0)
{
lean_ctor_set(v___x_177_, 3, v___x_180_);
v___x_182_ = v___x_177_;
goto v_reusejp_181_;
}
else
{
lean_object* v_reuseFailAlloc_185_; 
v_reuseFailAlloc_185_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_185_, 0, v_resultLayout_x3f_171_);
lean_ctor_set(v_reuseFailAlloc_185_, 1, v_vars_172_);
lean_ctor_set(v_reuseFailAlloc_185_, 2, v_joinPoints_173_);
lean_ctor_set(v_reuseFailAlloc_185_, 3, v___x_180_);
lean_ctor_set(v_reuseFailAlloc_185_, 4, v_nextJpId_175_);
v___x_182_ = v_reuseFailAlloc_185_;
goto v_reusejp_181_;
}
v_reusejp_181_:
{
lean_object* v___x_183_; uint8_t v_tag_184_; 
v___x_183_ = lean_st_ref_put(v_a_168_, v___x_182_);
v_tag_184_ = 0;
struct lean_results_1 _res = {v_nextVarId_174_, v_tag_184_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_freshVar___redArg___boxed(lean_object* v_a_187_, lean_object* v_a_188_){
_start:
{
lean_object* v_res_189_; 
{
struct lean_results_1 _res = l_Lean_IR_ToIR_freshVar___redArg(v_a_187_);
v_res_189_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_189_, 0, _res.v0);
}
lean_dec(v_a_187_);
return v_res_189_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_freshVar(lean_object* v_a_190_, lean_object* v_a_191_, lean_object* v_a_192_){
_start:
{
return l_Lean_IR_ToIR_freshVar___redArg(v_a_190_);
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_freshVar___boxed(lean_object* v_a_196_, lean_object* v_a_197_, lean_object* v_a_198_, lean_object* v_a_199_){
_start:
{
lean_object* v_res_200_; 
{
struct lean_results_1 _res = l_Lean_IR_ToIR_freshVar(v_a_196_, v_a_197_, v_a_198_);
v_res_200_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_200_, 0, _res.v0);
}
lean_dec(v_a_198_);
lean_dec_ref(v_a_197_);
lean_dec(v_a_196_);
return v_res_200_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_freshJP___redArg(lean_object* v_a_201_){
_start:
{
lean_object* v___x_203_; lean_object* v_resultLayout_x3f_204_; lean_object* v_vars_205_; lean_object* v_joinPoints_206_; lean_object* v_nextVarId_207_; lean_object* v_nextJpId_208_; lean_object* v___x_210_; uint8_t v_isShared_211_; uint8_t v_isSharedCheck_219_; 
v___x_203_ = lean_st_ref_take(v_a_201_);
v_resultLayout_x3f_204_ = lean_ctor_get(v___x_203_, 0);
v_vars_205_ = lean_ctor_get(v___x_203_, 1);
v_joinPoints_206_ = lean_ctor_get(v___x_203_, 2);
v_nextVarId_207_ = lean_ctor_get(v___x_203_, 3);
v_nextJpId_208_ = lean_ctor_get(v___x_203_, 4);
v_isSharedCheck_219_ = !lean_is_exclusive(v___x_203_);
if (v_isSharedCheck_219_ == 0)
{
v___x_210_ = v___x_203_;
v_isShared_211_ = v_isSharedCheck_219_;
goto v_resetjp_209_;
}
else
{
lean_inc(v_nextJpId_208_);
lean_inc(v_nextVarId_207_);
lean_inc(v_joinPoints_206_);
lean_inc(v_vars_205_);
lean_inc(v_resultLayout_x3f_204_);
lean_dec(v___x_203_);
v___x_210_ = lean_box(0);
v_isShared_211_ = v_isSharedCheck_219_;
goto v_resetjp_209_;
}
v_resetjp_209_:
{
lean_object* v___x_212_; lean_object* v___x_213_; lean_object* v___x_215_; 
v___x_212_ = lean_unsigned_to_nat(1u);
v___x_213_ = lean_nat_add(v_nextJpId_208_, v___x_212_);
if (v_isShared_211_ == 0)
{
lean_ctor_set(v___x_210_, 4, v___x_213_);
v___x_215_ = v___x_210_;
goto v_reusejp_214_;
}
else
{
lean_object* v_reuseFailAlloc_218_; 
v_reuseFailAlloc_218_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_218_, 0, v_resultLayout_x3f_204_);
lean_ctor_set(v_reuseFailAlloc_218_, 1, v_vars_205_);
lean_ctor_set(v_reuseFailAlloc_218_, 2, v_joinPoints_206_);
lean_ctor_set(v_reuseFailAlloc_218_, 3, v_nextVarId_207_);
lean_ctor_set(v_reuseFailAlloc_218_, 4, v___x_213_);
v___x_215_ = v_reuseFailAlloc_218_;
goto v_reusejp_214_;
}
v_reusejp_214_:
{
lean_object* v___x_216_; uint8_t v_tag_217_; 
v___x_216_ = lean_st_ref_put(v_a_201_, v___x_215_);
v_tag_217_ = 0;
struct lean_results_1 _res = {v_nextJpId_208_, v_tag_217_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_freshJP___redArg___boxed(lean_object* v_a_220_, lean_object* v_a_221_){
_start:
{
lean_object* v_res_222_; 
{
struct lean_results_1 _res = l_Lean_IR_ToIR_freshJP___redArg(v_a_220_);
v_res_222_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_222_, 0, _res.v0);
}
lean_dec(v_a_220_);
return v_res_222_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_freshJP(lean_object* v_a_223_, lean_object* v_a_224_, lean_object* v_a_225_){
_start:
{
return l_Lean_IR_ToIR_freshJP___redArg(v_a_223_);
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_freshJP___boxed(lean_object* v_a_229_, lean_object* v_a_230_, lean_object* v_a_231_, lean_object* v_a_232_){
_start:
{
lean_object* v_res_233_; 
{
struct lean_results_1 _res = l_Lean_IR_ToIR_freshJP(v_a_229_, v_a_230_, v_a_231_);
v_res_233_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_233_, 0, _res.v0);
}
lean_dec(v_a_231_);
lean_dec_ref(v_a_230_);
lean_dec(v_a_229_);
return v_res_233_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__0___redArg(lean_object* v_a_234_, lean_object* v_x_235_){
_start:
{
if (!lean_is_scalar(v_x_235_))
{
lean_object* v_key_237_; lean_object* v_tail_238_; uint8_t v___x_239_; 
v_key_237_ = lean_ctor_get(v_x_235_, 0);
v_tail_238_ = lean_ctor_get(v_x_235_, 2);
v___x_239_ = l_Lean_instBEqFVarId_beq(v_key_237_, v_a_234_);
if (v___x_239_ == 0)
{
v_x_235_ = v_tail_238_;
goto _start;
}
else
{
return v___x_239_;
}
}
else
{
uint8_t v___x_236_; 
v___x_236_ = 0;
return v___x_236_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__0___redArg___boxed(lean_object* v_a_241_, lean_object* v_x_242_){
_start:
{
uint8_t v_res_243_; lean_object* v_r_244_; 
v_res_243_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__0___redArg(v_a_241_, v_x_242_);
lean_dec(v_x_242_);
lean_dec(v_a_241_);
v_r_244_ = lean_box(v_res_243_);
return v_r_244_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__1_spec__2_spec__3___redArg(lean_object* v_x_245_, lean_object* v_x_246_){
_start:
{
if (!lean_is_scalar(v_x_246_))
{
lean_object* v_key_247_; lean_object* v_value_248_; lean_object* v_tail_249_; lean_object* v___x_251_; uint8_t v_isShared_252_; uint8_t v_isSharedCheck_272_; 
v_key_247_ = lean_ctor_get(v_x_246_, 0);
v_value_248_ = lean_ctor_get(v_x_246_, 1);
v_tail_249_ = lean_ctor_get(v_x_246_, 2);
v_isSharedCheck_272_ = !lean_is_exclusive(v_x_246_);
if (v_isSharedCheck_272_ == 0)
{
v___x_251_ = v_x_246_;
v_isShared_252_ = v_isSharedCheck_272_;
goto v_resetjp_250_;
}
else
{
lean_inc(v_tail_249_);
lean_inc(v_value_248_);
lean_inc(v_key_247_);
lean_dec(v_x_246_);
v___x_251_ = lean_box(0);
v_isShared_252_ = v_isSharedCheck_272_;
goto v_resetjp_250_;
}
v_resetjp_250_:
{
lean_object* v___x_253_; uint64_t v___x_254_; uint64_t v___x_255_; uint64_t v___x_256_; uint64_t v_fold_257_; uint64_t v___x_258_; uint64_t v___x_259_; uint64_t v___x_260_; size_t v___x_261_; size_t v___x_262_; size_t v___x_263_; size_t v___x_264_; size_t v___x_265_; lean_object* v___x_266_; lean_object* v___x_268_; 
v___x_253_ = lean_array_get_size(v_x_245_);
v___x_254_ = l_Lean_instHashableFVarId_hash(v_key_247_);
v___x_255_ = 32ULL;
v___x_256_ = lean_uint64_shift_right(v___x_254_, v___x_255_);
v_fold_257_ = lean_uint64_xor(v___x_254_, v___x_256_);
v___x_258_ = 16ULL;
v___x_259_ = lean_uint64_shift_right(v_fold_257_, v___x_258_);
v___x_260_ = lean_uint64_xor(v_fold_257_, v___x_259_);
v___x_261_ = lean_uint64_to_usize(v___x_260_);
v___x_262_ = lean_usize_of_nat(v___x_253_);
v___x_263_ = ((size_t)1ULL);
v___x_264_ = lean_usize_sub(v___x_262_, v___x_263_);
v___x_265_ = lean_usize_land(v___x_261_, v___x_264_);
v___x_266_ = lean_array_uget_borrowed(v_x_245_, v___x_265_);
lean_inc(v___x_266_);
if (v_isShared_252_ == 0)
{
lean_ctor_set(v___x_251_, 2, v___x_266_);
v___x_268_ = v___x_251_;
goto v_reusejp_267_;
}
else
{
lean_object* v_reuseFailAlloc_271_; 
v_reuseFailAlloc_271_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_271_, 0, v_key_247_);
lean_ctor_set(v_reuseFailAlloc_271_, 1, v_value_248_);
lean_ctor_set(v_reuseFailAlloc_271_, 2, v___x_266_);
v___x_268_ = v_reuseFailAlloc_271_;
goto v_reusejp_267_;
}
v_reusejp_267_:
{
lean_object* v___x_269_; 
v___x_269_ = lean_array_uset(v_x_245_, v___x_265_, v___x_268_);
v_x_245_ = v___x_269_;
v_x_246_ = v_tail_249_;
goto _start;
}
}
}
else
{
return v_x_245_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__1_spec__2___redArg(lean_object* v_i_273_, lean_object* v_source_274_, lean_object* v_target_275_){
_start:
{
lean_object* v___x_276_; uint8_t v___x_277_; 
v___x_276_ = lean_array_get_size(v_source_274_);
v___x_277_ = lean_nat_dec_lt(v_i_273_, v___x_276_);
if (v___x_277_ == 0)
{
lean_dec_ref(v_source_274_);
lean_dec(v_i_273_);
return v_target_275_;
}
else
{
lean_object* v_xs_278_; lean_object* v_es_279_; lean_object* v___x_280_; lean_object* v_source_281_; lean_object* v_target_282_; lean_object* v___x_283_; lean_object* v___x_284_; 
v_xs_278_ = lean_ensure_exclusive_array(v_source_274_);
v_es_279_ = lean_array_fget_borrowed(v_xs_278_, v_i_273_);
v___x_280_ = lean_box(0);
v_source_281_ = lean_array_fset_exclusive_no_dec(v_xs_278_, v_i_273_, v___x_280_);
v_target_282_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__1_spec__2_spec__3___redArg(v_target_275_, v_es_279_);
v___x_283_ = lean_unsigned_to_nat(1u);
v___x_284_ = lean_nat_add(v_i_273_, v___x_283_);
lean_dec(v_i_273_);
v_i_273_ = v___x_284_;
v_source_274_ = v_source_281_;
v_target_275_ = v_target_282_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__1___redArg(lean_object* v_data_286_){
_start:
{
lean_object* v___x_287_; lean_object* v___x_288_; lean_object* v_nbuckets_289_; lean_object* v___x_290_; lean_object* v___x_291_; lean_object* v___x_292_; lean_object* v___x_293_; lean_object* v___x_294_; 
v___x_287_ = lean_array_get_size(v_data_286_);
v___x_288_ = lean_unsigned_to_nat(2u);
v_nbuckets_289_ = lean_nat_mul(v___x_287_, v___x_288_);
v___x_290_ = lean_unsigned_to_nat(0u);
v___x_291_ = lean_box(0);
v___x_292_ = lean_mk_array(v_nbuckets_289_, v___x_291_);
v___x_293_ = lean_array_propagate_mark(v_data_286_, v___x_292_);
v___x_294_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__1_spec__2___redArg(v___x_290_, v_data_286_, v___x_293_);
return v___x_294_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0___redArg(lean_object* v_m_295_, lean_object* v_a_296_, lean_object* v_b_297_){
_start:
{
lean_object* v_size_298_; lean_object* v_buckets_299_; lean_object* v___x_300_; uint64_t v___x_301_; uint64_t v___x_302_; uint64_t v___x_303_; uint64_t v_fold_304_; uint64_t v___x_305_; uint64_t v___x_306_; uint64_t v___x_307_; size_t v___x_308_; size_t v___x_309_; size_t v___x_310_; size_t v___x_311_; size_t v___x_312_; lean_object* v_bkt_313_; uint8_t v___x_314_; 
v_size_298_ = lean_ctor_get(v_m_295_, 0);
v_buckets_299_ = lean_ctor_get(v_m_295_, 1);
v___x_300_ = lean_array_get_size(v_buckets_299_);
v___x_301_ = l_Lean_instHashableFVarId_hash(v_a_296_);
v___x_302_ = 32ULL;
v___x_303_ = lean_uint64_shift_right(v___x_301_, v___x_302_);
v_fold_304_ = lean_uint64_xor(v___x_301_, v___x_303_);
v___x_305_ = 16ULL;
v___x_306_ = lean_uint64_shift_right(v_fold_304_, v___x_305_);
v___x_307_ = lean_uint64_xor(v_fold_304_, v___x_306_);
v___x_308_ = lean_uint64_to_usize(v___x_307_);
v___x_309_ = lean_usize_of_nat(v___x_300_);
v___x_310_ = ((size_t)1ULL);
v___x_311_ = lean_usize_sub(v___x_309_, v___x_310_);
v___x_312_ = lean_usize_land(v___x_308_, v___x_311_);
v_bkt_313_ = lean_array_uget_borrowed(v_buckets_299_, v___x_312_);
v___x_314_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__0___redArg(v_a_296_, v_bkt_313_);
if (v___x_314_ == 0)
{
lean_object* v___x_316_; uint8_t v_isShared_317_; uint8_t v_isSharedCheck_335_; 
lean_inc_ref(v_buckets_299_);
lean_inc(v_size_298_);
v_isSharedCheck_335_ = !lean_is_exclusive(v_m_295_);
if (v_isSharedCheck_335_ == 0)
{
lean_object* v_unused_336_; lean_object* v_unused_337_; 
v_unused_336_ = lean_ctor_get(v_m_295_, 1);
lean_dec(v_unused_336_);
v_unused_337_ = lean_ctor_get(v_m_295_, 0);
lean_dec(v_unused_337_);
v___x_316_ = v_m_295_;
v_isShared_317_ = v_isSharedCheck_335_;
goto v_resetjp_315_;
}
else
{
lean_dec(v_m_295_);
v___x_316_ = lean_box(0);
v_isShared_317_ = v_isSharedCheck_335_;
goto v_resetjp_315_;
}
v_resetjp_315_:
{
lean_object* v___x_318_; lean_object* v_size_x27_319_; lean_object* v___x_320_; lean_object* v_buckets_x27_321_; lean_object* v___x_322_; lean_object* v___x_323_; lean_object* v___x_324_; lean_object* v___x_325_; lean_object* v___x_326_; uint8_t v___x_327_; 
v___x_318_ = lean_unsigned_to_nat(1u);
v_size_x27_319_ = lean_nat_add(v_size_298_, v___x_318_);
lean_dec(v_size_298_);
lean_inc(v_bkt_313_);
v___x_320_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_320_, 0, v_a_296_);
lean_ctor_set(v___x_320_, 1, v_b_297_);
lean_ctor_set(v___x_320_, 2, v_bkt_313_);
v_buckets_x27_321_ = lean_array_uset(v_buckets_299_, v___x_312_, v___x_320_);
v___x_322_ = lean_unsigned_to_nat(4u);
v___x_323_ = lean_nat_mul(v_size_x27_319_, v___x_322_);
v___x_324_ = lean_unsigned_to_nat(3u);
v___x_325_ = lean_nat_div(v___x_323_, v___x_324_);
lean_dec(v___x_323_);
v___x_326_ = lean_array_get_size(v_buckets_x27_321_);
v___x_327_ = lean_nat_dec_le(v___x_325_, v___x_326_);
lean_dec(v___x_325_);
if (v___x_327_ == 0)
{
lean_object* v_val_328_; lean_object* v___x_330_; 
v_val_328_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__1___redArg(v_buckets_x27_321_);
if (v_isShared_317_ == 0)
{
lean_ctor_set(v___x_316_, 1, v_val_328_);
lean_ctor_set(v___x_316_, 0, v_size_x27_319_);
v___x_330_ = v___x_316_;
goto v_reusejp_329_;
}
else
{
lean_object* v_reuseFailAlloc_331_; 
v_reuseFailAlloc_331_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_331_, 0, v_size_x27_319_);
lean_ctor_set(v_reuseFailAlloc_331_, 1, v_val_328_);
v___x_330_ = v_reuseFailAlloc_331_;
goto v_reusejp_329_;
}
v_reusejp_329_:
{
return v___x_330_;
}
}
else
{
lean_object* v___x_333_; 
if (v_isShared_317_ == 0)
{
lean_ctor_set(v___x_316_, 1, v_buckets_x27_321_);
lean_ctor_set(v___x_316_, 0, v_size_x27_319_);
v___x_333_ = v___x_316_;
goto v_reusejp_332_;
}
else
{
lean_object* v_reuseFailAlloc_334_; 
v_reuseFailAlloc_334_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_334_, 0, v_size_x27_319_);
lean_ctor_set(v_reuseFailAlloc_334_, 1, v_buckets_x27_321_);
v___x_333_ = v_reuseFailAlloc_334_;
goto v_reusejp_332_;
}
v_reusejp_332_:
{
return v___x_333_;
}
}
}
}
else
{
lean_dec(v_b_297_);
lean_dec(v_a_296_);
return v_m_295_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_bindVar___redArg(lean_object* v_fvarId_338_, lean_object* v_a_339_){
_start:
{
lean_object* v___y_341_; uint8_t v___y_342_; lean_object* v___x_343_; lean_object* v_resultLayout_x3f_344_; lean_object* v_vars_345_; lean_object* v_joinPoints_346_; lean_object* v_nextVarId_347_; lean_object* v_nextJpId_348_; lean_object* v___x_350_; uint8_t v_isShared_351_; uint8_t v_isSharedCheck_359_; 
{
struct lean_results_1 _res = l_Lean_IR_ToIR_freshVar___redArg(v_a_339_);
v___y_341_ = _res.v0;
v___y_342_ = _res.v1;
}
v___x_343_ = lean_st_ref_take(v_a_339_);
v_resultLayout_x3f_344_ = lean_ctor_get(v___x_343_, 0);
v_vars_345_ = lean_ctor_get(v___x_343_, 1);
v_joinPoints_346_ = lean_ctor_get(v___x_343_, 2);
v_nextVarId_347_ = lean_ctor_get(v___x_343_, 3);
v_nextJpId_348_ = lean_ctor_get(v___x_343_, 4);
v_isSharedCheck_359_ = !lean_is_exclusive(v___x_343_);
if (v_isSharedCheck_359_ == 0)
{
v___x_350_ = v___x_343_;
v_isShared_351_ = v_isSharedCheck_359_;
goto v_resetjp_349_;
}
else
{
lean_inc(v_nextJpId_348_);
lean_inc(v_nextVarId_347_);
lean_inc(v_joinPoints_346_);
lean_inc(v_vars_345_);
lean_inc(v_resultLayout_x3f_344_);
lean_dec(v___x_343_);
v___x_350_ = lean_box(0);
v_isShared_351_ = v_isSharedCheck_359_;
goto v_resetjp_349_;
}
v_resetjp_349_:
{
lean_object* v___x_352_; lean_object* v___x_353_; lean_object* v___x_355_; 
lean_inc(v___y_341_);
v___x_352_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_352_, 0, v___y_341_);
v___x_353_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0___redArg(v_vars_345_, v_fvarId_338_, v___x_352_);
if (v_isShared_351_ == 0)
{
lean_ctor_set(v___x_350_, 1, v___x_353_);
v___x_355_ = v___x_350_;
goto v_reusejp_354_;
}
else
{
lean_object* v_reuseFailAlloc_358_; 
v_reuseFailAlloc_358_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_358_, 0, v_resultLayout_x3f_344_);
lean_ctor_set(v_reuseFailAlloc_358_, 1, v___x_353_);
lean_ctor_set(v_reuseFailAlloc_358_, 2, v_joinPoints_346_);
lean_ctor_set(v_reuseFailAlloc_358_, 3, v_nextVarId_347_);
lean_ctor_set(v_reuseFailAlloc_358_, 4, v_nextJpId_348_);
v___x_355_ = v_reuseFailAlloc_358_;
goto v_reusejp_354_;
}
v_reusejp_354_:
{
lean_object* v___x_356_; uint8_t v_tag_357_; 
v___x_356_ = lean_st_ref_put(v_a_339_, v___x_355_);
v_tag_357_ = 0;
struct lean_results_1 _res = {v___y_341_, v_tag_357_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_bindVar___redArg___boxed(lean_object* v_fvarId_360_, lean_object* v_a_361_, lean_object* v_a_362_){
_start:
{
lean_object* v_res_363_; 
{
struct lean_results_1 _res = l_Lean_IR_ToIR_bindVar___redArg(v_fvarId_360_, v_a_361_);
v_res_363_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_363_, 0, _res.v0);
}
lean_dec(v_a_361_);
return v_res_363_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_bindVar(lean_object* v_fvarId_364_, lean_object* v_a_365_, lean_object* v_a_366_, lean_object* v_a_367_){
_start:
{
return l_Lean_IR_ToIR_bindVar___redArg(v_fvarId_364_, v_a_365_);
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_bindVar___boxed(lean_object* v_fvarId_371_, lean_object* v_a_372_, lean_object* v_a_373_, lean_object* v_a_374_, lean_object* v_a_375_){
_start:
{
lean_object* v_res_376_; 
{
struct lean_results_1 _res = l_Lean_IR_ToIR_bindVar(v_fvarId_371_, v_a_372_, v_a_373_, v_a_374_);
v_res_376_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_376_, 0, _res.v0);
}
lean_dec(v_a_374_);
lean_dec_ref(v_a_373_);
lean_dec(v_a_372_);
return v_res_376_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0(lean_object* v_00_u03b2_377_, lean_object* v_m_378_, lean_object* v_a_379_, lean_object* v_b_380_){
_start:
{
lean_object* v___x_381_; 
v___x_381_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0___redArg(v_m_378_, v_a_379_, v_b_380_);
return v___x_381_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__0(lean_object* v_00_u03b2_382_, lean_object* v_a_383_, lean_object* v_x_384_){
_start:
{
uint8_t v___x_385_; 
v___x_385_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__0___redArg(v_a_383_, v_x_384_);
return v___x_385_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__0___boxed(lean_object* v_00_u03b2_386_, lean_object* v_a_387_, lean_object* v_x_388_){
_start:
{
uint8_t v_res_389_; lean_object* v_r_390_; 
v_res_389_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__0(v_00_u03b2_386_, v_a_387_, v_x_388_);
lean_dec(v_x_388_);
lean_dec(v_a_387_);
v_r_390_ = lean_box(v_res_389_);
return v_r_390_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__1(lean_object* v_00_u03b2_391_, lean_object* v_data_392_){
_start:
{
lean_object* v___x_393_; 
v___x_393_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__1___redArg(v_data_392_);
return v___x_393_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_394_, lean_object* v_i_395_, lean_object* v_source_396_, lean_object* v_target_397_){
_start:
{
lean_object* v___x_398_; 
v___x_398_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__1_spec__2___redArg(v_i_395_, v_source_396_, v_target_397_);
return v___x_398_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_399_, lean_object* v_x_400_, lean_object* v_x_401_){
_start:
{
lean_object* v___x_402_; 
v___x_402_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__1_spec__2_spec__3___redArg(v_x_400_, v_x_401_);
return v___x_402_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_bindJoinPoint___redArg(lean_object* v_fvarId_403_, lean_object* v_a_404_){
_start:
{
lean_object* v___y_406_; uint8_t v___y_407_; lean_object* v___x_408_; lean_object* v_resultLayout_x3f_409_; lean_object* v_vars_410_; lean_object* v_joinPoints_411_; lean_object* v_nextVarId_412_; lean_object* v_nextJpId_413_; lean_object* v___x_415_; uint8_t v_isShared_416_; uint8_t v_isSharedCheck_423_; 
{
struct lean_results_1 _res = l_Lean_IR_ToIR_freshJP___redArg(v_a_404_);
v___y_406_ = _res.v0;
v___y_407_ = _res.v1;
}
v___x_408_ = lean_st_ref_take(v_a_404_);
v_resultLayout_x3f_409_ = lean_ctor_get(v___x_408_, 0);
v_vars_410_ = lean_ctor_get(v___x_408_, 1);
v_joinPoints_411_ = lean_ctor_get(v___x_408_, 2);
v_nextVarId_412_ = lean_ctor_get(v___x_408_, 3);
v_nextJpId_413_ = lean_ctor_get(v___x_408_, 4);
v_isSharedCheck_423_ = !lean_is_exclusive(v___x_408_);
if (v_isSharedCheck_423_ == 0)
{
v___x_415_ = v___x_408_;
v_isShared_416_ = v_isSharedCheck_423_;
goto v_resetjp_414_;
}
else
{
lean_inc(v_nextJpId_413_);
lean_inc(v_nextVarId_412_);
lean_inc(v_joinPoints_411_);
lean_inc(v_vars_410_);
lean_inc(v_resultLayout_x3f_409_);
lean_dec(v___x_408_);
v___x_415_ = lean_box(0);
v_isShared_416_ = v_isSharedCheck_423_;
goto v_resetjp_414_;
}
v_resetjp_414_:
{
lean_object* v___x_417_; lean_object* v___x_419_; 
lean_inc(v___y_406_);
v___x_417_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0___redArg(v_joinPoints_411_, v_fvarId_403_, v___y_406_);
if (v_isShared_416_ == 0)
{
lean_ctor_set(v___x_415_, 2, v___x_417_);
v___x_419_ = v___x_415_;
goto v_reusejp_418_;
}
else
{
lean_object* v_reuseFailAlloc_422_; 
v_reuseFailAlloc_422_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_422_, 0, v_resultLayout_x3f_409_);
lean_ctor_set(v_reuseFailAlloc_422_, 1, v_vars_410_);
lean_ctor_set(v_reuseFailAlloc_422_, 2, v___x_417_);
lean_ctor_set(v_reuseFailAlloc_422_, 3, v_nextVarId_412_);
lean_ctor_set(v_reuseFailAlloc_422_, 4, v_nextJpId_413_);
v___x_419_ = v_reuseFailAlloc_422_;
goto v_reusejp_418_;
}
v_reusejp_418_:
{
lean_object* v___x_420_; uint8_t v_tag_421_; 
v___x_420_ = lean_st_ref_put(v_a_404_, v___x_419_);
v_tag_421_ = 0;
struct lean_results_1 _res = {v___y_406_, v_tag_421_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_bindJoinPoint___redArg___boxed(lean_object* v_fvarId_424_, lean_object* v_a_425_, lean_object* v_a_426_){
_start:
{
lean_object* v_res_427_; 
{
struct lean_results_1 _res = l_Lean_IR_ToIR_bindJoinPoint___redArg(v_fvarId_424_, v_a_425_);
v_res_427_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_427_, 0, _res.v0);
}
lean_dec(v_a_425_);
return v_res_427_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_bindJoinPoint(lean_object* v_fvarId_428_, lean_object* v_a_429_, lean_object* v_a_430_, lean_object* v_a_431_){
_start:
{
return l_Lean_IR_ToIR_bindJoinPoint___redArg(v_fvarId_428_, v_a_429_);
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_bindJoinPoint___boxed(lean_object* v_fvarId_435_, lean_object* v_a_436_, lean_object* v_a_437_, lean_object* v_a_438_, lean_object* v_a_439_){
_start:
{
lean_object* v_res_440_; 
{
struct lean_results_1 _res = l_Lean_IR_ToIR_bindJoinPoint(v_fvarId_435_, v_a_436_, v_a_437_, v_a_438_);
v_res_440_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_440_, 0, _res.v0);
}
lean_dec(v_a_438_);
lean_dec_ref(v_a_437_);
lean_dec(v_a_436_);
return v_res_440_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_bindErased___redArg(lean_object* v_fvarId_441_, lean_object* v_a_442_){
_start:
{
lean_object* v___x_444_; lean_object* v_resultLayout_x3f_445_; lean_object* v_vars_446_; lean_object* v_joinPoints_447_; lean_object* v_nextVarId_448_; lean_object* v_nextJpId_449_; lean_object* v___x_451_; uint8_t v_isShared_452_; uint8_t v_isSharedCheck_461_; 
v___x_444_ = lean_st_ref_take(v_a_442_);
v_resultLayout_x3f_445_ = lean_ctor_get(v___x_444_, 0);
v_vars_446_ = lean_ctor_get(v___x_444_, 1);
v_joinPoints_447_ = lean_ctor_get(v___x_444_, 2);
v_nextVarId_448_ = lean_ctor_get(v___x_444_, 3);
v_nextJpId_449_ = lean_ctor_get(v___x_444_, 4);
v_isSharedCheck_461_ = !lean_is_exclusive(v___x_444_);
if (v_isSharedCheck_461_ == 0)
{
v___x_451_ = v___x_444_;
v_isShared_452_ = v_isSharedCheck_461_;
goto v_resetjp_450_;
}
else
{
lean_inc(v_nextJpId_449_);
lean_inc(v_nextVarId_448_);
lean_inc(v_joinPoints_447_);
lean_inc(v_vars_446_);
lean_inc(v_resultLayout_x3f_445_);
lean_dec(v___x_444_);
v___x_451_ = lean_box(0);
v_isShared_452_ = v_isSharedCheck_461_;
goto v_resetjp_450_;
}
v_resetjp_450_:
{
lean_object* v___x_453_; lean_object* v___x_454_; lean_object* v___x_455_; lean_object* v___x_457_; 
v___x_453_ = lean_box(0);
v___x_454_ = lean_box(1);
v___x_455_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0___redArg(v_vars_446_, v_fvarId_441_, v___x_454_);
if (v_isShared_452_ == 0)
{
lean_ctor_set(v___x_451_, 1, v___x_455_);
v___x_457_ = v___x_451_;
goto v_reusejp_456_;
}
else
{
lean_object* v_reuseFailAlloc_460_; 
v_reuseFailAlloc_460_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_460_, 0, v_resultLayout_x3f_445_);
lean_ctor_set(v_reuseFailAlloc_460_, 1, v___x_455_);
lean_ctor_set(v_reuseFailAlloc_460_, 2, v_joinPoints_447_);
lean_ctor_set(v_reuseFailAlloc_460_, 3, v_nextVarId_448_);
lean_ctor_set(v_reuseFailAlloc_460_, 4, v_nextJpId_449_);
v___x_457_ = v_reuseFailAlloc_460_;
goto v_reusejp_456_;
}
v_reusejp_456_:
{
lean_object* v___x_458_; uint8_t v_tag_459_; 
v___x_458_ = lean_st_ref_put(v_a_442_, v___x_457_);
v_tag_459_ = 0;
struct lean_results_1 _res = {v___x_453_, v_tag_459_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_bindErased___redArg___boxed(lean_object* v_fvarId_462_, lean_object* v_a_463_, lean_object* v_a_464_){
_start:
{
lean_object* v_res_465_; 
{
struct lean_results_1 _res = l_Lean_IR_ToIR_bindErased___redArg(v_fvarId_462_, v_a_463_);
v_res_465_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_465_, 0, _res.v0);
}
lean_dec(v_a_463_);
return v_res_465_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_bindErased(lean_object* v_fvarId_466_, lean_object* v_a_467_, lean_object* v_a_468_, lean_object* v_a_469_){
_start:
{
return l_Lean_IR_ToIR_bindErased___redArg(v_fvarId_466_, v_a_467_);
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_bindErased___boxed(lean_object* v_fvarId_473_, lean_object* v_a_474_, lean_object* v_a_475_, lean_object* v_a_476_, lean_object* v_a_477_){
_start:
{
lean_object* v_res_478_; 
{
struct lean_results_1 _res = l_Lean_IR_ToIR_bindErased(v_fvarId_473_, v_a_474_, v_a_475_, v_a_476_);
v_res_478_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_478_, 0, _res.v0);
}
lean_dec(v_a_476_);
lean_dec_ref(v_a_475_);
lean_dec(v_a_474_);
return v_res_478_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_addDecl___redArg___lam__0(lean_object* v_addEntryFn_479_, lean_object* v_d_480_, lean_object* v_s_481_){
_start:
{
lean_object* v_importedEntries_482_; lean_object* v_state_483_; lean_object* v___x_485_; uint8_t v_isShared_486_; uint8_t v_isSharedCheck_491_; 
v_importedEntries_482_ = lean_ctor_get(v_s_481_, 0);
v_state_483_ = lean_ctor_get(v_s_481_, 1);
v_isSharedCheck_491_ = !lean_is_exclusive(v_s_481_);
if (v_isSharedCheck_491_ == 0)
{
v___x_485_ = v_s_481_;
v_isShared_486_ = v_isSharedCheck_491_;
goto v_resetjp_484_;
}
else
{
lean_inc(v_state_483_);
lean_inc(v_importedEntries_482_);
lean_dec(v_s_481_);
v___x_485_ = lean_box(0);
v_isShared_486_ = v_isSharedCheck_491_;
goto v_resetjp_484_;
}
v_resetjp_484_:
{
lean_object* v_state_487_; lean_object* v___x_489_; 
v_state_487_ = lean_apply_2(v_addEntryFn_479_, v_state_483_, v_d_480_);
if (v_isShared_486_ == 0)
{
lean_ctor_set(v___x_485_, 1, v_state_487_);
v___x_489_ = v___x_485_;
goto v_reusejp_488_;
}
else
{
lean_object* v_reuseFailAlloc_490_; 
v_reuseFailAlloc_490_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_490_, 0, v_importedEntries_482_);
lean_ctor_set(v_reuseFailAlloc_490_, 1, v_state_487_);
v___x_489_ = v_reuseFailAlloc_490_;
goto v_reusejp_488_;
}
v_reusejp_488_:
{
return v___x_489_;
}
}
}
}
static lean_object* _init_l_Lean_IR_ToIR_addDecl___redArg___closed__0(void){
_start:
{
lean_object* v___x_492_; 
v___x_492_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_492_;
}
}
static lean_object* _init_l_Lean_IR_ToIR_addDecl___redArg___closed__1(void){
_start:
{
lean_object* v___x_493_; lean_object* v___x_494_; 
v___x_493_ = lean_obj_once(&l_Lean_IR_ToIR_addDecl___redArg___closed__0, &l_Lean_IR_ToIR_addDecl___redArg___closed__0_once, _init_l_Lean_IR_ToIR_addDecl___redArg___closed__0);
v___x_494_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_494_, 0, v___x_493_);
return v___x_494_;
}
}
static lean_object* _init_l_Lean_IR_ToIR_addDecl___redArg___closed__2(void){
_start:
{
lean_object* v___x_495_; lean_object* v___x_496_; 
v___x_495_ = lean_obj_once(&l_Lean_IR_ToIR_addDecl___redArg___closed__1, &l_Lean_IR_ToIR_addDecl___redArg___closed__1_once, _init_l_Lean_IR_ToIR_addDecl___redArg___closed__1);
v___x_496_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_496_, 0, v___x_495_);
lean_ctor_set(v___x_496_, 1, v___x_495_);
return v___x_496_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_addDecl___redArg(lean_object* v_d_497_, lean_object* v_a_498_){
_start:
{
lean_object* v___x_500_; lean_object* v_env_501_; lean_object* v_nextMacroScope_502_; lean_object* v_ngen_503_; lean_object* v_auxDeclNGen_504_; lean_object* v_traceState_505_; lean_object* v_recordedDeps_506_; lean_object* v_messages_507_; lean_object* v_infoState_508_; lean_object* v_snapshotTasks_509_; lean_object* v___x_511_; uint8_t v_isShared_512_; uint8_t v_isSharedCheck_533_; 
v___x_500_ = lean_st_ref_take(v_a_498_);
v_env_501_ = lean_ctor_get(v___x_500_, 0);
v_nextMacroScope_502_ = lean_ctor_get(v___x_500_, 1);
v_ngen_503_ = lean_ctor_get(v___x_500_, 2);
v_auxDeclNGen_504_ = lean_ctor_get(v___x_500_, 3);
v_traceState_505_ = lean_ctor_get(v___x_500_, 4);
v_recordedDeps_506_ = lean_ctor_get(v___x_500_, 6);
v_messages_507_ = lean_ctor_get(v___x_500_, 7);
v_infoState_508_ = lean_ctor_get(v___x_500_, 8);
v_snapshotTasks_509_ = lean_ctor_get(v___x_500_, 9);
v_isSharedCheck_533_ = !lean_is_exclusive(v___x_500_);
if (v_isSharedCheck_533_ == 0)
{
lean_object* v_unused_534_; 
v_unused_534_ = lean_ctor_get(v___x_500_, 5);
lean_dec(v_unused_534_);
v___x_511_ = v___x_500_;
v_isShared_512_ = v_isSharedCheck_533_;
goto v_resetjp_510_;
}
else
{
lean_inc(v_snapshotTasks_509_);
lean_inc(v_infoState_508_);
lean_inc(v_messages_507_);
lean_inc(v_recordedDeps_506_);
lean_inc(v_traceState_505_);
lean_inc(v_auxDeclNGen_504_);
lean_inc(v_ngen_503_);
lean_inc(v_nextMacroScope_502_);
lean_inc(v_env_501_);
lean_dec(v___x_500_);
v___x_511_ = lean_box(0);
v_isShared_512_ = v_isSharedCheck_533_;
goto v_resetjp_510_;
}
v_resetjp_510_:
{
lean_object* v___x_513_; lean_object* v_toEnvExtension_514_; lean_object* v_addEntryFn_515_; lean_object* v_asyncMode_516_; uint8_t v_logWrites_517_; lean_object* v___x_518_; lean_object* v___y_520_; lean_object* v___f_527_; lean_object* v___x_528_; uint8_t v___x_529_; 
v___x_513_ = l_Lean_IR_declMapExt;
v_toEnvExtension_514_ = lean_ctor_get(v___x_513_, 0);
v_addEntryFn_515_ = lean_ctor_get(v___x_513_, 3);
v_asyncMode_516_ = lean_ctor_get(v_toEnvExtension_514_, 2);
v_logWrites_517_ = lean_ctor_get_uint8(v_toEnvExtension_514_, sizeof(void*)*6);
v___x_518_ = lean_box(0);
lean_inc(v_addEntryFn_515_);
v___f_527_ = lean_alloc_closure((void*)(l_Lean_IR_ToIR_addDecl___redArg___lam__0), 3, 2);
lean_closure_set(v___f_527_, 0, v_addEntryFn_515_);
lean_closure_set(v___f_527_, 1, v_d_497_);
v___x_528_ = lean_box(0);
v___x_529_ = 1;
if (v_logWrites_517_ == 0)
{
lean_object* v___x_530_; 
lean_inc_ref(v_toEnvExtension_514_);
v___x_530_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_514_, v_env_501_, v___f_527_, v_asyncMode_516_, v___x_528_, v___x_529_);
v___y_520_ = v___x_530_;
goto v___jp_519_;
}
else
{
lean_object* v___x_531_; lean_object* v___x_532_; 
lean_inc_ref_n(v_toEnvExtension_514_, 2);
v___x_531_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_514_, v_env_501_);
lean_dec_ref(v_env_501_);
v___x_532_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_514_, v___x_531_, v___f_527_, v_asyncMode_516_, v___x_528_, v___x_529_);
v___y_520_ = v___x_532_;
goto v___jp_519_;
}
v___jp_519_:
{
lean_object* v___x_521_; lean_object* v___x_523_; 
v___x_521_ = lean_obj_once(&l_Lean_IR_ToIR_addDecl___redArg___closed__2, &l_Lean_IR_ToIR_addDecl___redArg___closed__2_once, _init_l_Lean_IR_ToIR_addDecl___redArg___closed__2);
if (v_isShared_512_ == 0)
{
lean_ctor_set(v___x_511_, 5, v___x_521_);
lean_ctor_set(v___x_511_, 0, v___y_520_);
v___x_523_ = v___x_511_;
goto v_reusejp_522_;
}
else
{
lean_object* v_reuseFailAlloc_526_; 
v_reuseFailAlloc_526_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_526_, 0, v___y_520_);
lean_ctor_set(v_reuseFailAlloc_526_, 1, v_nextMacroScope_502_);
lean_ctor_set(v_reuseFailAlloc_526_, 2, v_ngen_503_);
lean_ctor_set(v_reuseFailAlloc_526_, 3, v_auxDeclNGen_504_);
lean_ctor_set(v_reuseFailAlloc_526_, 4, v_traceState_505_);
lean_ctor_set(v_reuseFailAlloc_526_, 5, v___x_521_);
lean_ctor_set(v_reuseFailAlloc_526_, 6, v_recordedDeps_506_);
lean_ctor_set(v_reuseFailAlloc_526_, 7, v_messages_507_);
lean_ctor_set(v_reuseFailAlloc_526_, 8, v_infoState_508_);
lean_ctor_set(v_reuseFailAlloc_526_, 9, v_snapshotTasks_509_);
v___x_523_ = v_reuseFailAlloc_526_;
goto v_reusejp_522_;
}
v_reusejp_522_:
{
lean_object* v___x_524_; uint8_t v_tag_525_; 
v___x_524_ = lean_st_ref_put(v_a_498_, v___x_523_);
v_tag_525_ = 0;
struct lean_results_1 _res = {v___x_518_, v_tag_525_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_addDecl___redArg___boxed(lean_object* v_d_535_, lean_object* v_a_536_, lean_object* v_a_537_){
_start:
{
lean_object* v_res_538_; 
{
struct lean_results_1 _res = l_Lean_IR_ToIR_addDecl___redArg(v_d_535_, v_a_536_);
v_res_538_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_538_, 0, _res.v0);
}
lean_dec(v_a_536_);
return v_res_538_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_addDecl(lean_object* v_d_539_, lean_object* v_a_540_, lean_object* v_a_541_, lean_object* v_a_542_){
_start:
{
return l_Lean_IR_ToIR_addDecl___redArg(v_d_539_, v_a_542_);
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_addDecl___boxed(lean_object* v_d_546_, lean_object* v_a_547_, lean_object* v_a_548_, lean_object* v_a_549_, lean_object* v_a_550_){
_start:
{
lean_object* v_res_551_; 
{
struct lean_results_1 _res = l_Lean_IR_ToIR_addDecl(v_d_546_, v_a_547_, v_a_548_, v_a_549_);
v_res_551_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_551_, 0, _res.v0);
}
lean_dec(v_a_549_);
lean_dec_ref(v_a_548_);
lean_dec(v_a_547_);
return v_res_551_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_getDeclModule___redArg(lean_object* v_fn_552_, lean_object* v_a_553_){
_start:
{
lean_object* v___x_555_; lean_object* v___x_556_; lean_object* v_env_557_; lean_object* v___x_558_; 
v___x_555_ = lean_box(0);
v___x_556_ = lean_st_ref_get(v_a_553_);
v_env_557_ = lean_ctor_get(v___x_556_, 0);
lean_inc_ref(v_env_557_);
lean_dec(v___x_556_);
v___x_558_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_557_, v_fn_552_);
if (!lean_is_scalar(v___x_558_))
{
lean_object* v_val_561_; lean_object* v___x_562_; lean_object* v_moduleNames_563_; lean_object* v___x_564_; uint8_t v_tag_565_; 
v_val_561_ = lean_ctor_get(v___x_558_, 0);
lean_inc(v_val_561_);
lean_dec_ref_known(v___x_558_, 1);
v___x_562_ = l_Lean_Environment_header(v_env_557_);
lean_dec_ref(v_env_557_);
v_moduleNames_563_ = lean_ctor_get(v___x_562_, 4);
lean_inc_ref(v_moduleNames_563_);
lean_dec_ref(v___x_562_);
v___x_564_ = lean_array_get(v___x_555_, v_moduleNames_563_, v_val_561_);
lean_dec(v_val_561_);
lean_dec_ref(v_moduleNames_563_);
v_tag_565_ = 0;
struct lean_results_1 _res = {v___x_564_, v_tag_565_};
return _res;
}
else
{
lean_object* v___x_559_; uint8_t v_tag_560_; 
v___x_559_ = l_Lean_Environment_mainModule(v_env_557_);
lean_dec_ref(v_env_557_);
v_tag_560_ = 0;
struct lean_results_1 _res = {v___x_559_, v_tag_560_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_getDeclModule___redArg___boxed(lean_object* v_fn_566_, lean_object* v_a_567_, lean_object* v_a_568_){
_start:
{
lean_object* v_res_569_; 
{
struct lean_results_1 _res = l_Lean_IR_ToIR_getDeclModule___redArg(v_fn_566_, v_a_567_);
v_res_569_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_569_, 0, _res.v0);
}
lean_dec(v_a_567_);
lean_dec(v_fn_566_);
return v_res_569_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_getDeclModule(lean_object* v_fn_570_, lean_object* v_a_571_, lean_object* v_a_572_, lean_object* v_a_573_){
_start:
{
return l_Lean_IR_ToIR_getDeclModule___redArg(v_fn_570_, v_a_573_);
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_getDeclModule___boxed(lean_object* v_fn_577_, lean_object* v_a_578_, lean_object* v_a_579_, lean_object* v_a_580_, lean_object* v_a_581_){
_start:
{
lean_object* v_res_582_; 
{
struct lean_results_1 _res = l_Lean_IR_ToIR_getDeclModule(v_fn_577_, v_a_578_, v_a_579_, v_a_580_);
v_res_582_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_582_, 0, _res.v0);
}
lean_dec(v_a_580_);
lean_dec_ref(v_a_579_);
lean_dec(v_a_578_);
lean_dec(v_fn_577_);
return v_res_582_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLitValue(lean_object* v_v_583_){
_start:
{
switch(lean_ptr_tag(v_v_583_))
{
case 0:
{
lean_object* v_val_584_; lean_object* v___x_586_; uint8_t v_isShared_587_; uint8_t v_isSharedCheck_598_; 
v_val_584_ = lean_ctor_get(v_v_583_, 0);
v_isSharedCheck_598_ = !lean_is_exclusive(v_v_583_);
if (v_isSharedCheck_598_ == 0)
{
v___x_586_ = v_v_583_;
v_isShared_587_ = v_isSharedCheck_598_;
goto v_resetjp_585_;
}
else
{
lean_inc(v_val_584_);
lean_dec(v_v_583_);
v___x_586_ = lean_box(0);
v_isShared_587_ = v_isSharedCheck_598_;
goto v_resetjp_585_;
}
v_resetjp_585_:
{
lean_object* v___y_589_; lean_object* v___x_594_; uint8_t v___x_595_; 
v___x_594_ = lean_uint64_to_nat(4294967296ULL);
v___x_595_ = lean_nat_dec_lt(v_val_584_, v___x_594_);
lean_dec(v___x_594_);
if (v___x_595_ == 0)
{
lean_object* v___x_596_; 
v___x_596_ = lean_box(8);
v___y_589_ = v___x_596_;
goto v___jp_588_;
}
else
{
lean_object* v___x_597_; 
v___x_597_ = lean_box(12);
v___y_589_ = v___x_597_;
goto v___jp_588_;
}
v___jp_588_:
{
lean_object* v___x_591_; 
if (v_isShared_587_ == 0)
{
v___x_591_ = v___x_586_;
goto v_reusejp_590_;
}
else
{
lean_object* v_reuseFailAlloc_593_; 
v_reuseFailAlloc_593_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_593_, 0, v_val_584_);
v___x_591_ = v_reuseFailAlloc_593_;
goto v_reusejp_590_;
}
v_reusejp_590_:
{
lean_object* v___x_592_; 
lean_inc(v___y_589_);
v___x_592_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_592_, 0, v___x_591_);
lean_ctor_set(v___x_592_, 1, v___y_589_);
return v___x_592_;
}
}
}
}
case 1:
{
lean_object* v_val_599_; lean_object* v___x_601_; uint8_t v_isShared_602_; uint8_t v_isSharedCheck_608_; 
v_val_599_ = lean_ctor_get(v_v_583_, 0);
v_isSharedCheck_608_ = !lean_is_exclusive(v_v_583_);
if (v_isSharedCheck_608_ == 0)
{
v___x_601_ = v_v_583_;
v_isShared_602_ = v_isSharedCheck_608_;
goto v_resetjp_600_;
}
else
{
lean_inc(v_val_599_);
lean_dec(v_v_583_);
v___x_601_ = lean_box(0);
v_isShared_602_ = v_isSharedCheck_608_;
goto v_resetjp_600_;
}
v_resetjp_600_:
{
lean_object* v___x_604_; 
if (v_isShared_602_ == 0)
{
v___x_604_ = v___x_601_;
goto v_reusejp_603_;
}
else
{
lean_object* v_reuseFailAlloc_607_; 
v_reuseFailAlloc_607_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_607_, 0, v_val_599_);
v___x_604_ = v_reuseFailAlloc_607_;
goto v_reusejp_603_;
}
v_reusejp_603_:
{
lean_object* v___x_605_; lean_object* v___x_606_; 
v___x_605_ = lean_box(7);
v___x_606_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_606_, 0, v___x_604_);
lean_ctor_set(v___x_606_, 1, v___x_605_);
return v___x_606_;
}
}
}
case 2:
{
uint8_t v_val_609_; lean_object* v___x_610_; lean_object* v___x_611_; lean_object* v___x_612_; lean_object* v___x_613_; 
v_val_609_ = lean_ctor_get_uint8(v_v_583_, 0);
lean_dec_ref_known(v_v_583_, 0);
v___x_610_ = lean_uint8_to_nat(v_val_609_);
v___x_611_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_611_, 0, v___x_610_);
v___x_612_ = lean_box(1);
v___x_613_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_613_, 0, v___x_611_);
lean_ctor_set(v___x_613_, 1, v___x_612_);
return v___x_613_;
}
case 3:
{
uint16_t v_val_614_; lean_object* v___x_615_; lean_object* v___x_616_; lean_object* v___x_617_; lean_object* v___x_618_; 
v_val_614_ = lean_ctor_get_uint16(v_v_583_, 0);
lean_dec_ref_known(v_v_583_, 0);
v___x_615_ = lean_uint16_to_nat(v_val_614_);
v___x_616_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_616_, 0, v___x_615_);
v___x_617_ = lean_box(2);
v___x_618_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_618_, 0, v___x_616_);
lean_ctor_set(v___x_618_, 1, v___x_617_);
return v___x_618_;
}
case 4:
{
uint32_t v_val_619_; lean_object* v___x_620_; lean_object* v___x_621_; lean_object* v___x_622_; lean_object* v___x_623_; 
v_val_619_ = lean_ctor_get_uint32(v_v_583_, 0);
lean_dec_ref_known(v_v_583_, 0);
v___x_620_ = lean_uint32_to_nat(v_val_619_);
v___x_621_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_621_, 0, v___x_620_);
v___x_622_ = lean_box(3);
v___x_623_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_623_, 0, v___x_621_);
lean_ctor_set(v___x_623_, 1, v___x_622_);
return v___x_623_;
}
case 5:
{
uint64_t v_val_624_; lean_object* v___x_625_; lean_object* v___x_626_; lean_object* v___x_627_; lean_object* v___x_628_; 
v_val_624_ = lean_ctor_get_uint64(v_v_583_, 0);
lean_dec_ref_known(v_v_583_, 0);
v___x_625_ = lean_uint64_to_nat(v_val_624_);
v___x_626_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_626_, 0, v___x_625_);
v___x_627_ = lean_box(4);
v___x_628_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_628_, 0, v___x_626_);
lean_ctor_set(v___x_628_, 1, v___x_627_);
return v___x_628_;
}
case 6:
{
uint64_t v_val_629_; lean_object* v___x_630_; lean_object* v___x_631_; lean_object* v___x_632_; lean_object* v___x_633_; 
v_val_629_ = lean_ctor_get_uint64(v_v_583_, 0);
lean_dec_ref_known(v_v_583_, 0);
v___x_630_ = lean_uint64_to_nat(v_val_629_);
v___x_631_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_631_, 0, v___x_630_);
v___x_632_ = lean_box(5);
v___x_633_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_633_, 0, v___x_631_);
lean_ctor_set(v___x_633_, 1, v___x_632_);
return v___x_633_;
}
case 7:
{
lean_object* v_val_634_; lean_object* v___x_636_; uint8_t v_isShared_637_; uint8_t v_isSharedCheck_643_; 
v_val_634_ = lean_ctor_get(v_v_583_, 0);
v_isSharedCheck_643_ = !lean_is_exclusive(v_v_583_);
if (v_isSharedCheck_643_ == 0)
{
v___x_636_ = v_v_583_;
v_isShared_637_ = v_isSharedCheck_643_;
goto v_resetjp_635_;
}
else
{
lean_inc(v_val_634_);
lean_dec(v_v_583_);
v___x_636_ = lean_box(0);
v_isShared_637_ = v_isSharedCheck_643_;
goto v_resetjp_635_;
}
v_resetjp_635_:
{
lean_object* v___x_639_; 
if (v_isShared_637_ == 0)
{
lean_ctor_set_tag(v___x_636_, 2);
v___x_639_ = v___x_636_;
goto v_reusejp_638_;
}
else
{
lean_object* v_reuseFailAlloc_642_; 
v_reuseFailAlloc_642_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_642_, 0, v_val_634_);
v___x_639_ = v_reuseFailAlloc_642_;
goto v_reusejp_638_;
}
v_reusejp_638_:
{
lean_object* v___x_640_; lean_object* v___x_641_; 
v___x_640_ = lean_box(7);
v___x_641_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_641_, 0, v___x_639_);
lean_ctor_set(v___x_641_, 1, v___x_640_);
return v___x_641_;
}
}
}
case 8:
{
uint64_t v_bits_644_; lean_object* v___x_646_; uint8_t v_isShared_647_; uint8_t v_isSharedCheck_653_; 
v_bits_644_ = lean_ctor_get_uint64(v_v_583_, 0);
v_isSharedCheck_653_ = !lean_is_exclusive(v_v_583_);
if (v_isSharedCheck_653_ == 0)
{
v___x_646_ = v_v_583_;
v_isShared_647_ = v_isSharedCheck_653_;
goto v_resetjp_645_;
}
else
{
lean_dec(v_v_583_);
v___x_646_ = lean_box(0);
v_isShared_647_ = v_isSharedCheck_653_;
goto v_resetjp_645_;
}
v_resetjp_645_:
{
lean_object* v___x_649_; 
if (v_isShared_647_ == 0)
{
lean_ctor_set_tag(v___x_646_, 3);
v___x_649_ = v___x_646_;
goto v_reusejp_648_;
}
else
{
lean_object* v_reuseFailAlloc_652_; 
v_reuseFailAlloc_652_ = lean_alloc_ctor(3, 0, 8);
lean_ctor_set_uint64(v_reuseFailAlloc_652_, 0, v_bits_644_);
v___x_649_ = v_reuseFailAlloc_652_;
goto v_reusejp_648_;
}
v_reusejp_648_:
{
lean_object* v___x_650_; lean_object* v___x_651_; 
v___x_650_ = lean_box(0);
v___x_651_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_651_, 0, v___x_649_);
lean_ctor_set(v___x_651_, 1, v___x_650_);
return v___x_651_;
}
}
}
case 9:
{
uint32_t v_bits_654_; lean_object* v___x_656_; uint8_t v_isShared_657_; uint8_t v_isSharedCheck_663_; 
v_bits_654_ = lean_ctor_get_uint32(v_v_583_, 0);
v_isSharedCheck_663_ = !lean_is_exclusive(v_v_583_);
if (v_isSharedCheck_663_ == 0)
{
v___x_656_ = v_v_583_;
v_isShared_657_ = v_isSharedCheck_663_;
goto v_resetjp_655_;
}
else
{
lean_dec(v_v_583_);
v___x_656_ = lean_box(0);
v_isShared_657_ = v_isSharedCheck_663_;
goto v_resetjp_655_;
}
v_resetjp_655_:
{
lean_object* v___x_659_; 
if (v_isShared_657_ == 0)
{
lean_ctor_set_tag(v___x_656_, 4);
v___x_659_ = v___x_656_;
goto v_reusejp_658_;
}
else
{
lean_object* v_reuseFailAlloc_662_; 
v_reuseFailAlloc_662_ = lean_alloc_ctor(4, 0, 4);
lean_ctor_set_uint32(v_reuseFailAlloc_662_, 0, v_bits_654_);
v___x_659_ = v_reuseFailAlloc_662_;
goto v_reusejp_658_;
}
v_reusejp_658_:
{
lean_object* v___x_660_; lean_object* v___x_661_; 
v___x_660_ = lean_box(9);
v___x_661_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_661_, 0, v___x_659_);
lean_ctor_set(v___x_661_, 1, v___x_660_);
return v___x_661_;
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_lowerArg___redArg(lean_object* v_a_664_, lean_object* v_a_665_){
_start:
{
if (!lean_is_scalar(v_a_664_))
{
lean_object* v_fvarId_669_; 
v_fvarId_669_ = lean_ctor_get(v_a_664_, 0);
return l_Lean_IR_ToIR_getFVarValue___redArg(v_fvarId_669_, v_a_665_);
}
else
{
lean_object* v___x_667_; uint8_t v_tag_668_; 
v___x_667_ = lean_box(1);
v_tag_668_ = 0;
struct lean_results_1 _res = {v___x_667_, v_tag_668_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerArg___redArg___boxed(lean_object* v_a_672_, lean_object* v_a_673_, lean_object* v_a_674_){
_start:
{
lean_object* v_res_675_; 
{
struct lean_results_1 _res = l_Lean_IR_ToIR_lowerArg___redArg(v_a_672_, v_a_673_);
v_res_675_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_675_, 0, _res.v0);
}
lean_dec(v_a_673_);
lean_dec(v_a_672_);
return v_res_675_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_lowerArg(lean_object* v_a_676_, lean_object* v_a_677_, lean_object* v_a_678_, lean_object* v_a_679_){
_start:
{
return l_Lean_IR_ToIR_lowerArg___redArg(v_a_676_, v_a_677_);
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerArg___boxed(lean_object* v_a_683_, lean_object* v_a_684_, lean_object* v_a_685_, lean_object* v_a_686_, lean_object* v_a_687_){
_start:
{
lean_object* v_res_688_; 
{
struct lean_results_1 _res = l_Lean_IR_ToIR_lowerArg(v_a_683_, v_a_684_, v_a_685_, v_a_686_);
v_res_688_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_688_, 0, _res.v0);
}
lean_dec(v_a_686_);
lean_dec_ref(v_a_685_);
lean_dec(v_a_684_);
lean_dec(v_a_683_);
return v_res_688_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_lowerParam___redArg(lean_object* v_p_689_, lean_object* v_a_690_){
_start:
{
lean_object* v_fvarId_692_; lean_object* v_type_693_; uint8_t v_borrow_694_; lean_object* v___y_695_; uint8_t v___y_696_; lean_object* v___x_697_; uint8_t v___y_699_; 
v_fvarId_692_ = lean_ctor_get(v_p_689_, 0);
lean_inc(v_fvarId_692_);
v_type_693_ = lean_ctor_get(v_p_689_, 2);
lean_inc_ref(v_type_693_);
v_borrow_694_ = lean_ctor_get_uint8(v_p_689_, sizeof(void*)*3);
lean_dec_ref(v_p_689_);
{
struct lean_results_1 _res = l_Lean_IR_ToIR_bindVar___redArg(v_fvarId_692_, v_a_690_);
v___y_695_ = _res.v0;
v___y_696_ = _res.v1;
}
v___x_697_ = l_Lean_IR_toIRType(v_type_693_);
lean_dec_ref(v_type_693_);
if (v_borrow_694_ == 0)
{
v___y_699_ = v_borrow_694_;
goto v___jp_698_;
}
else
{
uint8_t v___x_702_; 
v___x_702_ = l_Lean_IR_IRType_isScalar(v___x_697_);
if (v___x_702_ == 0)
{
v___y_699_ = v_borrow_694_;
goto v___jp_698_;
}
else
{
uint8_t v___x_703_; 
v___x_703_ = 0;
v___y_699_ = v___x_703_;
goto v___jp_698_;
}
}
v___jp_698_:
{
lean_object* v___x_700_; uint8_t v_tag_701_; 
v___x_700_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_700_, 0, v___y_695_);
lean_ctor_set(v___x_700_, 1, v___x_697_);
lean_ctor_set_uint8(v___x_700_, sizeof(void*)*2, v___y_699_);
v_tag_701_ = 0;
struct lean_results_1 _res = {v___x_700_, v_tag_701_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerParam___redArg___boxed(lean_object* v_p_704_, lean_object* v_a_705_, lean_object* v_a_706_){
_start:
{
lean_object* v_res_707_; 
{
struct lean_results_1 _res = l_Lean_IR_ToIR_lowerParam___redArg(v_p_704_, v_a_705_);
v_res_707_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_707_, 0, _res.v0);
}
lean_dec(v_a_705_);
return v_res_707_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_lowerParam(lean_object* v_p_708_, lean_object* v_a_709_, lean_object* v_a_710_, lean_object* v_a_711_){
_start:
{
return l_Lean_IR_ToIR_lowerParam___redArg(v_p_708_, v_a_709_);
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerParam___boxed(lean_object* v_p_715_, lean_object* v_a_716_, lean_object* v_a_717_, lean_object* v_a_718_, lean_object* v_a_719_){
_start:
{
lean_object* v_res_720_; 
{
struct lean_results_1 _res = l_Lean_IR_ToIR_lowerParam(v_p_715_, v_a_716_, v_a_717_, v_a_718_);
v_res_720_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_720_, 0, _res.v0);
}
lean_dec(v_a_718_);
lean_dec_ref(v_a_717_);
lean_dec(v_a_716_);
return v_res_720_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerCtorInfo(lean_object* v_i_721_){
_start:
{
lean_object* v_name_722_; lean_object* v_cidx_723_; lean_object* v_size_724_; lean_object* v_usize_725_; lean_object* v_ssize_726_; lean_object* v___x_728_; uint8_t v_isShared_729_; uint8_t v_isSharedCheck_733_; 
v_name_722_ = lean_ctor_get(v_i_721_, 0);
v_cidx_723_ = lean_ctor_get(v_i_721_, 1);
v_size_724_ = lean_ctor_get(v_i_721_, 2);
v_usize_725_ = lean_ctor_get(v_i_721_, 3);
v_ssize_726_ = lean_ctor_get(v_i_721_, 4);
v_isSharedCheck_733_ = !lean_is_exclusive(v_i_721_);
if (v_isSharedCheck_733_ == 0)
{
v___x_728_ = v_i_721_;
v_isShared_729_ = v_isSharedCheck_733_;
goto v_resetjp_727_;
}
else
{
lean_inc(v_ssize_726_);
lean_inc(v_usize_725_);
lean_inc(v_size_724_);
lean_inc(v_cidx_723_);
lean_inc(v_name_722_);
lean_dec(v_i_721_);
v___x_728_ = lean_box(0);
v_isShared_729_ = v_isSharedCheck_733_;
goto v_resetjp_727_;
}
v_resetjp_727_:
{
lean_object* v___x_731_; 
if (v_isShared_729_ == 0)
{
v___x_731_ = v___x_728_;
goto v_reusejp_730_;
}
else
{
lean_object* v_reuseFailAlloc_732_; 
v_reuseFailAlloc_732_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_732_, 0, v_name_722_);
lean_ctor_set(v_reuseFailAlloc_732_, 1, v_cidx_723_);
lean_ctor_set(v_reuseFailAlloc_732_, 2, v_size_724_);
lean_ctor_set(v_reuseFailAlloc_732_, 3, v_usize_725_);
lean_ctor_set(v_reuseFailAlloc_732_, 4, v_ssize_726_);
v___x_731_ = v_reuseFailAlloc_732_;
goto v_reusejp_730_;
}
v_reusejp_730_:
{
return v___x_731_;
}
}
}
}
static lean_object* _init_l_panic___at___00Lean_IR_ToIR_lowerReturnValues_spec__2___closed__0(void){
_start:
{
lean_object* v___x_734_; 
v___x_734_ = l_instMonadEIO___redArg();
return v___x_734_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_IR_ToIR_lowerReturnValues_spec__2(lean_object* v_msg_737_, lean_object* v___y_738_, lean_object* v___y_739_, lean_object* v___y_740_){
_start:
{
lean_object* v___x_742_; lean_object* v___x_743_; lean_object* v_toApplicative_744_; lean_object* v___x_746_; uint8_t v_isShared_747_; uint8_t v_isSharedCheck_776_; 
v___x_742_ = lean_obj_once(&l_panic___at___00Lean_IR_ToIR_lowerReturnValues_spec__2___closed__0, &l_panic___at___00Lean_IR_ToIR_lowerReturnValues_spec__2___closed__0_once, _init_l_panic___at___00Lean_IR_ToIR_lowerReturnValues_spec__2___closed__0);
v___x_743_ = l_StateRefT_x27_instMonad___redArg(v___x_742_);
v_toApplicative_744_ = lean_ctor_get(v___x_743_, 0);
v_isSharedCheck_776_ = !lean_is_exclusive(v___x_743_);
if (v_isSharedCheck_776_ == 0)
{
lean_object* v_unused_777_; 
v_unused_777_ = lean_ctor_get(v___x_743_, 1);
lean_dec(v_unused_777_);
v___x_746_ = v___x_743_;
v_isShared_747_ = v_isSharedCheck_776_;
goto v_resetjp_745_;
}
else
{
lean_inc(v_toApplicative_744_);
lean_dec(v___x_743_);
v___x_746_ = lean_box(0);
v_isShared_747_ = v_isSharedCheck_776_;
goto v_resetjp_745_;
}
v_resetjp_745_:
{
lean_object* v_toFunctor_748_; lean_object* v_toSeq_749_; lean_object* v_toSeqLeft_750_; lean_object* v_toSeqRight_751_; lean_object* v___x_753_; uint8_t v_isShared_754_; uint8_t v_isSharedCheck_774_; 
v_toFunctor_748_ = lean_ctor_get(v_toApplicative_744_, 0);
v_toSeq_749_ = lean_ctor_get(v_toApplicative_744_, 2);
v_toSeqLeft_750_ = lean_ctor_get(v_toApplicative_744_, 3);
v_toSeqRight_751_ = lean_ctor_get(v_toApplicative_744_, 4);
v_isSharedCheck_774_ = !lean_is_exclusive(v_toApplicative_744_);
if (v_isSharedCheck_774_ == 0)
{
lean_object* v_unused_775_; 
v_unused_775_ = lean_ctor_get(v_toApplicative_744_, 1);
lean_dec(v_unused_775_);
v___x_753_ = v_toApplicative_744_;
v_isShared_754_ = v_isSharedCheck_774_;
goto v_resetjp_752_;
}
else
{
lean_inc(v_toSeqRight_751_);
lean_inc(v_toSeqLeft_750_);
lean_inc(v_toSeq_749_);
lean_inc(v_toFunctor_748_);
lean_dec(v_toApplicative_744_);
v___x_753_ = lean_box(0);
v_isShared_754_ = v_isSharedCheck_774_;
goto v_resetjp_752_;
}
v_resetjp_752_:
{
lean_object* v___f_755_; lean_object* v___f_756_; lean_object* v___f_757_; lean_object* v___f_758_; lean_object* v___x_759_; lean_object* v___f_760_; lean_object* v___f_761_; lean_object* v___f_762_; lean_object* v___x_764_; 
v___f_755_ = ((lean_object*)(l_panic___at___00Lean_IR_ToIR_lowerReturnValues_spec__2___closed__1));
v___f_756_ = ((lean_object*)(l_panic___at___00Lean_IR_ToIR_lowerReturnValues_spec__2___closed__2));
lean_inc_ref(v_toFunctor_748_);
v___f_757_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_757_, 0, v_toFunctor_748_);
v___f_758_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_758_, 0, v_toFunctor_748_);
v___x_759_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_759_, 0, v___f_757_);
lean_ctor_set(v___x_759_, 1, v___f_758_);
v___f_760_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_760_, 0, v_toSeqRight_751_);
v___f_761_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_761_, 0, v_toSeqLeft_750_);
v___f_762_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_762_, 0, v_toSeq_749_);
if (v_isShared_754_ == 0)
{
lean_ctor_set(v___x_753_, 4, v___f_760_);
lean_ctor_set(v___x_753_, 3, v___f_761_);
lean_ctor_set(v___x_753_, 2, v___f_762_);
lean_ctor_set(v___x_753_, 1, v___f_755_);
lean_ctor_set(v___x_753_, 0, v___x_759_);
v___x_764_ = v___x_753_;
goto v_reusejp_763_;
}
else
{
lean_object* v_reuseFailAlloc_773_; 
v_reuseFailAlloc_773_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_773_, 0, v___x_759_);
lean_ctor_set(v_reuseFailAlloc_773_, 1, v___f_755_);
lean_ctor_set(v_reuseFailAlloc_773_, 2, v___f_762_);
lean_ctor_set(v_reuseFailAlloc_773_, 3, v___f_761_);
lean_ctor_set(v_reuseFailAlloc_773_, 4, v___f_760_);
v___x_764_ = v_reuseFailAlloc_773_;
goto v_reusejp_763_;
}
v_reusejp_763_:
{
lean_object* v___x_766_; 
if (v_isShared_747_ == 0)
{
lean_ctor_set(v___x_746_, 1, v___f_756_);
lean_ctor_set(v___x_746_, 0, v___x_764_);
v___x_766_ = v___x_746_;
goto v_reusejp_765_;
}
else
{
lean_object* v_reuseFailAlloc_772_; 
v_reuseFailAlloc_772_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_772_, 0, v___x_764_);
lean_ctor_set(v_reuseFailAlloc_772_, 1, v___f_756_);
v___x_766_ = v_reuseFailAlloc_772_;
goto v_reusejp_765_;
}
v_reusejp_765_:
{
lean_object* v___x_767_; lean_object* v___x_768_; lean_object* v___x_769_; lean_object* v___x_2299__overap_770_; lean_object* v___x_771_; 
v___x_767_ = l_StateRefT_x27_instMonad___redArg(v___x_766_);
v___x_768_ = l_Lean_IR_instInhabitedFnBody_default__1;
v___x_769_ = l_instInhabitedOfMonad___redArg(v___x_767_, v___x_768_);
v___x_2299__overap_770_ = lean_panic_fn_borrowed(v___x_769_, v_msg_737_);
lean_dec(v___x_769_);
lean_inc(v___y_740_);
lean_inc_ref(v___y_739_);
lean_inc(v___y_738_);
v___x_771_ = lean_apply_4(v___x_2299__overap_770_, v___y_738_, v___y_739_, v___y_740_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_771_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_771_);
lean_dec_ref(v___x_771_);
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_IR_ToIR_lowerReturnValues_spec__2___boxed(lean_object* v_msg_778_, lean_object* v___y_779_, lean_object* v___y_780_, lean_object* v___y_781_, lean_object* v___y_782_){
_start:
{
lean_object* v_res_783_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_IR_ToIR_lowerReturnValues_spec__2(v_msg_778_, v___y_779_, v___y_780_, v___y_781_);
v_res_783_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_783_, 0, _res.v0);
}
lean_dec(v___y_781_);
lean_dec_ref(v___y_780_);
lean_dec(v___y_779_);
return v_res_783_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerReturnValues_spec__0___redArg(size_t v_sz_784_, size_t v_i_785_, lean_object* v_bs_786_, lean_object* v___y_787_){
_start:
{
uint8_t v___x_789_; 
v___x_789_ = lean_usize_dec_lt(v_i_785_, v_sz_784_);
if (v___x_789_ == 0)
{
uint8_t v_tag_790_; 
v_tag_790_ = 0;
struct lean_results_1 _res = {v_bs_786_, v_tag_790_};
return _res;
}
else
{
lean_object* v_v_791_; lean_object* v___x_792_; lean_object* v_bs_x27_793_; lean_object* v___y_794_; uint8_t v___y_795_; 
v_v_791_ = lean_array_uget(v_bs_786_, v_i_785_);
v___x_792_ = lean_unsigned_to_nat(0u);
v_bs_x27_793_ = lean_array_uset(v_bs_786_, v_i_785_, v___x_792_);
{
struct lean_results_1 _res = l_Lean_IR_ToIR_lowerArg___redArg(v_v_791_, v___y_787_);
v___y_794_ = _res.v0;
v___y_795_ = _res.v1;
}
lean_dec(v_v_791_);
if (v___y_795_ == 0)
{
size_t v___x_796_; size_t v___x_797_; lean_object* v___x_798_; 
v___x_796_ = ((size_t)1ULL);
v___x_797_ = lean_usize_add(v_i_785_, v___x_796_);
v___x_798_ = lean_array_uset(v_bs_x27_793_, v_i_785_, v___y_794_);
v_i_785_ = v___x_797_;
v_bs_786_ = v___x_798_;
goto _start;
}
else
{
uint8_t v_tag_801_; 
lean_dec_ref(v_bs_x27_793_);
v_tag_801_ = 1;
struct lean_results_1 _res = {v___y_794_, v_tag_801_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerReturnValues_spec__0___redArg___boxed(lean_object* v_sz_802_, lean_object* v_i_803_, lean_object* v_bs_804_, lean_object* v___y_805_, lean_object* v___y_806_){
_start:
{
size_t v_sz_boxed_807_; size_t v_i_boxed_808_; lean_object* v_res_809_; 
v_sz_boxed_807_ = lean_unbox_usize(v_sz_802_);
lean_dec(v_sz_802_);
v_i_boxed_808_ = lean_unbox_usize(v_i_803_);
lean_dec(v_i_803_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerReturnValues_spec__0___redArg(v_sz_boxed_807_, v_i_boxed_808_, v_bs_804_, v___y_805_);
v_res_809_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_809_, 0, _res.v0);
}
lean_dec(v___y_805_);
return v_res_809_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_IR_ToIR_lowerReturnValues_spec__1_spec__1___redArg(lean_object* v_val_810_, lean_object* v_a_811_, size_t v_sz_812_, size_t v_i_813_, lean_object* v_bs_814_, lean_object* v___y_815_){
_start:
{
uint8_t v___x_817_; 
v___x_817_ = lean_usize_dec_lt(v_i_813_, v_sz_812_);
if (v___x_817_ == 0)
{
uint8_t v_tag_818_; 
lean_dec_ref(v_a_811_);
v_tag_818_ = 0;
struct lean_results_1 _res = {v_bs_814_, v_tag_818_};
return _res;
}
else
{
lean_object* v_v_819_; lean_object* v_numObjs_820_; lean_object* v___x_821_; lean_object* v_bs_x27_822_; lean_object* v___x_823_; lean_object* v___x_824_; lean_object* v___y_825_; uint8_t v___y_826_; 
v_v_819_ = lean_array_uget(v_bs_814_, v_i_813_);
v_numObjs_820_ = lean_ctor_get(v_val_810_, 1);
v___x_821_ = lean_unsigned_to_nat(0u);
v_bs_x27_822_ = lean_array_uset(v_bs_814_, v_i_813_, v___x_821_);
v___x_823_ = lean_usize_to_nat(v_i_813_);
lean_inc(v_numObjs_820_);
lean_inc(v___x_823_);
lean_inc(v_v_819_);
v___x_824_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_824_, 0, v_v_819_);
lean_ctor_set(v___x_824_, 1, v___x_823_);
lean_ctor_set(v___x_824_, 2, v_numObjs_820_);
lean_ctor_set(v___x_824_, 3, v___x_821_);
lean_ctor_set(v___x_824_, 4, v___x_821_);
{
struct lean_results_1 _res = l_Lean_IR_ToIR_freshVar___redArg(v___y_815_);
v___y_825_ = _res.v0;
v___y_826_ = _res.v1;
}
if (v___y_826_ == 0)
{
lean_object* v___x_827_; lean_object* v___x_828_; lean_object* v___x_829_; lean_object* v___x_830_; lean_object* v___x_831_; lean_object* v___x_832_; lean_object* v___x_833_; size_t v___x_834_; size_t v___x_835_; lean_object* v___x_836_; 
v___x_827_ = lean_box(7);
lean_inc_ref(v_a_811_);
v___x_828_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_828_, 0, v___x_824_);
lean_ctor_set(v___x_828_, 1, v_a_811_);
lean_inc(v___y_825_);
v___x_829_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_829_, 0, v___y_825_);
v___x_830_ = lean_alloc_ctor(10, 1, 0);
lean_ctor_set(v___x_830_, 0, v___x_829_);
v___x_831_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_831_, 0, v___y_825_);
lean_ctor_set(v___x_831_, 1, v___x_827_);
lean_ctor_set(v___x_831_, 2, v___x_828_);
lean_ctor_set(v___x_831_, 3, v___x_830_);
v___x_832_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_832_, 0, v_v_819_);
lean_ctor_set(v___x_832_, 1, v___x_823_);
lean_ctor_set(v___x_832_, 2, v___x_821_);
lean_ctor_set(v___x_832_, 3, v___x_821_);
lean_ctor_set(v___x_832_, 4, v___x_821_);
v___x_833_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_833_, 0, v___x_832_);
lean_ctor_set(v___x_833_, 1, v___x_831_);
v___x_834_ = ((size_t)1ULL);
v___x_835_ = lean_usize_add(v_i_813_, v___x_834_);
v___x_836_ = lean_array_uset(v_bs_x27_822_, v_i_813_, v___x_833_);
v_i_813_ = v___x_835_;
v_bs_814_ = v___x_836_;
goto _start;
}
else
{
uint8_t v_tag_839_; 
lean_dec_ref_known(v___x_824_, 5);
lean_dec(v___x_823_);
lean_dec_ref(v_bs_x27_822_);
lean_dec(v_v_819_);
lean_dec_ref(v_a_811_);
v_tag_839_ = 1;
struct lean_results_1 _res = {v___y_825_, v_tag_839_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_IR_ToIR_lowerReturnValues_spec__1_spec__1___redArg___boxed(lean_object* v_val_840_, lean_object* v_a_841_, lean_object* v_sz_842_, lean_object* v_i_843_, lean_object* v_bs_844_, lean_object* v___y_845_, lean_object* v___y_846_){
_start:
{
size_t v_sz_boxed_847_; size_t v_i_boxed_848_; lean_object* v_res_849_; 
v_sz_boxed_847_ = lean_unbox_usize(v_sz_842_);
lean_dec(v_sz_842_);
v_i_boxed_848_ = lean_unbox_usize(v_i_843_);
lean_dec(v_i_843_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_IR_ToIR_lowerReturnValues_spec__1_spec__1___redArg(v_val_840_, v_a_841_, v_sz_boxed_847_, v_i_boxed_848_, v_bs_844_, v___y_845_);
v_res_849_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_849_, 0, _res.v0);
}
lean_dec(v___y_845_);
lean_dec_ref(v_val_840_);
return v_res_849_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_IR_ToIR_lowerReturnValues_spec__1(lean_object* v_val_850_, lean_object* v_a_851_, lean_object* v_as_852_, size_t v_sz_853_, size_t v_i_854_, lean_object* v_bs_855_, lean_object* v___y_856_, lean_object* v___y_857_, lean_object* v___y_858_){
_start:
{
uint8_t v___x_860_; 
v___x_860_ = lean_usize_dec_lt(v_i_854_, v_sz_853_);
if (v___x_860_ == 0)
{
uint8_t v_tag_861_; 
lean_dec_ref(v_a_851_);
v_tag_861_ = 0;
struct lean_results_1 _res = {v_bs_855_, v_tag_861_};
return _res;
}
else
{
lean_object* v_v_862_; lean_object* v_numObjs_863_; lean_object* v___x_864_; lean_object* v_bs_x27_865_; lean_object* v___x_866_; lean_object* v___x_867_; lean_object* v___y_868_; uint8_t v___y_869_; 
v_v_862_ = lean_array_uget(v_bs_855_, v_i_854_);
v_numObjs_863_ = lean_ctor_get(v_val_850_, 1);
v___x_864_ = lean_unsigned_to_nat(0u);
v_bs_x27_865_ = lean_array_uset(v_bs_855_, v_i_854_, v___x_864_);
v___x_866_ = lean_usize_to_nat(v_i_854_);
lean_inc(v_numObjs_863_);
lean_inc(v___x_866_);
lean_inc(v_v_862_);
v___x_867_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_867_, 0, v_v_862_);
lean_ctor_set(v___x_867_, 1, v___x_866_);
lean_ctor_set(v___x_867_, 2, v_numObjs_863_);
lean_ctor_set(v___x_867_, 3, v___x_864_);
lean_ctor_set(v___x_867_, 4, v___x_864_);
{
struct lean_results_1 _res = l_Lean_IR_ToIR_freshVar___redArg(v___y_856_);
v___y_868_ = _res.v0;
v___y_869_ = _res.v1;
}
if (v___y_869_ == 0)
{
lean_object* v___x_870_; lean_object* v___x_871_; lean_object* v___x_872_; lean_object* v___x_873_; lean_object* v___x_874_; lean_object* v___x_875_; lean_object* v___x_876_; size_t v___x_877_; size_t v___x_878_; lean_object* v___x_879_; 
v___x_870_ = lean_box(7);
lean_inc_ref(v_a_851_);
v___x_871_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_871_, 0, v___x_867_);
lean_ctor_set(v___x_871_, 1, v_a_851_);
lean_inc(v___y_868_);
v___x_872_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_872_, 0, v___y_868_);
v___x_873_ = lean_alloc_ctor(10, 1, 0);
lean_ctor_set(v___x_873_, 0, v___x_872_);
v___x_874_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_874_, 0, v___y_868_);
lean_ctor_set(v___x_874_, 1, v___x_870_);
lean_ctor_set(v___x_874_, 2, v___x_871_);
lean_ctor_set(v___x_874_, 3, v___x_873_);
v___x_875_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_875_, 0, v_v_862_);
lean_ctor_set(v___x_875_, 1, v___x_866_);
lean_ctor_set(v___x_875_, 2, v___x_864_);
lean_ctor_set(v___x_875_, 3, v___x_864_);
lean_ctor_set(v___x_875_, 4, v___x_864_);
v___x_876_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_876_, 0, v___x_875_);
lean_ctor_set(v___x_876_, 1, v___x_874_);
v___x_877_ = ((size_t)1ULL);
v___x_878_ = lean_usize_add(v_i_854_, v___x_877_);
v___x_879_ = lean_array_uset(v_bs_x27_865_, v_i_854_, v___x_876_);
return l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_IR_ToIR_lowerReturnValues_spec__1_spec__1___redArg(v_val_850_, v_a_851_, v_sz_853_, v___x_878_, v___x_879_, v___y_856_);
}
else
{
uint8_t v_tag_882_; 
lean_dec_ref_known(v___x_867_, 5);
lean_dec(v___x_866_);
lean_dec_ref(v_bs_x27_865_);
lean_dec(v_v_862_);
lean_dec_ref(v_a_851_);
v_tag_882_ = 1;
struct lean_results_1 _res = {v___y_868_, v_tag_882_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_IR_ToIR_lowerReturnValues_spec__1___boxed(lean_object* v_val_883_, lean_object* v_a_884_, lean_object* v_as_885_, lean_object* v_sz_886_, lean_object* v_i_887_, lean_object* v_bs_888_, lean_object* v___y_889_, lean_object* v___y_890_, lean_object* v___y_891_, lean_object* v___y_892_){
_start:
{
size_t v_sz_boxed_893_; size_t v_i_boxed_894_; lean_object* v_res_895_; 
v_sz_boxed_893_ = lean_unbox_usize(v_sz_886_);
lean_dec(v_sz_886_);
v_i_boxed_894_ = lean_unbox_usize(v_i_887_);
lean_dec(v_i_887_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_IR_ToIR_lowerReturnValues_spec__1(v_val_883_, v_a_884_, v_as_885_, v_sz_boxed_893_, v_i_boxed_894_, v_bs_888_, v___y_889_, v___y_890_, v___y_891_);
v_res_895_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_895_, 0, _res.v0);
}
lean_dec(v___y_891_);
lean_dec_ref(v___y_890_);
lean_dec(v___y_889_);
lean_dec_ref(v_as_885_);
lean_dec_ref(v_val_883_);
return v_res_895_;
}
}
static lean_object* _init_l_Lean_IR_ToIR_lowerReturnValues___closed__5(void){
_start:
{
lean_object* v___x_902_; lean_object* v___x_903_; lean_object* v___x_904_; lean_object* v___x_905_; lean_object* v___x_906_; lean_object* v___x_907_; 
v___x_902_ = ((lean_object*)(l_Lean_IR_ToIR_lowerReturnValues___closed__4));
v___x_903_ = lean_unsigned_to_nat(39u);
v___x_904_ = lean_unsigned_to_nat(109u);
v___x_905_ = ((lean_object*)(l_Lean_IR_ToIR_lowerReturnValues___closed__3));
v___x_906_ = ((lean_object*)(l_Lean_IR_ToIR_lowerReturnValues___closed__2));
v___x_907_ = l_mkPanicMessageWithDecl(v___x_906_, v___x_905_, v___x_904_, v___x_903_, v___x_902_);
return v___x_907_;
}
}
static lean_object* _init_l_Lean_IR_ToIR_lowerReturnValues___closed__6(void){
_start:
{
lean_object* v___x_908_; lean_object* v___x_909_; lean_object* v___x_910_; lean_object* v___x_911_; lean_object* v___x_912_; lean_object* v___x_913_; 
v___x_908_ = ((lean_object*)(l_Lean_IR_ToIR_lowerReturnValues___closed__4));
v___x_909_ = lean_unsigned_to_nat(45u);
v___x_910_ = lean_unsigned_to_nat(102u);
v___x_911_ = ((lean_object*)(l_Lean_IR_ToIR_lowerReturnValues___closed__3));
v___x_912_ = ((lean_object*)(l_Lean_IR_ToIR_lowerReturnValues___closed__2));
v___x_913_ = l_mkPanicMessageWithDecl(v___x_912_, v___x_911_, v___x_910_, v___x_909_, v___x_908_);
return v___x_913_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_lowerReturnValues(lean_object* v_args_914_, lean_object* v_knownTag_x3f_915_, lean_object* v_a_916_, lean_object* v_a_917_, lean_object* v_a_918_){
_start:
{
lean_object* v___x_920_; lean_object* v___x_921_; lean_object* v_resultLayout_x3f_922_; lean_object* v___x_924_; uint8_t v_isShared_925_; uint8_t v_isSharedCheck_990_; 
v___x_920_ = lean_box(0);
v___x_921_ = lean_st_ref_get(v_a_916_);
v_resultLayout_x3f_922_ = lean_ctor_get(v___x_921_, 0);
v_isSharedCheck_990_ = !lean_is_exclusive(v___x_921_);
if (v_isSharedCheck_990_ == 0)
{
lean_object* v_unused_991_; lean_object* v_unused_992_; lean_object* v_unused_993_; lean_object* v_unused_994_; 
v_unused_991_ = lean_ctor_get(v___x_921_, 4);
lean_dec(v_unused_991_);
v_unused_992_ = lean_ctor_get(v___x_921_, 3);
lean_dec(v_unused_992_);
v_unused_993_ = lean_ctor_get(v___x_921_, 2);
lean_dec(v_unused_993_);
v_unused_994_ = lean_ctor_get(v___x_921_, 1);
lean_dec(v_unused_994_);
v___x_924_ = v___x_921_;
v_isShared_925_ = v_isSharedCheck_990_;
goto v_resetjp_923_;
}
else
{
lean_inc(v_resultLayout_x3f_922_);
lean_dec(v___x_921_);
v___x_924_ = lean_box(0);
v_isShared_925_ = v_isSharedCheck_990_;
goto v_resetjp_923_;
}
v_resetjp_923_:
{
if (lean_obj_tag(v_resultLayout_x3f_922_) == 1)
{
lean_object* v_val_926_; lean_object* v___x_928_; uint8_t v_isShared_929_; uint8_t v_isSharedCheck_986_; 
v_val_926_ = lean_ctor_get(v_resultLayout_x3f_922_, 0);
v_isSharedCheck_986_ = !lean_is_exclusive(v_resultLayout_x3f_922_);
if (v_isSharedCheck_986_ == 0)
{
v___x_928_ = v_resultLayout_x3f_922_;
v_isShared_929_ = v_isSharedCheck_986_;
goto v_resetjp_927_;
}
else
{
lean_inc(v_val_926_);
lean_dec(v_resultLayout_x3f_922_);
v___x_928_ = lean_box(0);
v_isShared_929_ = v_isSharedCheck_986_;
goto v_resetjp_927_;
}
v_resetjp_927_:
{
lean_object* v___x_930_; size_t v_sz_931_; size_t v___x_932_; lean_object* v___y_933_; uint8_t v___y_934_; 
lean_inc_ref(v_args_914_);
v___x_930_ = lean_array_pop(v_args_914_);
v_sz_931_ = lean_array_size(v___x_930_);
v___x_932_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerReturnValues_spec__0___redArg(v_sz_931_, v___x_932_, v___x_930_, v_a_916_);
v___y_933_ = _res.v0;
v___y_934_ = _res.v1;
}
if (v___y_934_ == 0)
{
if (lean_obj_tag(v_knownTag_x3f_915_) == 1)
{
lean_object* v_val_935_; lean_object* v___x_937_; uint8_t v_isShared_938_; uint8_t v_isSharedCheck_964_; 
lean_dec_ref(v_args_914_);
v_val_935_ = lean_ctor_get(v_knownTag_x3f_915_, 0);
v_isSharedCheck_964_ = !lean_is_exclusive(v_knownTag_x3f_915_);
if (v_isSharedCheck_964_ == 0)
{
v___x_937_ = v_knownTag_x3f_915_;
v_isShared_938_ = v_isSharedCheck_964_;
goto v_resetjp_936_;
}
else
{
lean_inc(v_val_935_);
lean_dec(v_knownTag_x3f_915_);
v___x_937_ = lean_box(0);
v_isShared_938_ = v_isSharedCheck_964_;
goto v_resetjp_936_;
}
v_resetjp_936_:
{
lean_object* v_ctors_939_; lean_object* v_numObjs_940_; lean_object* v___x_942_; uint8_t v_isShared_943_; uint8_t v_isSharedCheck_963_; 
v_ctors_939_ = lean_ctor_get(v_val_926_, 0);
v_numObjs_940_ = lean_ctor_get(v_val_926_, 1);
v_isSharedCheck_963_ = !lean_is_exclusive(v_val_926_);
if (v_isSharedCheck_963_ == 0)
{
v___x_942_ = v_val_926_;
v_isShared_943_ = v_isSharedCheck_963_;
goto v_resetjp_941_;
}
else
{
lean_inc(v_numObjs_940_);
lean_inc(v_ctors_939_);
lean_dec(v_val_926_);
v___x_942_ = lean_box(0);
v_isShared_943_ = v_isSharedCheck_963_;
goto v_resetjp_941_;
}
v_resetjp_941_:
{
lean_object* v___x_944_; lean_object* v___x_945_; lean_object* v___x_947_; 
v___x_944_ = lean_array_get(v___x_920_, v_ctors_939_, v_val_935_);
lean_dec_ref(v_ctors_939_);
v___x_945_ = lean_unsigned_to_nat(0u);
if (v_isShared_925_ == 0)
{
lean_ctor_set(v___x_924_, 4, v___x_945_);
lean_ctor_set(v___x_924_, 3, v___x_945_);
lean_ctor_set(v___x_924_, 2, v_numObjs_940_);
lean_ctor_set(v___x_924_, 1, v_val_935_);
lean_ctor_set(v___x_924_, 0, v___x_944_);
v___x_947_ = v___x_924_;
goto v_reusejp_946_;
}
else
{
lean_object* v_reuseFailAlloc_962_; 
v_reuseFailAlloc_962_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_962_, 0, v___x_944_);
lean_ctor_set(v_reuseFailAlloc_962_, 1, v_val_935_);
lean_ctor_set(v_reuseFailAlloc_962_, 2, v_numObjs_940_);
lean_ctor_set(v_reuseFailAlloc_962_, 3, v___x_945_);
lean_ctor_set(v_reuseFailAlloc_962_, 4, v___x_945_);
v___x_947_ = v_reuseFailAlloc_962_;
goto v_reusejp_946_;
}
v_reusejp_946_:
{
lean_object* v___y_948_; uint8_t v___y_949_; lean_object* v___x_950_; lean_object* v___x_952_; 
{
struct lean_results_1 _res = l_Lean_IR_ToIR_freshVar___redArg(v_a_916_);
v___y_948_ = _res.v0;
v___y_949_ = _res.v1;
}
v___x_950_ = lean_box(7);
if (v_isShared_943_ == 0)
{
lean_ctor_set(v___x_942_, 1, v___y_933_);
lean_ctor_set(v___x_942_, 0, v___x_947_);
v___x_952_ = v___x_942_;
goto v_reusejp_951_;
}
else
{
lean_object* v_reuseFailAlloc_961_; 
v_reuseFailAlloc_961_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_961_, 0, v___x_947_);
lean_ctor_set(v_reuseFailAlloc_961_, 1, v___y_933_);
v___x_952_ = v_reuseFailAlloc_961_;
goto v_reusejp_951_;
}
v_reusejp_951_:
{
lean_object* v___x_954_; 
lean_inc(v___y_948_);
if (v_isShared_938_ == 0)
{
lean_ctor_set_tag(v___x_937_, 0);
lean_ctor_set(v___x_937_, 0, v___y_948_);
v___x_954_ = v___x_937_;
goto v_reusejp_953_;
}
else
{
lean_object* v_reuseFailAlloc_960_; 
v_reuseFailAlloc_960_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_960_, 0, v___y_948_);
v___x_954_ = v_reuseFailAlloc_960_;
goto v_reusejp_953_;
}
v_reusejp_953_:
{
lean_object* v___x_956_; 
if (v_isShared_929_ == 0)
{
lean_ctor_set_tag(v___x_928_, 10);
lean_ctor_set(v___x_928_, 0, v___x_954_);
v___x_956_ = v___x_928_;
goto v_reusejp_955_;
}
else
{
lean_object* v_reuseFailAlloc_959_; 
v_reuseFailAlloc_959_ = lean_alloc_ctor(10, 1, 0);
lean_ctor_set(v_reuseFailAlloc_959_, 0, v___x_954_);
v___x_956_ = v_reuseFailAlloc_959_;
goto v_reusejp_955_;
}
v_reusejp_955_:
{
lean_object* v___x_957_; uint8_t v_tag_958_; 
v___x_957_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_957_, 0, v___y_948_);
lean_ctor_set(v___x_957_, 1, v___x_950_);
lean_ctor_set(v___x_957_, 2, v___x_952_);
lean_ctor_set(v___x_957_, 3, v___x_956_);
v_tag_958_ = 0;
struct lean_results_1 _res = {v___x_957_, v_tag_958_};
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
lean_object* v___x_965_; lean_object* v___x_966_; lean_object* v___x_967_; lean_object* v___x_968_; lean_object* v___x_969_; lean_object* v___y_970_; uint8_t v___y_971_; 
lean_del_object(v___x_928_);
lean_del_object(v___x_924_);
lean_dec(v_knownTag_x3f_915_);
v___x_965_ = lean_box(0);
v___x_966_ = lean_array_get_size(v_args_914_);
v___x_967_ = lean_unsigned_to_nat(1u);
v___x_968_ = lean_nat_sub(v___x_966_, v___x_967_);
v___x_969_ = lean_array_get(v___x_965_, v_args_914_, v___x_968_);
lean_dec(v___x_968_);
lean_dec_ref(v_args_914_);
{
struct lean_results_1 _res = l_Lean_IR_ToIR_lowerArg___redArg(v___x_969_, v_a_916_);
v___y_970_ = _res.v0;
v___y_971_ = _res.v1;
}
lean_dec(v___x_969_);
if (lean_obj_tag(v___y_970_) == 0)
{
lean_object* v_id_972_; lean_object* v_ctors_973_; size_t v_sz_974_; lean_object* v___y_975_; uint8_t v___y_976_; 
v_id_972_ = lean_ctor_get(v___y_970_, 0);
lean_inc(v_id_972_);
lean_dec_ref_known(v___y_970_, 1);
v_ctors_973_ = lean_ctor_get(v_val_926_, 0);
lean_inc_ref_n(v_ctors_973_, 2);
v_sz_974_ = lean_array_size(v_ctors_973_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_IR_ToIR_lowerReturnValues_spec__1(v_val_926_, v___y_933_, v_ctors_973_, v_sz_974_, v___x_932_, v_ctors_973_, v_a_916_, v_a_917_, v_a_918_);
v___y_975_ = _res.v0;
v___y_976_ = _res.v1;
}
lean_dec_ref(v_ctors_973_);
lean_dec(v_val_926_);
if (v___y_976_ == 0)
{
lean_object* v___x_977_; lean_object* v___x_978_; lean_object* v___x_979_; uint8_t v_tag_980_; 
v___x_977_ = ((lean_object*)(l_Lean_IR_ToIR_lowerReturnValues___closed__1));
v___x_978_ = lean_box(1);
v___x_979_ = lean_alloc_ctor(9, 4, 0);
lean_ctor_set(v___x_979_, 0, v___x_977_);
lean_ctor_set(v___x_979_, 1, v_id_972_);
lean_ctor_set(v___x_979_, 2, v___x_978_);
lean_ctor_set(v___x_979_, 3, v___y_975_);
v_tag_980_ = 0;
struct lean_results_1 _res = {v___x_979_, v_tag_980_};
return _res;
}
else
{
uint8_t v_tag_981_; 
lean_dec(v_id_972_);
v_tag_981_ = 1;
struct lean_results_1 _res = {v___y_975_, v_tag_981_};
return _res;
}
}
else
{
lean_object* v___x_982_; 
lean_dec(v___y_970_);
lean_dec(v___y_933_);
lean_dec(v_val_926_);
v___x_982_ = lean_obj_once(&l_Lean_IR_ToIR_lowerReturnValues___closed__5, &l_Lean_IR_ToIR_lowerReturnValues___closed__5_once, _init_l_Lean_IR_ToIR_lowerReturnValues___closed__5);
return l_panic___at___00Lean_IR_ToIR_lowerReturnValues_spec__2(v___x_982_, v_a_916_, v_a_917_, v_a_918_);
}
}
}
else
{
uint8_t v_tag_985_; 
lean_del_object(v___x_928_);
lean_dec(v_val_926_);
lean_del_object(v___x_924_);
lean_dec(v_knownTag_x3f_915_);
lean_dec_ref(v_args_914_);
v_tag_985_ = 1;
struct lean_results_1 _res = {v___y_933_, v_tag_985_};
return _res;
}
}
}
else
{
lean_object* v___x_987_; 
lean_del_object(v___x_924_);
lean_dec(v_resultLayout_x3f_922_);
lean_dec(v_knownTag_x3f_915_);
lean_dec_ref(v_args_914_);
v___x_987_ = lean_obj_once(&l_Lean_IR_ToIR_lowerReturnValues___closed__6, &l_Lean_IR_ToIR_lowerReturnValues___closed__6_once, _init_l_Lean_IR_ToIR_lowerReturnValues___closed__6);
return l_panic___at___00Lean_IR_ToIR_lowerReturnValues_spec__2(v___x_987_, v_a_916_, v_a_917_, v_a_918_);
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerReturnValues___boxed(lean_object* v_args_995_, lean_object* v_knownTag_x3f_996_, lean_object* v_a_997_, lean_object* v_a_998_, lean_object* v_a_999_, lean_object* v_a_1000_){
_start:
{
lean_object* v_res_1001_; 
{
struct lean_results_1 _res = l_Lean_IR_ToIR_lowerReturnValues(v_args_995_, v_knownTag_x3f_996_, v_a_997_, v_a_998_, v_a_999_);
v_res_1001_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1001_, 0, _res.v0);
}
lean_dec(v_a_999_);
lean_dec_ref(v_a_998_);
lean_dec(v_a_997_);
return v_res_1001_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerReturnValues_spec__0(size_t v_sz_1002_, size_t v_i_1003_, lean_object* v_bs_1004_, lean_object* v___y_1005_, lean_object* v___y_1006_, lean_object* v___y_1007_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerReturnValues_spec__0___redArg(v_sz_1002_, v_i_1003_, v_bs_1004_, v___y_1005_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerReturnValues_spec__0___boxed(lean_object* v_sz_1011_, lean_object* v_i_1012_, lean_object* v_bs_1013_, lean_object* v___y_1014_, lean_object* v___y_1015_, lean_object* v___y_1016_, lean_object* v___y_1017_){
_start:
{
size_t v_sz_boxed_1018_; size_t v_i_boxed_1019_; lean_object* v_res_1020_; 
v_sz_boxed_1018_ = lean_unbox_usize(v_sz_1011_);
lean_dec(v_sz_1011_);
v_i_boxed_1019_ = lean_unbox_usize(v_i_1012_);
lean_dec(v_i_1012_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerReturnValues_spec__0(v_sz_boxed_1018_, v_i_boxed_1019_, v_bs_1013_, v___y_1014_, v___y_1015_, v___y_1016_);
v_res_1020_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1020_, 0, _res.v0);
}
lean_dec(v___y_1016_);
lean_dec_ref(v___y_1015_);
lean_dec(v___y_1014_);
return v_res_1020_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_IR_ToIR_lowerReturnValues_spec__1_spec__1(lean_object* v_val_1021_, lean_object* v_a_1022_, lean_object* v_as_1023_, size_t v_sz_1024_, size_t v_i_1025_, lean_object* v_bs_1026_, lean_object* v___y_1027_, lean_object* v___y_1028_, lean_object* v___y_1029_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_IR_ToIR_lowerReturnValues_spec__1_spec__1___redArg(v_val_1021_, v_a_1022_, v_sz_1024_, v_i_1025_, v_bs_1026_, v___y_1027_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_IR_ToIR_lowerReturnValues_spec__1_spec__1___boxed(lean_object* v_val_1033_, lean_object* v_a_1034_, lean_object* v_as_1035_, lean_object* v_sz_1036_, lean_object* v_i_1037_, lean_object* v_bs_1038_, lean_object* v___y_1039_, lean_object* v___y_1040_, lean_object* v___y_1041_, lean_object* v___y_1042_){
_start:
{
size_t v_sz_boxed_1043_; size_t v_i_boxed_1044_; lean_object* v_res_1045_; 
v_sz_boxed_1043_ = lean_unbox_usize(v_sz_1036_);
lean_dec(v_sz_1036_);
v_i_boxed_1044_ = lean_unbox_usize(v_i_1037_);
lean_dec(v_i_1037_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_IR_ToIR_lowerReturnValues_spec__1_spec__1(v_val_1033_, v_a_1034_, v_as_1035_, v_sz_boxed_1043_, v_i_boxed_1044_, v_bs_1038_, v___y_1039_, v___y_1040_, v___y_1041_);
v_res_1045_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1045_, 0, _res.v0);
}
lean_dec(v___y_1041_);
lean_dec_ref(v___y_1040_);
lean_dec(v___y_1039_);
lean_dec_ref(v_as_1035_);
lean_dec_ref(v_val_1033_);
return v_res_1045_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__3___redArg(lean_object* v_val_1046_, lean_object* v_a_1047_, size_t v_sz_1048_, size_t v_i_1049_, lean_object* v_bs_1050_, lean_object* v___y_1051_){
_start:
{
uint8_t v___x_1053_; 
v___x_1053_ = lean_usize_dec_lt(v_i_1049_, v_sz_1048_);
if (v___x_1053_ == 0)
{
uint8_t v_tag_1054_; 
lean_dec(v_a_1047_);
v_tag_1054_ = 0;
struct lean_results_1 _res = {v_bs_1050_, v_tag_1054_};
return _res;
}
else
{
lean_object* v_v_1055_; lean_object* v___x_1056_; lean_object* v_bs_x27_1057_; lean_object* v___x_1058_; lean_object* v___y_1059_; uint8_t v___y_1060_; 
v_v_1055_ = lean_array_uget(v_bs_1050_, v_i_1049_);
v___x_1056_ = lean_unsigned_to_nat(0u);
v_bs_x27_1057_ = lean_array_uset(v_bs_1050_, v_i_1049_, v___x_1056_);
v___x_1058_ = lean_usize_to_nat(v_i_1049_);
{
struct lean_results_1 _res = l_Lean_IR_ToIR_freshVar___redArg(v___y_1051_);
v___y_1059_ = _res.v0;
v___y_1060_ = _res.v1;
}
if (v___y_1060_ == 0)
{
lean_object* v_numObjs_1061_; lean_object* v___x_1062_; lean_object* v___x_1063_; lean_object* v___x_1064_; lean_object* v___x_1065_; lean_object* v___x_1066_; lean_object* v___x_1067_; lean_object* v___x_1068_; lean_object* v___x_1069_; lean_object* v___x_1070_; lean_object* v___x_1071_; lean_object* v___x_1072_; size_t v___x_1073_; size_t v___x_1074_; lean_object* v___x_1075_; 
v_numObjs_1061_ = lean_ctor_get(v_val_1046_, 1);
lean_inc(v_numObjs_1061_);
lean_inc(v___x_1058_);
v___x_1062_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1062_, 0, v_v_1055_);
lean_ctor_set(v___x_1062_, 1, v___x_1058_);
lean_ctor_set(v___x_1062_, 2, v_numObjs_1061_);
lean_ctor_set(v___x_1062_, 3, v___x_1056_);
lean_ctor_set(v___x_1062_, 4, v___x_1056_);
v___x_1063_ = lean_box(1);
v___x_1064_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1064_, 0, v___x_1058_);
v___x_1065_ = lean_alloc_ctor(11, 1, 0);
lean_ctor_set(v___x_1065_, 0, v___x_1064_);
lean_inc(v___y_1059_);
v___x_1066_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1066_, 0, v___y_1059_);
v___x_1067_ = lean_unsigned_to_nat(1u);
v___x_1068_ = lean_mk_empty_array_with_capacity(v___x_1067_);
v___x_1069_ = lean_array_push(v___x_1068_, v___x_1066_);
lean_inc(v_a_1047_);
v___x_1070_ = lean_alloc_ctor(11, 2, 0);
lean_ctor_set(v___x_1070_, 0, v_a_1047_);
lean_ctor_set(v___x_1070_, 1, v___x_1069_);
v___x_1071_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1071_, 0, v___y_1059_);
lean_ctor_set(v___x_1071_, 1, v___x_1063_);
lean_ctor_set(v___x_1071_, 2, v___x_1065_);
lean_ctor_set(v___x_1071_, 3, v___x_1070_);
v___x_1072_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1072_, 0, v___x_1062_);
lean_ctor_set(v___x_1072_, 1, v___x_1071_);
v___x_1073_ = ((size_t)1ULL);
v___x_1074_ = lean_usize_add(v_i_1049_, v___x_1073_);
v___x_1075_ = lean_array_uset(v_bs_x27_1057_, v_i_1049_, v___x_1072_);
v_i_1049_ = v___x_1074_;
v_bs_1050_ = v___x_1075_;
goto _start;
}
else
{
uint8_t v_tag_1078_; 
lean_dec(v___x_1058_);
lean_dec_ref(v_bs_x27_1057_);
lean_dec(v_v_1055_);
lean_dec(v_a_1047_);
v_tag_1078_ = 1;
struct lean_results_1 _res = {v___y_1059_, v_tag_1078_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__3___redArg___boxed(lean_object* v_val_1079_, lean_object* v_a_1080_, lean_object* v_sz_1081_, lean_object* v_i_1082_, lean_object* v_bs_1083_, lean_object* v___y_1084_, lean_object* v___y_1085_){
_start:
{
size_t v_sz_boxed_1086_; size_t v_i_boxed_1087_; lean_object* v_res_1088_; 
v_sz_boxed_1086_ = lean_unbox_usize(v_sz_1081_);
lean_dec(v_sz_1081_);
v_i_boxed_1087_ = lean_unbox_usize(v_i_1082_);
lean_dec(v_i_1082_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__3___redArg(v_val_1079_, v_a_1080_, v_sz_boxed_1086_, v_i_boxed_1087_, v_bs_1083_, v___y_1084_);
v_res_1088_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1088_, 0, _res.v0);
}
lean_dec(v___y_1084_);
lean_dec_ref(v_val_1079_);
return v_res_1088_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_lowerLet___lam__2(lean_object* v_i_1089_, lean_object* v_continueLet_1090_, lean_object* v_var_1091_, lean_object* v___y_1092_, lean_object* v___y_1093_, lean_object* v___y_1094_){
_start:
{
lean_object* v___x_1096_; lean_object* v___x_1097_; 
v___x_1096_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_1096_, 0, v_i_1089_);
lean_ctor_set(v___x_1096_, 1, v_var_1091_);
lean_inc(v___y_1094_);
lean_inc_ref(v___y_1093_);
lean_inc(v___y_1092_);
v___x_1097_ = lean_apply_5(v_continueLet_1090_, v___x_1096_, v___y_1092_, v___y_1093_, v___y_1094_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1097_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1097_);
lean_dec_ref(v___x_1097_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__2___boxed(lean_object* v_i_1098_, lean_object* v_continueLet_1099_, lean_object* v_var_1100_, lean_object* v___y_1101_, lean_object* v___y_1102_, lean_object* v___y_1103_, lean_object* v___y_1104_){
_start:
{
lean_object* v_res_1105_; 
{
struct lean_results_1 _res = l_Lean_IR_ToIR_lowerLet___lam__2(v_i_1098_, v_continueLet_1099_, v_var_1100_, v___y_1101_, v___y_1102_, v___y_1103_);
v_res_1105_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1105_, 0, _res.v0);
}
lean_dec(v___y_1103_);
lean_dec_ref(v___y_1102_);
lean_dec(v___y_1101_);
return v_res_1105_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_lowerLet___lam__3(lean_object* v_i_1106_, lean_object* v_continueLet_1107_, lean_object* v_var_1108_, lean_object* v___y_1109_, lean_object* v___y_1110_, lean_object* v___y_1111_){
_start:
{
lean_object* v___x_1113_; lean_object* v___x_1114_; 
v___x_1113_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1113_, 0, v_i_1106_);
lean_ctor_set(v___x_1113_, 1, v_var_1108_);
lean_inc(v___y_1111_);
lean_inc_ref(v___y_1110_);
lean_inc(v___y_1109_);
v___x_1114_ = lean_apply_5(v_continueLet_1107_, v___x_1113_, v___y_1109_, v___y_1110_, v___y_1111_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1114_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1114_);
lean_dec_ref(v___x_1114_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__3___boxed(lean_object* v_i_1115_, lean_object* v_continueLet_1116_, lean_object* v_var_1117_, lean_object* v___y_1118_, lean_object* v___y_1119_, lean_object* v___y_1120_, lean_object* v___y_1121_){
_start:
{
lean_object* v_res_1122_; 
{
struct lean_results_1 _res = l_Lean_IR_ToIR_lowerLet___lam__3(v_i_1115_, v_continueLet_1116_, v_var_1117_, v___y_1118_, v___y_1119_, v___y_1120_);
v_res_1122_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1122_, 0, _res.v0);
}
lean_dec(v___y_1120_);
lean_dec_ref(v___y_1119_);
lean_dec(v___y_1118_);
return v_res_1122_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_lowerLet___lam__5(lean_object* v_n_1123_, lean_object* v_continueLet_1124_, lean_object* v_var_1125_, lean_object* v___y_1126_, lean_object* v___y_1127_, lean_object* v___y_1128_){
_start:
{
lean_object* v___x_1130_; lean_object* v___x_1131_; 
v___x_1130_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1130_, 0, v_n_1123_);
lean_ctor_set(v___x_1130_, 1, v_var_1125_);
lean_inc(v___y_1128_);
lean_inc_ref(v___y_1127_);
lean_inc(v___y_1126_);
v___x_1131_ = lean_apply_5(v_continueLet_1124_, v___x_1130_, v___y_1126_, v___y_1127_, v___y_1128_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1131_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1131_);
lean_dec_ref(v___x_1131_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__5___boxed(lean_object* v_n_1132_, lean_object* v_continueLet_1133_, lean_object* v_var_1134_, lean_object* v___y_1135_, lean_object* v___y_1136_, lean_object* v___y_1137_, lean_object* v___y_1138_){
_start:
{
lean_object* v_res_1139_; 
{
struct lean_results_1 _res = l_Lean_IR_ToIR_lowerLet___lam__5(v_n_1132_, v_continueLet_1133_, v_var_1134_, v___y_1135_, v___y_1136_, v___y_1137_);
v_res_1139_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1139_, 0, _res.v0);
}
lean_dec(v___y_1137_);
lean_dec_ref(v___y_1136_);
lean_dec(v___y_1135_);
return v_res_1139_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_lowerLet___lam__4(lean_object* v_n_1140_, lean_object* v_offset_1141_, lean_object* v_continueLet_1142_, lean_object* v_var_1143_, lean_object* v___y_1144_, lean_object* v___y_1145_, lean_object* v___y_1146_){
_start:
{
lean_object* v___x_1148_; lean_object* v___x_1149_; 
v___x_1148_ = lean_alloc_ctor(5, 3, 0);
lean_ctor_set(v___x_1148_, 0, v_n_1140_);
lean_ctor_set(v___x_1148_, 1, v_offset_1141_);
lean_ctor_set(v___x_1148_, 2, v_var_1143_);
lean_inc(v___y_1146_);
lean_inc_ref(v___y_1145_);
lean_inc(v___y_1144_);
v___x_1149_ = lean_apply_5(v_continueLet_1142_, v___x_1148_, v___y_1144_, v___y_1145_, v___y_1146_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1149_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1149_);
lean_dec_ref(v___x_1149_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__4___boxed(lean_object* v_n_1150_, lean_object* v_offset_1151_, lean_object* v_continueLet_1152_, lean_object* v_var_1153_, lean_object* v___y_1154_, lean_object* v___y_1155_, lean_object* v___y_1156_, lean_object* v___y_1157_){
_start:
{
lean_object* v_res_1158_; 
{
struct lean_results_1 _res = l_Lean_IR_ToIR_lowerLet___lam__4(v_n_1150_, v_offset_1151_, v_continueLet_1152_, v_var_1153_, v___y_1154_, v___y_1155_, v___y_1156_);
v_res_1158_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1158_, 0, _res.v0);
}
lean_dec(v___y_1156_);
lean_dec_ref(v___y_1155_);
lean_dec(v___y_1154_);
return v_res_1158_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_lowerLet___lam__7(lean_object* v_ty_1159_, lean_object* v_continueLet_1160_, lean_object* v_var_1161_, lean_object* v___y_1162_, lean_object* v___y_1163_, lean_object* v___y_1164_){
_start:
{
lean_object* v___x_1166_; lean_object* v___x_1167_; lean_object* v___x_1168_; 
v___x_1166_ = l_Lean_IR_toIRType(v_ty_1159_);
v___x_1167_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_1167_, 0, v___x_1166_);
lean_ctor_set(v___x_1167_, 1, v_var_1161_);
lean_inc(v___y_1164_);
lean_inc_ref(v___y_1163_);
lean_inc(v___y_1162_);
v___x_1168_ = lean_apply_5(v_continueLet_1160_, v___x_1167_, v___y_1162_, v___y_1163_, v___y_1164_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1168_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1168_);
lean_dec_ref(v___x_1168_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__7___boxed(lean_object* v_ty_1169_, lean_object* v_continueLet_1170_, lean_object* v_var_1171_, lean_object* v___y_1172_, lean_object* v___y_1173_, lean_object* v___y_1174_, lean_object* v___y_1175_){
_start:
{
lean_object* v_res_1176_; 
{
struct lean_results_1 _res = l_Lean_IR_ToIR_lowerLet___lam__7(v_ty_1169_, v_continueLet_1170_, v_var_1171_, v___y_1172_, v___y_1173_, v___y_1174_);
v_res_1176_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1176_, 0, _res.v0);
}
lean_dec(v___y_1174_);
lean_dec_ref(v___y_1173_);
lean_dec(v___y_1172_);
lean_dec_ref(v_ty_1169_);
return v_res_1176_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_lowerLet___lam__6(lean_object* v_args_1177_, lean_object* v_i_1178_, uint8_t v_updateHeader_1179_, lean_object* v_continueLet_1180_, lean_object* v_var_1181_, lean_object* v___y_1182_, lean_object* v___y_1183_, lean_object* v___y_1184_){
_start:
{
size_t v_sz_1186_; size_t v___x_1187_; lean_object* v___y_1188_; uint8_t v___y_1189_; 
v_sz_1186_ = lean_array_size(v_args_1177_);
v___x_1187_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerReturnValues_spec__0___redArg(v_sz_1186_, v___x_1187_, v_args_1177_, v___y_1182_);
v___y_1188_ = _res.v0;
v___y_1189_ = _res.v1;
}
if (v___y_1189_ == 0)
{
lean_object* v_name_1190_; lean_object* v_cidx_1191_; lean_object* v_size_1192_; lean_object* v_usize_1193_; lean_object* v_ssize_1194_; lean_object* v___x_1196_; uint8_t v_isShared_1197_; uint8_t v_isSharedCheck_1203_; 
v_name_1190_ = lean_ctor_get(v_i_1178_, 0);
v_cidx_1191_ = lean_ctor_get(v_i_1178_, 1);
v_size_1192_ = lean_ctor_get(v_i_1178_, 2);
v_usize_1193_ = lean_ctor_get(v_i_1178_, 3);
v_ssize_1194_ = lean_ctor_get(v_i_1178_, 4);
v_isSharedCheck_1203_ = !lean_is_exclusive(v_i_1178_);
if (v_isSharedCheck_1203_ == 0)
{
v___x_1196_ = v_i_1178_;
v_isShared_1197_ = v_isSharedCheck_1203_;
goto v_resetjp_1195_;
}
else
{
lean_inc(v_ssize_1194_);
lean_inc(v_usize_1193_);
lean_inc(v_size_1192_);
lean_inc(v_cidx_1191_);
lean_inc(v_name_1190_);
lean_dec(v_i_1178_);
v___x_1196_ = lean_box(0);
v_isShared_1197_ = v_isSharedCheck_1203_;
goto v_resetjp_1195_;
}
v_resetjp_1195_:
{
lean_object* v___x_1199_; 
if (v_isShared_1197_ == 0)
{
v___x_1199_ = v___x_1196_;
goto v_reusejp_1198_;
}
else
{
lean_object* v_reuseFailAlloc_1202_; 
v_reuseFailAlloc_1202_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1202_, 0, v_name_1190_);
lean_ctor_set(v_reuseFailAlloc_1202_, 1, v_cidx_1191_);
lean_ctor_set(v_reuseFailAlloc_1202_, 2, v_size_1192_);
lean_ctor_set(v_reuseFailAlloc_1202_, 3, v_usize_1193_);
lean_ctor_set(v_reuseFailAlloc_1202_, 4, v_ssize_1194_);
v___x_1199_ = v_reuseFailAlloc_1202_;
goto v_reusejp_1198_;
}
v_reusejp_1198_:
{
lean_object* v___x_1200_; lean_object* v___x_1201_; 
v___x_1200_ = lean_alloc_ctor(2, 3, 1);
lean_ctor_set(v___x_1200_, 0, v_var_1181_);
lean_ctor_set(v___x_1200_, 1, v___x_1199_);
lean_ctor_set(v___x_1200_, 2, v___y_1188_);
lean_ctor_set_uint8(v___x_1200_, sizeof(void*)*3, v_updateHeader_1179_);
lean_inc(v___y_1184_);
lean_inc_ref(v___y_1183_);
lean_inc(v___y_1182_);
v___x_1201_ = lean_apply_5(v_continueLet_1180_, v___x_1200_, v___y_1182_, v___y_1183_, v___y_1184_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1201_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1201_);
lean_dec_ref(v___x_1201_);
return _res;
}
}
}
else
{
uint8_t v_tag_1204_; 
lean_dec(v_var_1181_);
lean_dec_ref(v_continueLet_1180_);
lean_dec_ref(v_i_1178_);
v_tag_1204_ = 1;
struct lean_results_1 _res = {v___y_1188_, v_tag_1204_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__6___boxed(lean_object* v_args_1205_, lean_object* v_i_1206_, lean_object* v_updateHeader_1207_, lean_object* v_continueLet_1208_, lean_object* v_var_1209_, lean_object* v___y_1210_, lean_object* v___y_1211_, lean_object* v___y_1212_, lean_object* v___y_1213_){
_start:
{
uint8_t v_updateHeader_13175__boxed_1214_; lean_object* v_res_1215_; 
v_updateHeader_13175__boxed_1214_ = lean_unbox(v_updateHeader_1207_);
{
struct lean_results_1 _res = l_Lean_IR_ToIR_lowerLet___lam__6(v_args_1205_, v_i_1206_, v_updateHeader_13175__boxed_1214_, v_continueLet_1208_, v_var_1209_, v___y_1210_, v___y_1211_, v___y_1212_);
v_res_1215_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1215_, 0, _res.v0);
}
lean_dec(v___y_1212_);
lean_dec_ref(v___y_1211_);
lean_dec(v___y_1210_);
return v_res_1215_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_lowerLet___lam__9(lean_object* v_continueLet_1216_, lean_object* v_var_1217_, lean_object* v___y_1218_, lean_object* v___y_1219_, lean_object* v___y_1220_){
_start:
{
lean_object* v___x_1222_; lean_object* v___x_1223_; 
v___x_1222_ = lean_alloc_ctor(12, 1, 0);
lean_ctor_set(v___x_1222_, 0, v_var_1217_);
lean_inc(v___y_1220_);
lean_inc_ref(v___y_1219_);
lean_inc(v___y_1218_);
v___x_1223_ = lean_apply_5(v_continueLet_1216_, v___x_1222_, v___y_1218_, v___y_1219_, v___y_1220_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1223_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1223_);
lean_dec_ref(v___x_1223_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__9___boxed(lean_object* v_continueLet_1224_, lean_object* v_var_1225_, lean_object* v___y_1226_, lean_object* v___y_1227_, lean_object* v___y_1228_, lean_object* v___y_1229_){
_start:
{
lean_object* v_res_1230_; 
{
struct lean_results_1 _res = l_Lean_IR_ToIR_lowerLet___lam__9(v_continueLet_1224_, v_var_1225_, v___y_1226_, v___y_1227_, v___y_1228_);
v_res_1230_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1230_, 0, _res.v0);
}
lean_dec(v___y_1228_);
lean_dec_ref(v___y_1227_);
lean_dec(v___y_1226_);
return v_res_1230_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_lowerLet___lam__8(lean_object* v_continueLet_1231_, lean_object* v_var_1232_, lean_object* v___y_1233_, lean_object* v___y_1234_, lean_object* v___y_1235_){
_start:
{
lean_object* v___x_1237_; lean_object* v___x_1238_; 
v___x_1237_ = lean_alloc_ctor(10, 1, 0);
lean_ctor_set(v___x_1237_, 0, v_var_1232_);
lean_inc(v___y_1235_);
lean_inc_ref(v___y_1234_);
lean_inc(v___y_1233_);
v___x_1238_ = lean_apply_5(v_continueLet_1231_, v___x_1237_, v___y_1233_, v___y_1234_, v___y_1235_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1238_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1238_);
lean_dec_ref(v___x_1238_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__8___boxed(lean_object* v_continueLet_1239_, lean_object* v_var_1240_, lean_object* v___y_1241_, lean_object* v___y_1242_, lean_object* v___y_1243_, lean_object* v___y_1244_){
_start:
{
lean_object* v_res_1245_; 
{
struct lean_results_1 _res = l_Lean_IR_ToIR_lowerLet___lam__8(v_continueLet_1239_, v_var_1240_, v___y_1241_, v___y_1242_, v___y_1243_);
v_res_1245_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1245_, 0, _res.v0);
}
lean_dec(v___y_1243_);
lean_dec_ref(v___y_1242_);
lean_dec(v___y_1241_);
return v_res_1245_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_lowerLet___lam__1(lean_object* v_args_1246_, lean_object* v_continueLet_1247_, lean_object* v_id_1248_, lean_object* v___y_1249_, lean_object* v___y_1250_, lean_object* v___y_1251_){
_start:
{
size_t v_sz_1253_; size_t v___x_1254_; lean_object* v___y_1255_; uint8_t v___y_1256_; 
v_sz_1253_ = lean_array_size(v_args_1246_);
v___x_1254_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerReturnValues_spec__0___redArg(v_sz_1253_, v___x_1254_, v_args_1246_, v___y_1249_);
v___y_1255_ = _res.v0;
v___y_1256_ = _res.v1;
}
if (v___y_1256_ == 0)
{
lean_object* v___x_1257_; lean_object* v___x_1258_; 
v___x_1257_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1257_, 0, v_id_1248_);
lean_ctor_set(v___x_1257_, 1, v___y_1255_);
lean_inc(v___y_1251_);
lean_inc_ref(v___y_1250_);
lean_inc(v___y_1249_);
v___x_1258_ = lean_apply_5(v_continueLet_1247_, v___x_1257_, v___y_1249_, v___y_1250_, v___y_1251_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1258_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1258_);
lean_dec_ref(v___x_1258_);
return _res;
}
else
{
uint8_t v_tag_1259_; 
lean_dec(v_id_1248_);
lean_dec_ref(v_continueLet_1247_);
v_tag_1259_ = 1;
struct lean_results_1 _res = {v___y_1255_, v_tag_1259_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__1___boxed(lean_object* v_args_1260_, lean_object* v_continueLet_1261_, lean_object* v_id_1262_, lean_object* v___y_1263_, lean_object* v___y_1264_, lean_object* v___y_1265_, lean_object* v___y_1266_){
_start:
{
lean_object* v_res_1267_; 
{
struct lean_results_1 _res = l_Lean_IR_ToIR_lowerLet___lam__1(v_args_1260_, v_continueLet_1261_, v_id_1262_, v___y_1263_, v___y_1264_, v___y_1265_);
v_res_1267_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1267_, 0, _res.v0);
}
lean_dec(v___y_1265_);
lean_dec_ref(v___y_1264_);
lean_dec(v___y_1263_);
return v_res_1267_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_IR_ToIR_lowerCode_spec__4___redArg(lean_object* v_upperBound_1268_, lean_object* v_a_1269_, lean_object* v_a_1270_, uint8_t v___x_1271_, lean_object* v_a_1272_, lean_object* v_b_1273_){
_start:
{
uint8_t v___x_1275_; 
v___x_1275_ = lean_nat_dec_lt(v_a_1272_, v_upperBound_1268_);
if (v___x_1275_ == 0)
{
uint8_t v_tag_1276_; 
lean_dec(v_a_1272_);
lean_dec(v_a_1270_);
v_tag_1276_ = 0;
struct lean_results_1 _res = {v_b_1273_, v_tag_1276_};
return _res;
}
else
{
lean_object* v___x_1277_; lean_object* v___x_1278_; lean_object* v_x_1279_; lean_object* v___x_1280_; lean_object* v___x_1281_; lean_object* v___x_1282_; lean_object* v___x_1283_; lean_object* v___x_1284_; lean_object* v___x_1285_; 
v___x_1277_ = l_Lean_IR_instInhabitedParam_default;
v___x_1278_ = lean_array_get_borrowed(v___x_1277_, v_a_1269_, v_a_1272_);
v_x_1279_ = lean_ctor_get(v___x_1278_, 0);
v___x_1280_ = lean_unsigned_to_nat(1u);
v___x_1281_ = lean_box(8);
lean_inc(v_a_1270_);
lean_inc(v_a_1272_);
v___x_1282_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_1282_, 0, v_a_1272_);
lean_ctor_set(v___x_1282_, 1, v_a_1270_);
lean_inc_n(v_x_1279_, 2);
v___x_1283_ = lean_alloc_ctor(6, 3, 2);
lean_ctor_set(v___x_1283_, 0, v_x_1279_);
lean_ctor_set(v___x_1283_, 1, v___x_1280_);
lean_ctor_set(v___x_1283_, 2, v_b_1273_);
lean_ctor_set_uint8(v___x_1283_, sizeof(void*)*3, v___x_1275_);
lean_ctor_set_uint8(v___x_1283_, sizeof(void*)*3 + 1, v___x_1271_);
v___x_1284_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1284_, 0, v_x_1279_);
lean_ctor_set(v___x_1284_, 1, v___x_1281_);
lean_ctor_set(v___x_1284_, 2, v___x_1282_);
lean_ctor_set(v___x_1284_, 3, v___x_1283_);
v___x_1285_ = lean_nat_add(v_a_1272_, v___x_1280_);
lean_dec(v_a_1272_);
v_a_1272_ = v___x_1285_;
v_b_1273_ = v___x_1284_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_IR_ToIR_lowerCode_spec__4___redArg___boxed(lean_object* v_upperBound_1288_, lean_object* v_a_1289_, lean_object* v_a_1290_, lean_object* v___x_1291_, lean_object* v_a_1292_, lean_object* v_b_1293_, lean_object* v___y_1294_){
_start:
{
uint8_t v___x_13288__boxed_1295_; lean_object* v_res_1296_; 
v___x_13288__boxed_1295_ = lean_unbox(v___x_1291_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_IR_ToIR_lowerCode_spec__4___redArg(v_upperBound_1288_, v_a_1289_, v_a_1290_, v___x_13288__boxed_1295_, v_a_1292_, v_b_1293_);
v_res_1296_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1296_, 0, _res.v0);
}
lean_dec_ref(v_a_1289_);
lean_dec(v_upperBound_1288_);
return v_res_1296_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__1___redArg(size_t v_sz_1297_, size_t v_i_1298_, lean_object* v_bs_1299_, lean_object* v___y_1300_){
_start:
{
uint8_t v___x_1302_; 
v___x_1302_ = lean_usize_dec_lt(v_i_1298_, v_sz_1297_);
if (v___x_1302_ == 0)
{
uint8_t v_tag_1303_; 
v_tag_1303_ = 0;
struct lean_results_1 _res = {v_bs_1299_, v_tag_1303_};
return _res;
}
else
{
lean_object* v_v_1304_; lean_object* v___x_1305_; lean_object* v_bs_x27_1306_; lean_object* v___y_1307_; uint8_t v___y_1308_; 
v_v_1304_ = lean_array_uget(v_bs_1299_, v_i_1298_);
v___x_1305_ = lean_unsigned_to_nat(0u);
v_bs_x27_1306_ = lean_array_uset(v_bs_1299_, v_i_1298_, v___x_1305_);
{
struct lean_results_1 _res = l_Lean_IR_ToIR_lowerParam___redArg(v_v_1304_, v___y_1300_);
v___y_1307_ = _res.v0;
v___y_1308_ = _res.v1;
}
if (v___y_1308_ == 0)
{
size_t v___x_1309_; size_t v___x_1310_; lean_object* v___x_1311_; 
v___x_1309_ = ((size_t)1ULL);
v___x_1310_ = lean_usize_add(v_i_1298_, v___x_1309_);
v___x_1311_ = lean_array_uset(v_bs_x27_1306_, v_i_1298_, v___y_1307_);
v_i_1298_ = v___x_1310_;
v_bs_1299_ = v___x_1311_;
goto _start;
}
else
{
uint8_t v_tag_1314_; 
lean_dec_ref(v_bs_x27_1306_);
v_tag_1314_ = 1;
struct lean_results_1 _res = {v___y_1307_, v_tag_1314_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__1___redArg___boxed(lean_object* v_sz_1315_, lean_object* v_i_1316_, lean_object* v_bs_1317_, lean_object* v___y_1318_, lean_object* v___y_1319_){
_start:
{
size_t v_sz_boxed_1320_; size_t v_i_boxed_1321_; lean_object* v_res_1322_; 
v_sz_boxed_1320_ = lean_unbox_usize(v_sz_1315_);
lean_dec(v_sz_1315_);
v_i_boxed_1321_ = lean_unbox_usize(v_i_1316_);
lean_dec(v_i_1316_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__1___redArg(v_sz_boxed_1320_, v_i_boxed_1321_, v_bs_1317_, v___y_1318_);
v_res_1322_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1322_, 0, _res.v0);
}
lean_dec(v___y_1318_);
return v_res_1322_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_lowerLet___lam__0(lean_object* v_fvarId_1323_, lean_object* v_k_1324_, lean_object* v_type_1325_, lean_object* v_e_1326_, lean_object* v___y_1327_, lean_object* v___y_1328_, lean_object* v___y_1329_){
_start:
{
lean_object* v___y_1331_; uint8_t v___y_1332_; 
{
struct lean_results_1 _res = l_Lean_IR_ToIR_bindVar___redArg(v_fvarId_1323_, v___y_1327_);
v___y_1331_ = _res.v0;
v___y_1332_ = _res.v1;
}
if (v___y_1332_ == 0)
{
lean_object* v___y_1333_; uint8_t v___y_1334_; 
{
struct lean_results_1 _res = l_Lean_IR_ToIR_lowerCode(v_k_1324_, v___y_1327_, v___y_1328_, v___y_1329_);
v___y_1333_ = _res.v0;
v___y_1334_ = _res.v1;
}
if (v___y_1334_ == 0)
{
lean_object* v___x_1335_; uint8_t v_tag_1336_; 
v___x_1335_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1335_, 0, v___y_1331_);
lean_ctor_set(v___x_1335_, 1, v_type_1325_);
lean_ctor_set(v___x_1335_, 2, v_e_1326_);
lean_ctor_set(v___x_1335_, 3, v___y_1333_);
v_tag_1336_ = 0;
struct lean_results_1 _res = {v___x_1335_, v_tag_1336_};
return _res;
}
else
{
lean_dec(v___y_1331_);
lean_dec_ref(v_e_1326_);
lean_dec(v_type_1325_);
struct lean_results_1 _res = {v___y_1333_, v___y_1334_};
return _res;
}
}
else
{
uint8_t v_tag_1337_; 
lean_dec_ref(v_e_1326_);
lean_dec(v_type_1325_);
lean_dec_ref(v_k_1324_);
v_tag_1337_ = 1;
struct lean_results_1 _res = {v___y_1331_, v_tag_1337_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__0___boxed(lean_object* v_fvarId_1338_, lean_object* v_k_1339_, lean_object* v_type_1340_, lean_object* v_e_1341_, lean_object* v___y_1342_, lean_object* v___y_1343_, lean_object* v___y_1344_, lean_object* v___y_1345_){
_start:
{
lean_object* v_res_1346_; 
{
struct lean_results_1 _res = l_Lean_IR_ToIR_lowerLet___lam__0(v_fvarId_1338_, v_k_1339_, v_type_1340_, v_e_1341_, v___y_1342_, v___y_1343_, v___y_1344_);
v_res_1346_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1346_, 0, _res.v0);
}
lean_dec(v___y_1344_);
lean_dec_ref(v___y_1343_);
lean_dec(v___y_1342_);
return v_res_1346_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_withGetFVarValue(lean_object* v_decl_1347_, lean_object* v_k_1348_, lean_object* v_fvarId_1349_, lean_object* v_f_1350_, lean_object* v_a_1351_, lean_object* v_a_1352_, lean_object* v_a_1353_){
_start:
{
lean_object* v___y_1355_; uint8_t v___y_1356_; 
{
struct lean_results_1 _res = l_Lean_IR_ToIR_getFVarValue___redArg(v_fvarId_1349_, v_a_1351_);
v___y_1355_ = _res.v0;
v___y_1356_ = _res.v1;
}
if (v___y_1356_ == 0)
{
if (!lean_is_scalar(v___y_1355_))
{
lean_object* v_id_1357_; lean_object* v___x_1358_; 
lean_dec_ref(v_k_1348_);
lean_dec_ref(v_decl_1347_);
v_id_1357_ = lean_ctor_get(v___y_1355_, 0);
lean_inc(v_id_1357_);
lean_dec_ref_known(v___y_1355_, 1);
lean_inc(v_a_1353_);
lean_inc_ref(v_a_1352_);
lean_inc(v_a_1351_);
v___x_1358_ = lean_apply_5(v_f_1350_, v_id_1357_, v_a_1351_, v_a_1352_, v_a_1353_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1358_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1358_);
lean_dec_ref(v___x_1358_);
return _res;
}
else
{
lean_dec_ref(v_f_1350_);
return l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_mkErased___redArg(v_decl_1347_, v_k_1348_, v_a_1351_, v_a_1352_, v_a_1353_);
}
}
else
{
uint8_t v_tag_1361_; 
lean_dec_ref(v_f_1350_);
lean_dec_ref(v_k_1348_);
lean_dec_ref(v_decl_1347_);
v_tag_1361_ = 1;
struct lean_results_1 _res = {v___y_1355_, v_tag_1361_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_lowerLet(lean_object* v_decl_1362_, lean_object* v_k_1363_, lean_object* v_a_1364_, lean_object* v_a_1365_, lean_object* v_a_1366_){
_start:
{
lean_object* v_fvarId_1368_; lean_object* v_type_1369_; lean_object* v_value_1370_; lean_object* v_type_1371_; lean_object* v_continueLet_1372_; 
v_fvarId_1368_ = lean_ctor_get(v_decl_1362_, 0);
v_type_1369_ = lean_ctor_get(v_decl_1362_, 2);
v_value_1370_ = lean_ctor_get(v_decl_1362_, 3);
lean_inc(v_value_1370_);
v_type_1371_ = l_Lean_IR_toIRType(v_type_1369_);
lean_inc(v_type_1371_);
lean_inc_ref(v_k_1363_);
lean_inc(v_fvarId_1368_);
v_continueLet_1372_ = lean_alloc_closure((void*)(l_Lean_IR_ToIR_lowerLet___lam__0___boxed), 8, 3);
lean_closure_set(v_continueLet_1372_, 0, v_fvarId_1368_);
lean_closure_set(v_continueLet_1372_, 1, v_k_1363_);
lean_closure_set(v_continueLet_1372_, 2, v_type_1371_);
switch(lean_obj_tag(v_value_1370_))
{
case 0:
{
lean_object* v_value_1373_; lean_object* v___x_1375_; uint8_t v_isShared_1376_; uint8_t v_isSharedCheck_1384_; 
lean_inc(v_fvarId_1368_);
lean_dec_ref(v_continueLet_1372_);
lean_dec_ref(v_decl_1362_);
v_value_1373_ = lean_ctor_get(v_value_1370_, 0);
v_isSharedCheck_1384_ = !lean_is_exclusive(v_value_1370_);
if (v_isSharedCheck_1384_ == 0)
{
v___x_1375_ = v_value_1370_;
v_isShared_1376_ = v_isSharedCheck_1384_;
goto v_resetjp_1374_;
}
else
{
lean_inc(v_value_1373_);
lean_dec(v_value_1370_);
v___x_1375_ = lean_box(0);
v_isShared_1376_ = v_isSharedCheck_1384_;
goto v_resetjp_1374_;
}
v_resetjp_1374_:
{
lean_object* v___x_1377_; lean_object* v_fst_1378_; lean_object* v___x_1380_; 
v___x_1377_ = l_Lean_IR_ToIR_lowerLitValue(v_value_1373_);
v_fst_1378_ = lean_ctor_get(v___x_1377_, 0);
lean_inc(v_fst_1378_);
lean_dec_ref(v___x_1377_);
if (v_isShared_1376_ == 0)
{
lean_ctor_set_tag(v___x_1375_, 11);
lean_ctor_set(v___x_1375_, 0, v_fst_1378_);
v___x_1380_ = v___x_1375_;
goto v_reusejp_1379_;
}
else
{
lean_object* v_reuseFailAlloc_1383_; 
v_reuseFailAlloc_1383_ = lean_alloc_ctor(11, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1383_, 0, v_fst_1378_);
v___x_1380_ = v_reuseFailAlloc_1383_;
goto v_reusejp_1379_;
}
v_reusejp_1379_:
{
return l_Lean_IR_ToIR_lowerLet___lam__0(v_fvarId_1368_, v_k_1363_, v_type_1371_, v___x_1380_, v_a_1364_, v_a_1365_, v_a_1366_);
}
}
}
case 1:
{
lean_dec_ref(v_continueLet_1372_);
lean_dec(v_type_1371_);
return l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_mkErased___redArg(v_decl_1362_, v_k_1363_, v_a_1364_, v_a_1365_, v_a_1366_);
}
case 4:
{
lean_object* v_fvarId_1387_; lean_object* v_args_1388_; lean_object* v___f_1389_; lean_object* v___y_1390_; uint8_t v___y_1391_; 
lean_dec(v_type_1371_);
v_fvarId_1387_ = lean_ctor_get(v_value_1370_, 0);
lean_inc(v_fvarId_1387_);
v_args_1388_ = lean_ctor_get(v_value_1370_, 1);
lean_inc_ref(v_args_1388_);
lean_dec_ref_known(v_value_1370_, 2);
v___f_1389_ = lean_alloc_closure((void*)(l_Lean_IR_ToIR_lowerLet___lam__1___boxed), 7, 2);
lean_closure_set(v___f_1389_, 0, v_args_1388_);
lean_closure_set(v___f_1389_, 1, v_continueLet_1372_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_withGetFVarValue(v_decl_1362_, v_k_1363_, v_fvarId_1387_, v___f_1389_, v_a_1364_, v_a_1365_, v_a_1366_);
v___y_1390_ = _res.v0;
v___y_1391_ = _res.v1;
}
lean_dec(v_fvarId_1387_);
struct lean_results_1 _res = {v___y_1390_, v___y_1391_};
return _res;
}
case 5:
{
lean_object* v_i_1392_; lean_object* v_args_1393_; lean_object* v___x_1395_; uint8_t v_isShared_1396_; uint8_t v_isSharedCheck_1419_; 
lean_inc(v_fvarId_1368_);
lean_dec_ref(v_continueLet_1372_);
lean_dec_ref(v_decl_1362_);
v_i_1392_ = lean_ctor_get(v_value_1370_, 0);
v_args_1393_ = lean_ctor_get(v_value_1370_, 1);
v_isSharedCheck_1419_ = !lean_is_exclusive(v_value_1370_);
if (v_isSharedCheck_1419_ == 0)
{
v___x_1395_ = v_value_1370_;
v_isShared_1396_ = v_isSharedCheck_1419_;
goto v_resetjp_1394_;
}
else
{
lean_inc(v_args_1393_);
lean_inc(v_i_1392_);
lean_dec(v_value_1370_);
v___x_1395_ = lean_box(0);
v_isShared_1396_ = v_isSharedCheck_1419_;
goto v_resetjp_1394_;
}
v_resetjp_1394_:
{
size_t v_sz_1397_; size_t v___x_1398_; lean_object* v___y_1399_; uint8_t v___y_1400_; 
v_sz_1397_ = lean_array_size(v_args_1393_);
v___x_1398_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerReturnValues_spec__0___redArg(v_sz_1397_, v___x_1398_, v_args_1393_, v_a_1364_);
v___y_1399_ = _res.v0;
v___y_1400_ = _res.v1;
}
if (v___y_1400_ == 0)
{
lean_object* v_name_1401_; lean_object* v_cidx_1402_; lean_object* v_size_1403_; lean_object* v_usize_1404_; lean_object* v_ssize_1405_; lean_object* v___x_1407_; uint8_t v_isShared_1408_; uint8_t v_isSharedCheck_1417_; 
v_name_1401_ = lean_ctor_get(v_i_1392_, 0);
v_cidx_1402_ = lean_ctor_get(v_i_1392_, 1);
v_size_1403_ = lean_ctor_get(v_i_1392_, 2);
v_usize_1404_ = lean_ctor_get(v_i_1392_, 3);
v_ssize_1405_ = lean_ctor_get(v_i_1392_, 4);
v_isSharedCheck_1417_ = !lean_is_exclusive(v_i_1392_);
if (v_isSharedCheck_1417_ == 0)
{
v___x_1407_ = v_i_1392_;
v_isShared_1408_ = v_isSharedCheck_1417_;
goto v_resetjp_1406_;
}
else
{
lean_inc(v_ssize_1405_);
lean_inc(v_usize_1404_);
lean_inc(v_size_1403_);
lean_inc(v_cidx_1402_);
lean_inc(v_name_1401_);
lean_dec(v_i_1392_);
v___x_1407_ = lean_box(0);
v_isShared_1408_ = v_isSharedCheck_1417_;
goto v_resetjp_1406_;
}
v_resetjp_1406_:
{
lean_object* v___x_1410_; 
if (v_isShared_1408_ == 0)
{
v___x_1410_ = v___x_1407_;
goto v_reusejp_1409_;
}
else
{
lean_object* v_reuseFailAlloc_1416_; 
v_reuseFailAlloc_1416_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1416_, 0, v_name_1401_);
lean_ctor_set(v_reuseFailAlloc_1416_, 1, v_cidx_1402_);
lean_ctor_set(v_reuseFailAlloc_1416_, 2, v_size_1403_);
lean_ctor_set(v_reuseFailAlloc_1416_, 3, v_usize_1404_);
lean_ctor_set(v_reuseFailAlloc_1416_, 4, v_ssize_1405_);
v___x_1410_ = v_reuseFailAlloc_1416_;
goto v_reusejp_1409_;
}
v_reusejp_1409_:
{
lean_object* v___x_1412_; 
if (v_isShared_1396_ == 0)
{
lean_ctor_set_tag(v___x_1395_, 0);
lean_ctor_set(v___x_1395_, 1, v___y_1399_);
lean_ctor_set(v___x_1395_, 0, v___x_1410_);
v___x_1412_ = v___x_1395_;
goto v_reusejp_1411_;
}
else
{
lean_object* v_reuseFailAlloc_1415_; 
v_reuseFailAlloc_1415_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1415_, 0, v___x_1410_);
lean_ctor_set(v_reuseFailAlloc_1415_, 1, v___y_1399_);
v___x_1412_ = v_reuseFailAlloc_1415_;
goto v_reusejp_1411_;
}
v_reusejp_1411_:
{
return l_Lean_IR_ToIR_lowerLet___lam__0(v_fvarId_1368_, v_k_1363_, v_type_1371_, v___x_1412_, v_a_1364_, v_a_1365_, v_a_1366_);
}
}
}
}
else
{
uint8_t v_tag_1418_; 
lean_del_object(v___x_1395_);
lean_dec_ref(v_i_1392_);
lean_dec(v_type_1371_);
lean_dec(v_fvarId_1368_);
lean_dec_ref(v_k_1363_);
v_tag_1418_ = 1;
struct lean_results_1 _res = {v___y_1399_, v_tag_1418_};
return _res;
}
}
}
case 6:
{
lean_object* v_i_1420_; lean_object* v_var_1421_; lean_object* v___f_1422_; lean_object* v___y_1423_; uint8_t v___y_1424_; 
lean_dec(v_type_1371_);
v_i_1420_ = lean_ctor_get(v_value_1370_, 0);
lean_inc(v_i_1420_);
v_var_1421_ = lean_ctor_get(v_value_1370_, 1);
lean_inc(v_var_1421_);
lean_dec_ref_known(v_value_1370_, 2);
v___f_1422_ = lean_alloc_closure((void*)(l_Lean_IR_ToIR_lowerLet___lam__2___boxed), 7, 2);
lean_closure_set(v___f_1422_, 0, v_i_1420_);
lean_closure_set(v___f_1422_, 1, v_continueLet_1372_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_withGetFVarValue(v_decl_1362_, v_k_1363_, v_var_1421_, v___f_1422_, v_a_1364_, v_a_1365_, v_a_1366_);
v___y_1423_ = _res.v0;
v___y_1424_ = _res.v1;
}
lean_dec(v_var_1421_);
struct lean_results_1 _res = {v___y_1423_, v___y_1424_};
return _res;
}
case 7:
{
lean_object* v_i_1425_; lean_object* v_var_1426_; lean_object* v___f_1427_; lean_object* v___y_1428_; uint8_t v___y_1429_; 
lean_dec(v_type_1371_);
v_i_1425_ = lean_ctor_get(v_value_1370_, 0);
lean_inc(v_i_1425_);
v_var_1426_ = lean_ctor_get(v_value_1370_, 1);
lean_inc(v_var_1426_);
lean_dec_ref_known(v_value_1370_, 2);
v___f_1427_ = lean_alloc_closure((void*)(l_Lean_IR_ToIR_lowerLet___lam__3___boxed), 7, 2);
lean_closure_set(v___f_1427_, 0, v_i_1425_);
lean_closure_set(v___f_1427_, 1, v_continueLet_1372_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_withGetFVarValue(v_decl_1362_, v_k_1363_, v_var_1426_, v___f_1427_, v_a_1364_, v_a_1365_, v_a_1366_);
v___y_1428_ = _res.v0;
v___y_1429_ = _res.v1;
}
lean_dec(v_var_1426_);
struct lean_results_1 _res = {v___y_1428_, v___y_1429_};
return _res;
}
case 8:
{
lean_object* v_n_1430_; lean_object* v_offset_1431_; lean_object* v_var_1432_; lean_object* v___f_1433_; lean_object* v___y_1434_; uint8_t v___y_1435_; 
lean_dec(v_type_1371_);
v_n_1430_ = lean_ctor_get(v_value_1370_, 0);
lean_inc(v_n_1430_);
v_offset_1431_ = lean_ctor_get(v_value_1370_, 1);
lean_inc(v_offset_1431_);
v_var_1432_ = lean_ctor_get(v_value_1370_, 2);
lean_inc(v_var_1432_);
lean_dec_ref_known(v_value_1370_, 3);
v___f_1433_ = lean_alloc_closure((void*)(l_Lean_IR_ToIR_lowerLet___lam__4___boxed), 8, 3);
lean_closure_set(v___f_1433_, 0, v_n_1430_);
lean_closure_set(v___f_1433_, 1, v_offset_1431_);
lean_closure_set(v___f_1433_, 2, v_continueLet_1372_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_withGetFVarValue(v_decl_1362_, v_k_1363_, v_var_1432_, v___f_1433_, v_a_1364_, v_a_1365_, v_a_1366_);
v___y_1434_ = _res.v0;
v___y_1435_ = _res.v1;
}
lean_dec(v_var_1432_);
struct lean_results_1 _res = {v___y_1434_, v___y_1435_};
return _res;
}
case 9:
{
lean_object* v_fn_1436_; lean_object* v_args_1437_; size_t v_sz_1438_; size_t v___x_1439_; lean_object* v___y_1440_; uint8_t v___y_1441_; 
lean_inc(v_fvarId_1368_);
lean_dec_ref(v_continueLet_1372_);
lean_dec_ref(v_decl_1362_);
v_fn_1436_ = lean_ctor_get(v_value_1370_, 0);
lean_inc(v_fn_1436_);
v_args_1437_ = lean_ctor_get(v_value_1370_, 1);
lean_inc_ref(v_args_1437_);
lean_dec_ref_known(v_value_1370_, 2);
v_sz_1438_ = lean_array_size(v_args_1437_);
v___x_1439_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerReturnValues_spec__0___redArg(v_sz_1438_, v___x_1439_, v_args_1437_, v_a_1364_);
v___y_1440_ = _res.v0;
v___y_1441_ = _res.v1;
}
if (v___y_1441_ == 0)
{
lean_object* v___y_1442_; uint8_t v___y_1443_; 
{
struct lean_results_1 _res = l_Lean_IR_ToIR_getDeclModule___redArg(v_fn_1436_, v_a_1366_);
v___y_1442_ = _res.v0;
v___y_1443_ = _res.v1;
}
if (v___y_1443_ == 0)
{
lean_object* v___x_1444_; 
v___x_1444_ = lean_alloc_ctor(6, 3, 0);
lean_ctor_set(v___x_1444_, 0, v_fn_1436_);
lean_ctor_set(v___x_1444_, 1, v___y_1440_);
lean_ctor_set(v___x_1444_, 2, v___y_1442_);
return l_Lean_IR_ToIR_lowerLet___lam__0(v_fvarId_1368_, v_k_1363_, v_type_1371_, v___x_1444_, v_a_1364_, v_a_1365_, v_a_1366_);
}
else
{
uint8_t v_tag_1447_; 
lean_dec(v___y_1440_);
lean_dec(v_fn_1436_);
lean_dec(v_type_1371_);
lean_dec(v_fvarId_1368_);
lean_dec_ref(v_k_1363_);
v_tag_1447_ = 1;
struct lean_results_1 _res = {v___y_1442_, v_tag_1447_};
return _res;
}
}
else
{
uint8_t v_tag_1448_; 
lean_dec(v_fn_1436_);
lean_dec(v_type_1371_);
lean_dec(v_fvarId_1368_);
lean_dec_ref(v_k_1363_);
v_tag_1448_ = 1;
struct lean_results_1 _res = {v___y_1440_, v_tag_1448_};
return _res;
}
}
case 10:
{
lean_object* v_fn_1449_; lean_object* v_args_1450_; size_t v_sz_1451_; size_t v___x_1452_; lean_object* v___y_1453_; uint8_t v___y_1454_; 
lean_inc(v_fvarId_1368_);
lean_dec_ref(v_continueLet_1372_);
lean_dec_ref(v_decl_1362_);
v_fn_1449_ = lean_ctor_get(v_value_1370_, 0);
lean_inc(v_fn_1449_);
v_args_1450_ = lean_ctor_get(v_value_1370_, 1);
lean_inc_ref(v_args_1450_);
lean_dec_ref_known(v_value_1370_, 2);
v_sz_1451_ = lean_array_size(v_args_1450_);
v___x_1452_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerReturnValues_spec__0___redArg(v_sz_1451_, v___x_1452_, v_args_1450_, v_a_1364_);
v___y_1453_ = _res.v0;
v___y_1454_ = _res.v1;
}
if (v___y_1454_ == 0)
{
lean_object* v___y_1455_; uint8_t v___y_1456_; 
{
struct lean_results_1 _res = l_Lean_IR_ToIR_getDeclModule___redArg(v_fn_1449_, v_a_1366_);
v___y_1455_ = _res.v0;
v___y_1456_ = _res.v1;
}
if (v___y_1456_ == 0)
{
lean_object* v___x_1457_; 
v___x_1457_ = lean_alloc_ctor(7, 3, 0);
lean_ctor_set(v___x_1457_, 0, v_fn_1449_);
lean_ctor_set(v___x_1457_, 1, v___y_1453_);
lean_ctor_set(v___x_1457_, 2, v___y_1455_);
return l_Lean_IR_ToIR_lowerLet___lam__0(v_fvarId_1368_, v_k_1363_, v_type_1371_, v___x_1457_, v_a_1364_, v_a_1365_, v_a_1366_);
}
else
{
uint8_t v_tag_1460_; 
lean_dec(v___y_1453_);
lean_dec(v_fn_1449_);
lean_dec(v_type_1371_);
lean_dec(v_fvarId_1368_);
lean_dec_ref(v_k_1363_);
v_tag_1460_ = 1;
struct lean_results_1 _res = {v___y_1455_, v_tag_1460_};
return _res;
}
}
else
{
uint8_t v_tag_1461_; 
lean_dec(v_fn_1449_);
lean_dec(v_type_1371_);
lean_dec(v_fvarId_1368_);
lean_dec_ref(v_k_1363_);
v_tag_1461_ = 1;
struct lean_results_1 _res = {v___y_1453_, v_tag_1461_};
return _res;
}
}
case 11:
{
lean_object* v_n_1462_; lean_object* v_var_1463_; lean_object* v___f_1464_; lean_object* v___y_1465_; uint8_t v___y_1466_; 
lean_dec(v_type_1371_);
v_n_1462_ = lean_ctor_get(v_value_1370_, 0);
lean_inc(v_n_1462_);
v_var_1463_ = lean_ctor_get(v_value_1370_, 1);
lean_inc(v_var_1463_);
lean_dec_ref_known(v_value_1370_, 2);
v___f_1464_ = lean_alloc_closure((void*)(l_Lean_IR_ToIR_lowerLet___lam__5___boxed), 7, 2);
lean_closure_set(v___f_1464_, 0, v_n_1462_);
lean_closure_set(v___f_1464_, 1, v_continueLet_1372_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_withGetFVarValue(v_decl_1362_, v_k_1363_, v_var_1463_, v___f_1464_, v_a_1364_, v_a_1365_, v_a_1366_);
v___y_1465_ = _res.v0;
v___y_1466_ = _res.v1;
}
lean_dec(v_var_1463_);
struct lean_results_1 _res = {v___y_1465_, v___y_1466_};
return _res;
}
case 12:
{
lean_object* v_var_1467_; lean_object* v_i_1468_; uint8_t v_updateHeader_1469_; lean_object* v_args_1470_; lean_object* v___x_1471_; lean_object* v___f_1472_; lean_object* v___y_1473_; uint8_t v___y_1474_; 
lean_dec(v_type_1371_);
v_var_1467_ = lean_ctor_get(v_value_1370_, 0);
lean_inc(v_var_1467_);
v_i_1468_ = lean_ctor_get(v_value_1370_, 1);
lean_inc_ref(v_i_1468_);
v_updateHeader_1469_ = lean_ctor_get_uint8(v_value_1370_, sizeof(void*)*3);
v_args_1470_ = lean_ctor_get(v_value_1370_, 2);
lean_inc_ref(v_args_1470_);
lean_dec_ref_known(v_value_1370_, 3);
v___x_1471_ = lean_box(v_updateHeader_1469_);
v___f_1472_ = lean_alloc_closure((void*)(l_Lean_IR_ToIR_lowerLet___lam__6___boxed), 9, 4);
lean_closure_set(v___f_1472_, 0, v_args_1470_);
lean_closure_set(v___f_1472_, 1, v_i_1468_);
lean_closure_set(v___f_1472_, 2, v___x_1471_);
lean_closure_set(v___f_1472_, 3, v_continueLet_1372_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_withGetFVarValue(v_decl_1362_, v_k_1363_, v_var_1467_, v___f_1472_, v_a_1364_, v_a_1365_, v_a_1366_);
v___y_1473_ = _res.v0;
v___y_1474_ = _res.v1;
}
lean_dec(v_var_1467_);
struct lean_results_1 _res = {v___y_1473_, v___y_1474_};
return _res;
}
case 13:
{
lean_object* v_ty_1475_; lean_object* v_fvarId_1476_; lean_object* v___f_1477_; lean_object* v___y_1478_; uint8_t v___y_1479_; 
lean_dec(v_type_1371_);
v_ty_1475_ = lean_ctor_get(v_value_1370_, 0);
lean_inc_ref(v_ty_1475_);
v_fvarId_1476_ = lean_ctor_get(v_value_1370_, 1);
lean_inc(v_fvarId_1476_);
lean_dec_ref_known(v_value_1370_, 2);
v___f_1477_ = lean_alloc_closure((void*)(l_Lean_IR_ToIR_lowerLet___lam__7___boxed), 7, 2);
lean_closure_set(v___f_1477_, 0, v_ty_1475_);
lean_closure_set(v___f_1477_, 1, v_continueLet_1372_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_withGetFVarValue(v_decl_1362_, v_k_1363_, v_fvarId_1476_, v___f_1477_, v_a_1364_, v_a_1365_, v_a_1366_);
v___y_1478_ = _res.v0;
v___y_1479_ = _res.v1;
}
lean_dec(v_fvarId_1476_);
struct lean_results_1 _res = {v___y_1478_, v___y_1479_};
return _res;
}
case 14:
{
lean_object* v_fvarId_1480_; lean_object* v___f_1481_; lean_object* v___y_1482_; uint8_t v___y_1483_; 
lean_dec(v_type_1371_);
v_fvarId_1480_ = lean_ctor_get(v_value_1370_, 0);
lean_inc(v_fvarId_1480_);
lean_dec_ref_known(v_value_1370_, 1);
v___f_1481_ = lean_alloc_closure((void*)(l_Lean_IR_ToIR_lowerLet___lam__8___boxed), 6, 1);
lean_closure_set(v___f_1481_, 0, v_continueLet_1372_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_withGetFVarValue(v_decl_1362_, v_k_1363_, v_fvarId_1480_, v___f_1481_, v_a_1364_, v_a_1365_, v_a_1366_);
v___y_1482_ = _res.v0;
v___y_1483_ = _res.v1;
}
lean_dec(v_fvarId_1480_);
struct lean_results_1 _res = {v___y_1482_, v___y_1483_};
return _res;
}
case 15:
{
lean_object* v_fvarId_1484_; lean_object* v___f_1485_; lean_object* v___y_1486_; uint8_t v___y_1487_; 
lean_dec(v_type_1371_);
v_fvarId_1484_ = lean_ctor_get(v_value_1370_, 0);
lean_inc(v_fvarId_1484_);
lean_dec_ref_known(v_value_1370_, 1);
v___f_1485_ = lean_alloc_closure((void*)(l_Lean_IR_ToIR_lowerLet___lam__9___boxed), 6, 1);
lean_closure_set(v___f_1485_, 0, v_continueLet_1372_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_withGetFVarValue(v_decl_1362_, v_k_1363_, v_fvarId_1484_, v___f_1485_, v_a_1364_, v_a_1365_, v_a_1366_);
v___y_1486_ = _res.v0;
v___y_1487_ = _res.v1;
}
lean_dec(v_fvarId_1484_);
struct lean_results_1 _res = {v___y_1486_, v___y_1487_};
return _res;
}
default: LEAN_UNREACHABLE();
}
}
}
static lean_object* _init_l_Lean_IR_ToIR_lowerCode___closed__2(void){
_start:
{
lean_object* v___x_1490_; lean_object* v___x_1491_; lean_object* v___x_1492_; lean_object* v___x_1493_; lean_object* v___x_1494_; lean_object* v___x_1495_; 
v___x_1490_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__1));
v___x_1491_ = lean_unsigned_to_nat(15u);
v___x_1492_ = lean_unsigned_to_nat(186u);
v___x_1493_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__0));
v___x_1494_ = ((lean_object*)(l_Lean_IR_ToIR_lowerReturnValues___closed__2));
v___x_1495_ = l_mkPanicMessageWithDecl(v___x_1494_, v___x_1493_, v___x_1492_, v___x_1491_, v___x_1490_);
return v___x_1495_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_lowerAlt(lean_object* v_a_1496_, lean_object* v_a_1497_, lean_object* v_a_1498_, lean_object* v_a_1499_){
_start:
{
if (lean_ptr_tag(v_a_1496_) == 1)
{
lean_object* v_info_1501_; lean_object* v_code_1502_; lean_object* v___x_1504_; uint8_t v_isShared_1505_; uint8_t v_isSharedCheck_1525_; 
v_info_1501_ = lean_ctor_get(v_a_1496_, 0);
v_code_1502_ = lean_ctor_get(v_a_1496_, 1);
v_isSharedCheck_1525_ = !lean_is_exclusive(v_a_1496_);
if (v_isSharedCheck_1525_ == 0)
{
v___x_1504_ = v_a_1496_;
v_isShared_1505_ = v_isSharedCheck_1525_;
goto v_resetjp_1503_;
}
else
{
lean_inc(v_code_1502_);
lean_inc(v_info_1501_);
lean_dec(v_a_1496_);
v___x_1504_ = lean_box(0);
v_isShared_1505_ = v_isSharedCheck_1525_;
goto v_resetjp_1503_;
}
v_resetjp_1503_:
{
lean_object* v___y_1506_; uint8_t v___y_1507_; 
{
struct lean_results_1 _res = l_Lean_IR_ToIR_lowerCode(v_code_1502_, v_a_1497_, v_a_1498_, v_a_1499_);
v___y_1506_ = _res.v0;
v___y_1507_ = _res.v1;
}
if (v___y_1507_ == 0)
{
lean_object* v_name_1508_; lean_object* v_cidx_1509_; lean_object* v_size_1510_; lean_object* v_usize_1511_; lean_object* v_ssize_1512_; lean_object* v___x_1514_; uint8_t v_isShared_1515_; uint8_t v_isSharedCheck_1523_; 
v_name_1508_ = lean_ctor_get(v_info_1501_, 0);
v_cidx_1509_ = lean_ctor_get(v_info_1501_, 1);
v_size_1510_ = lean_ctor_get(v_info_1501_, 2);
v_usize_1511_ = lean_ctor_get(v_info_1501_, 3);
v_ssize_1512_ = lean_ctor_get(v_info_1501_, 4);
v_isSharedCheck_1523_ = !lean_is_exclusive(v_info_1501_);
if (v_isSharedCheck_1523_ == 0)
{
v___x_1514_ = v_info_1501_;
v_isShared_1515_ = v_isSharedCheck_1523_;
goto v_resetjp_1513_;
}
else
{
lean_inc(v_ssize_1512_);
lean_inc(v_usize_1511_);
lean_inc(v_size_1510_);
lean_inc(v_cidx_1509_);
lean_inc(v_name_1508_);
lean_dec(v_info_1501_);
v___x_1514_ = lean_box(0);
v_isShared_1515_ = v_isSharedCheck_1523_;
goto v_resetjp_1513_;
}
v_resetjp_1513_:
{
lean_object* v___x_1517_; 
if (v_isShared_1515_ == 0)
{
v___x_1517_ = v___x_1514_;
goto v_reusejp_1516_;
}
else
{
lean_object* v_reuseFailAlloc_1522_; 
v_reuseFailAlloc_1522_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1522_, 0, v_name_1508_);
lean_ctor_set(v_reuseFailAlloc_1522_, 1, v_cidx_1509_);
lean_ctor_set(v_reuseFailAlloc_1522_, 2, v_size_1510_);
lean_ctor_set(v_reuseFailAlloc_1522_, 3, v_usize_1511_);
lean_ctor_set(v_reuseFailAlloc_1522_, 4, v_ssize_1512_);
v___x_1517_ = v_reuseFailAlloc_1522_;
goto v_reusejp_1516_;
}
v_reusejp_1516_:
{
lean_object* v___x_1519_; 
if (v_isShared_1505_ == 0)
{
lean_ctor_set_tag(v___x_1504_, 0);
lean_ctor_set(v___x_1504_, 1, v___y_1506_);
lean_ctor_set(v___x_1504_, 0, v___x_1517_);
v___x_1519_ = v___x_1504_;
goto v_reusejp_1518_;
}
else
{
lean_object* v_reuseFailAlloc_1521_; 
v_reuseFailAlloc_1521_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1521_, 0, v___x_1517_);
lean_ctor_set(v_reuseFailAlloc_1521_, 1, v___y_1506_);
v___x_1519_ = v_reuseFailAlloc_1521_;
goto v_reusejp_1518_;
}
v_reusejp_1518_:
{
uint8_t v_tag_1520_; 
v_tag_1520_ = 0;
struct lean_results_1 _res = {v___x_1519_, v_tag_1520_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1524_; 
lean_del_object(v___x_1504_);
lean_dec_ref(v_info_1501_);
v_tag_1524_ = 1;
struct lean_results_1 _res = {v___y_1506_, v_tag_1524_};
return _res;
}
}
}
else
{
lean_object* v_code_1526_; lean_object* v___x_1528_; uint8_t v_isShared_1529_; uint8_t v_isSharedCheck_1537_; 
v_code_1526_ = lean_ctor_get(v_a_1496_, 0);
v_isSharedCheck_1537_ = !lean_is_exclusive(v_a_1496_);
if (v_isSharedCheck_1537_ == 0)
{
v___x_1528_ = v_a_1496_;
v_isShared_1529_ = v_isSharedCheck_1537_;
goto v_resetjp_1527_;
}
else
{
lean_inc(v_code_1526_);
lean_dec(v_a_1496_);
v___x_1528_ = lean_box(0);
v_isShared_1529_ = v_isSharedCheck_1537_;
goto v_resetjp_1527_;
}
v_resetjp_1527_:
{
lean_object* v___y_1530_; uint8_t v___y_1531_; 
{
struct lean_results_1 _res = l_Lean_IR_ToIR_lowerCode(v_code_1526_, v_a_1497_, v_a_1498_, v_a_1499_);
v___y_1530_ = _res.v0;
v___y_1531_ = _res.v1;
}
if (v___y_1531_ == 0)
{
lean_object* v___x_1533_; 
if (v_isShared_1529_ == 0)
{
lean_ctor_set_tag(v___x_1528_, 1);
lean_ctor_set(v___x_1528_, 0, v___y_1530_);
v___x_1533_ = v___x_1528_;
goto v_reusejp_1532_;
}
else
{
lean_object* v_reuseFailAlloc_1535_; 
v_reuseFailAlloc_1535_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1535_, 0, v___y_1530_);
v___x_1533_ = v_reuseFailAlloc_1535_;
goto v_reusejp_1532_;
}
v_reusejp_1532_:
{
uint8_t v_tag_1534_; 
v_tag_1534_ = 0;
struct lean_results_1 _res = {v___x_1533_, v_tag_1534_};
return _res;
}
}
else
{
uint8_t v_tag_1536_; 
lean_del_object(v___x_1528_);
v_tag_1536_ = 1;
struct lean_results_1 _res = {v___y_1530_, v_tag_1536_};
return _res;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__2(size_t v_sz_1538_, size_t v_i_1539_, lean_object* v_bs_1540_, lean_object* v___y_1541_, lean_object* v___y_1542_, lean_object* v___y_1543_){
_start:
{
uint8_t v___x_1545_; 
v___x_1545_ = lean_usize_dec_lt(v_i_1539_, v_sz_1538_);
if (v___x_1545_ == 0)
{
uint8_t v_tag_1546_; 
v_tag_1546_ = 0;
struct lean_results_1 _res = {v_bs_1540_, v_tag_1546_};
return _res;
}
else
{
lean_object* v_v_1547_; lean_object* v___x_1548_; lean_object* v_bs_x27_1549_; lean_object* v___y_1550_; uint8_t v___y_1551_; 
v_v_1547_ = lean_array_uget(v_bs_1540_, v_i_1539_);
v___x_1548_ = lean_unsigned_to_nat(0u);
v_bs_x27_1549_ = lean_array_uset(v_bs_1540_, v_i_1539_, v___x_1548_);
{
struct lean_results_1 _res = l_Lean_IR_ToIR_lowerAlt(v_v_1547_, v___y_1541_, v___y_1542_, v___y_1543_);
v___y_1550_ = _res.v0;
v___y_1551_ = _res.v1;
}
if (v___y_1551_ == 0)
{
size_t v___x_1552_; size_t v___x_1553_; lean_object* v___x_1554_; 
v___x_1552_ = ((size_t)1ULL);
v___x_1553_ = lean_usize_add(v_i_1539_, v___x_1552_);
v___x_1554_ = lean_array_uset(v_bs_x27_1549_, v_i_1539_, v___y_1550_);
v_i_1539_ = v___x_1553_;
v_bs_1540_ = v___x_1554_;
goto _start;
}
else
{
uint8_t v_tag_1557_; 
lean_dec_ref(v_bs_x27_1549_);
v_tag_1557_ = 1;
struct lean_results_1 _res = {v___y_1550_, v_tag_1557_};
return _res;
}
}
}
}
static lean_object* _init_l_Lean_IR_ToIR_lowerCode___closed__3(void){
_start:
{
lean_object* v___x_1558_; lean_object* v___x_1559_; lean_object* v___x_1560_; lean_object* v___x_1561_; lean_object* v___x_1562_; lean_object* v___x_1563_; 
v___x_1558_ = ((lean_object*)(l_Lean_IR_ToIR_lowerReturnValues___closed__4));
v___x_1559_ = lean_unsigned_to_nat(53u);
v___x_1560_ = lean_unsigned_to_nat(153u);
v___x_1561_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__0));
v___x_1562_ = ((lean_object*)(l_Lean_IR_ToIR_lowerReturnValues___closed__2));
v___x_1563_ = l_mkPanicMessageWithDecl(v___x_1562_, v___x_1561_, v___x_1560_, v___x_1559_, v___x_1558_);
return v___x_1563_;
}
}
static lean_object* _init_l_Lean_IR_ToIR_lowerCode___closed__4(void){
_start:
{
lean_object* v___x_1564_; lean_object* v___x_1565_; lean_object* v___x_1566_; lean_object* v___x_1567_; lean_object* v___x_1568_; lean_object* v___x_1569_; 
v___x_1564_ = ((lean_object*)(l_Lean_IR_ToIR_lowerReturnValues___closed__4));
v___x_1565_ = lean_unsigned_to_nat(44u);
v___x_1566_ = lean_unsigned_to_nat(164u);
v___x_1567_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__0));
v___x_1568_ = ((lean_object*)(l_Lean_IR_ToIR_lowerReturnValues___closed__2));
v___x_1569_ = l_mkPanicMessageWithDecl(v___x_1568_, v___x_1567_, v___x_1566_, v___x_1565_, v___x_1564_);
return v___x_1569_;
}
}
static lean_object* _init_l_Lean_IR_ToIR_lowerCode___closed__5(void){
_start:
{
lean_object* v___x_1570_; lean_object* v___x_1571_; lean_object* v___x_1572_; lean_object* v___x_1573_; lean_object* v___x_1574_; lean_object* v___x_1575_; 
v___x_1570_ = ((lean_object*)(l_Lean_IR_ToIR_lowerReturnValues___closed__4));
v___x_1571_ = lean_unsigned_to_nat(44u);
v___x_1572_ = lean_unsigned_to_nat(172u);
v___x_1573_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__0));
v___x_1574_ = ((lean_object*)(l_Lean_IR_ToIR_lowerReturnValues___closed__2));
v___x_1575_ = l_mkPanicMessageWithDecl(v___x_1574_, v___x_1573_, v___x_1572_, v___x_1571_, v___x_1570_);
return v___x_1575_;
}
}
static lean_object* _init_l_Lean_IR_ToIR_lowerCode___closed__6(void){
_start:
{
lean_object* v___x_1576_; lean_object* v___x_1577_; lean_object* v___x_1578_; lean_object* v___x_1579_; lean_object* v___x_1580_; lean_object* v___x_1581_; 
v___x_1576_ = ((lean_object*)(l_Lean_IR_ToIR_lowerReturnValues___closed__4));
v___x_1577_ = lean_unsigned_to_nat(34u);
v___x_1578_ = lean_unsigned_to_nat(171u);
v___x_1579_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__0));
v___x_1580_ = ((lean_object*)(l_Lean_IR_ToIR_lowerReturnValues___closed__2));
v___x_1581_ = l_mkPanicMessageWithDecl(v___x_1580_, v___x_1579_, v___x_1578_, v___x_1577_, v___x_1576_);
return v___x_1581_;
}
}
static lean_object* _init_l_Lean_IR_ToIR_lowerCode___closed__7(void){
_start:
{
lean_object* v___x_1582_; lean_object* v___x_1583_; lean_object* v___x_1584_; lean_object* v___x_1585_; lean_object* v___x_1586_; lean_object* v___x_1587_; 
v___x_1582_ = ((lean_object*)(l_Lean_IR_ToIR_lowerReturnValues___closed__4));
v___x_1583_ = lean_unsigned_to_nat(44u);
v___x_1584_ = lean_unsigned_to_nat(168u);
v___x_1585_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__0));
v___x_1586_ = ((lean_object*)(l_Lean_IR_ToIR_lowerReturnValues___closed__2));
v___x_1587_ = l_mkPanicMessageWithDecl(v___x_1586_, v___x_1585_, v___x_1584_, v___x_1583_, v___x_1582_);
return v___x_1587_;
}
}
static lean_object* _init_l_Lean_IR_ToIR_lowerCode___closed__8(void){
_start:
{
lean_object* v___x_1588_; lean_object* v___x_1589_; lean_object* v___x_1590_; lean_object* v___x_1591_; lean_object* v___x_1592_; lean_object* v___x_1593_; 
v___x_1588_ = ((lean_object*)(l_Lean_IR_ToIR_lowerReturnValues___closed__4));
v___x_1589_ = lean_unsigned_to_nat(34u);
v___x_1590_ = lean_unsigned_to_nat(167u);
v___x_1591_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__0));
v___x_1592_ = ((lean_object*)(l_Lean_IR_ToIR_lowerReturnValues___closed__2));
v___x_1593_ = l_mkPanicMessageWithDecl(v___x_1592_, v___x_1591_, v___x_1590_, v___x_1589_, v___x_1588_);
return v___x_1593_;
}
}
static lean_object* _init_l_Lean_IR_ToIR_lowerCode___closed__9(void){
_start:
{
lean_object* v___x_1594_; lean_object* v___x_1595_; lean_object* v___x_1596_; lean_object* v___x_1597_; lean_object* v___x_1598_; lean_object* v___x_1599_; 
v___x_1594_ = ((lean_object*)(l_Lean_IR_ToIR_lowerReturnValues___closed__4));
v___x_1595_ = lean_unsigned_to_nat(41u);
v___x_1596_ = lean_unsigned_to_nat(175u);
v___x_1597_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__0));
v___x_1598_ = ((lean_object*)(l_Lean_IR_ToIR_lowerReturnValues___closed__2));
v___x_1599_ = l_mkPanicMessageWithDecl(v___x_1598_, v___x_1597_, v___x_1596_, v___x_1595_, v___x_1594_);
return v___x_1599_;
}
}
static lean_object* _init_l_Lean_IR_ToIR_lowerCode___closed__10(void){
_start:
{
lean_object* v___x_1600_; lean_object* v___x_1601_; lean_object* v___x_1602_; lean_object* v___x_1603_; lean_object* v___x_1604_; lean_object* v___x_1605_; 
v___x_1600_ = ((lean_object*)(l_Lean_IR_ToIR_lowerReturnValues___closed__4));
v___x_1601_ = lean_unsigned_to_nat(41u);
v___x_1602_ = lean_unsigned_to_nat(178u);
v___x_1603_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__0));
v___x_1604_ = ((lean_object*)(l_Lean_IR_ToIR_lowerReturnValues___closed__2));
v___x_1605_ = l_mkPanicMessageWithDecl(v___x_1604_, v___x_1603_, v___x_1602_, v___x_1601_, v___x_1600_);
return v___x_1605_;
}
}
static lean_object* _init_l_Lean_IR_ToIR_lowerCode___closed__11(void){
_start:
{
lean_object* v___x_1606_; lean_object* v___x_1607_; lean_object* v___x_1608_; lean_object* v___x_1609_; lean_object* v___x_1610_; lean_object* v___x_1611_; 
v___x_1606_ = ((lean_object*)(l_Lean_IR_ToIR_lowerReturnValues___closed__4));
v___x_1607_ = lean_unsigned_to_nat(41u);
v___x_1608_ = lean_unsigned_to_nat(181u);
v___x_1609_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__0));
v___x_1610_ = ((lean_object*)(l_Lean_IR_ToIR_lowerReturnValues___closed__2));
v___x_1611_ = l_mkPanicMessageWithDecl(v___x_1610_, v___x_1609_, v___x_1608_, v___x_1607_, v___x_1606_);
return v___x_1611_;
}
}
static lean_object* _init_l_Lean_IR_ToIR_lowerCode___closed__12(void){
_start:
{
lean_object* v___x_1612_; lean_object* v___x_1613_; lean_object* v___x_1614_; lean_object* v___x_1615_; lean_object* v___x_1616_; lean_object* v___x_1617_; 
v___x_1612_ = ((lean_object*)(l_Lean_IR_ToIR_lowerReturnValues___closed__4));
v___x_1613_ = lean_unsigned_to_nat(41u);
v___x_1614_ = lean_unsigned_to_nat(184u);
v___x_1615_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__0));
v___x_1616_ = ((lean_object*)(l_Lean_IR_ToIR_lowerReturnValues___closed__2));
v___x_1617_ = l_mkPanicMessageWithDecl(v___x_1616_, v___x_1615_, v___x_1614_, v___x_1613_, v___x_1612_);
return v___x_1617_;
}
}
static lean_object* _init_l_Lean_IR_ToIR_lowerCode___closed__15(void){
_start:
{
lean_object* v___x_1621_; lean_object* v___x_1622_; lean_object* v___x_1623_; lean_object* v___x_1624_; lean_object* v___x_1625_; lean_object* v___x_1626_; 
v___x_1621_ = ((lean_object*)(l_Lean_IR_ToIR_lowerReturnValues___closed__4));
v___x_1622_ = lean_unsigned_to_nat(58u);
v___x_1623_ = lean_unsigned_to_nat(131u);
v___x_1624_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__0));
v___x_1625_ = ((lean_object*)(l_Lean_IR_ToIR_lowerReturnValues___closed__2));
v___x_1626_ = l_mkPanicMessageWithDecl(v___x_1625_, v___x_1624_, v___x_1623_, v___x_1622_, v___x_1621_);
return v___x_1626_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_lowerCode(lean_object* v_c_1627_, lean_object* v_a_1628_, lean_object* v_a_1629_, lean_object* v_a_1630_){
_start:
{
switch(lean_ptr_tag(v_c_1627_))
{
case 0:
{
lean_object* v_k_1632_; 
v_k_1632_ = lean_ctor_get(v_c_1627_, 1);
lean_inc_ref(v_k_1632_);
if (lean_ptr_tag(v_k_1632_) == 15)
{
lean_object* v_decl_1633_; lean_object* v_value_1634_; 
v_decl_1633_ = lean_ctor_get(v_c_1627_, 0);
lean_inc_ref(v_decl_1633_);
lean_dec_ref_known(v_c_1627_, 2);
v_value_1634_ = lean_ctor_get(v_decl_1633_, 3);
lean_inc(v_value_1634_);
if (lean_obj_tag(v_value_1634_) == 0)
{
lean_object* v_value_1635_; lean_object* v___x_1637_; uint8_t v_isShared_1638_; uint8_t v_isSharedCheck_1666_; 
v_value_1635_ = lean_ctor_get(v_value_1634_, 0);
v_isSharedCheck_1666_ = !lean_is_exclusive(v_value_1634_);
if (v_isSharedCheck_1666_ == 0)
{
v___x_1637_ = v_value_1634_;
v_isShared_1638_ = v_isSharedCheck_1666_;
goto v_resetjp_1636_;
}
else
{
lean_inc(v_value_1635_);
lean_dec(v_value_1634_);
v___x_1637_ = lean_box(0);
v_isShared_1638_ = v_isSharedCheck_1666_;
goto v_resetjp_1636_;
}
v_resetjp_1636_:
{
if (lean_ptr_tag(v_value_1635_) == 2)
{
lean_object* v_args_1639_; lean_object* v_fvarId_1640_; uint8_t v_val_1641_; lean_object* v___x_1642_; lean_object* v___x_1643_; lean_object* v___x_1644_; lean_object* v___x_1645_; lean_object* v___x_1646_; lean_object* v___x_1648_; 
v_args_1639_ = lean_ctor_get(v_k_1632_, 0);
v_fvarId_1640_ = lean_ctor_get(v_decl_1633_, 0);
v_val_1641_ = lean_ctor_get_uint8(v_value_1635_, 0);
lean_dec_ref_known(v_value_1635_, 0);
v___x_1642_ = lean_box(0);
v___x_1643_ = lean_array_get_size(v_args_1639_);
v___x_1644_ = lean_unsigned_to_nat(1u);
v___x_1645_ = lean_nat_sub(v___x_1643_, v___x_1644_);
v___x_1646_ = lean_array_get_borrowed(v___x_1642_, v_args_1639_, v___x_1645_);
lean_dec(v___x_1645_);
lean_inc(v_fvarId_1640_);
if (v_isShared_1638_ == 0)
{
lean_ctor_set_tag(v___x_1637_, 1);
lean_ctor_set(v___x_1637_, 0, v_fvarId_1640_);
v___x_1648_ = v___x_1637_;
goto v_reusejp_1647_;
}
else
{
lean_object* v_reuseFailAlloc_1663_; 
v_reuseFailAlloc_1663_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1663_, 0, v_fvarId_1640_);
v___x_1648_ = v_reuseFailAlloc_1663_;
goto v_reusejp_1647_;
}
v_reusejp_1647_:
{
uint8_t v___x_1649_; 
v___x_1649_ = l_Lean_Compiler_LCNF_instBEqArg_beq___redArg(v___x_1646_, v___x_1648_);
lean_dec_ref(v___x_1648_);
if (v___x_1649_ == 0)
{
return l_Lean_IR_ToIR_lowerLet(v_decl_1633_, v_k_1632_, v_a_1628_, v_a_1629_, v_a_1630_);
}
else
{
lean_object* v___x_1653_; uint8_t v_isShared_1654_; uint8_t v_isSharedCheck_1661_; 
lean_inc_ref(v_args_1639_);
lean_dec_ref(v_decl_1633_);
v_isSharedCheck_1661_ = !lean_is_exclusive(v_k_1632_);
if (v_isSharedCheck_1661_ == 0)
{
lean_object* v_unused_1662_; 
v_unused_1662_ = lean_ctor_get(v_k_1632_, 0);
lean_dec(v_unused_1662_);
v___x_1653_ = v_k_1632_;
v_isShared_1654_ = v_isSharedCheck_1661_;
goto v_resetjp_1652_;
}
else
{
lean_dec(v_k_1632_);
v___x_1653_ = lean_box(0);
v_isShared_1654_ = v_isSharedCheck_1661_;
goto v_resetjp_1652_;
}
v_resetjp_1652_:
{
lean_object* v___x_1655_; lean_object* v___x_1657_; 
v___x_1655_ = lean_uint8_to_nat(v_val_1641_);
if (v_isShared_1654_ == 0)
{
lean_ctor_set_tag(v___x_1653_, 1);
lean_ctor_set(v___x_1653_, 0, v___x_1655_);
v___x_1657_ = v___x_1653_;
goto v_reusejp_1656_;
}
else
{
lean_object* v_reuseFailAlloc_1660_; 
v_reuseFailAlloc_1660_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1660_, 0, v___x_1655_);
v___x_1657_ = v_reuseFailAlloc_1660_;
goto v_reusejp_1656_;
}
v_reusejp_1656_:
{
return l_Lean_IR_ToIR_lowerReturnValues(v_args_1639_, v___x_1657_, v_a_1628_, v_a_1629_, v_a_1630_);
}
}
}
}
}
else
{
lean_del_object(v___x_1637_);
lean_dec_ref(v_value_1635_);
return l_Lean_IR_ToIR_lowerLet(v_decl_1633_, v_k_1632_, v_a_1628_, v_a_1629_, v_a_1630_);
}
}
}
else
{
lean_dec(v_value_1634_);
return l_Lean_IR_ToIR_lowerLet(v_decl_1633_, v_k_1632_, v_a_1628_, v_a_1629_, v_a_1630_);
}
}
else
{
lean_object* v_decl_1669_; 
v_decl_1669_ = lean_ctor_get(v_c_1627_, 0);
lean_inc_ref(v_decl_1669_);
lean_dec_ref_known(v_c_1627_, 2);
return l_Lean_IR_ToIR_lowerLet(v_decl_1669_, v_k_1632_, v_a_1628_, v_a_1629_, v_a_1630_);
}
}
case 1:
{
lean_object* v___x_1672_; 
lean_dec_ref_known(v_c_1627_, 2);
v___x_1672_ = lean_obj_once(&l_Lean_IR_ToIR_lowerCode___closed__2, &l_Lean_IR_ToIR_lowerCode___closed__2_once, _init_l_Lean_IR_ToIR_lowerCode___closed__2);
return l_panic___at___00Lean_IR_ToIR_lowerReturnValues_spec__2(v___x_1672_, v_a_1628_, v_a_1629_, v_a_1630_);
}
case 2:
{
lean_object* v_decl_1675_; lean_object* v_k_1676_; lean_object* v_fvarId_1677_; lean_object* v_params_1678_; lean_object* v_value_1679_; lean_object* v___y_1680_; uint8_t v___y_1681_; 
v_decl_1675_ = lean_ctor_get(v_c_1627_, 0);
lean_inc_ref(v_decl_1675_);
v_k_1676_ = lean_ctor_get(v_c_1627_, 1);
lean_inc_ref(v_k_1676_);
lean_dec_ref_known(v_c_1627_, 2);
v_fvarId_1677_ = lean_ctor_get(v_decl_1675_, 0);
lean_inc(v_fvarId_1677_);
v_params_1678_ = lean_ctor_get(v_decl_1675_, 2);
lean_inc_ref(v_params_1678_);
v_value_1679_ = lean_ctor_get(v_decl_1675_, 4);
lean_inc_ref(v_value_1679_);
lean_dec_ref(v_decl_1675_);
{
struct lean_results_1 _res = l_Lean_IR_ToIR_bindJoinPoint___redArg(v_fvarId_1677_, v_a_1628_);
v___y_1680_ = _res.v0;
v___y_1681_ = _res.v1;
}
if (v___y_1681_ == 0)
{
size_t v_sz_1682_; size_t v___x_1683_; lean_object* v___y_1684_; uint8_t v___y_1685_; 
v_sz_1682_ = lean_array_size(v_params_1678_);
v___x_1683_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__1___redArg(v_sz_1682_, v___x_1683_, v_params_1678_, v_a_1628_);
v___y_1684_ = _res.v0;
v___y_1685_ = _res.v1;
}
if (v___y_1685_ == 0)
{
lean_object* v___y_1686_; uint8_t v___y_1687_; 
{
struct lean_results_1 _res = l_Lean_IR_ToIR_lowerCode(v_value_1679_, v_a_1628_, v_a_1629_, v_a_1630_);
v___y_1686_ = _res.v0;
v___y_1687_ = _res.v1;
}
if (v___y_1687_ == 0)
{
lean_object* v___y_1688_; uint8_t v___y_1689_; 
{
struct lean_results_1 _res = l_Lean_IR_ToIR_lowerCode(v_k_1676_, v_a_1628_, v_a_1629_, v_a_1630_);
v___y_1688_ = _res.v0;
v___y_1689_ = _res.v1;
}
if (v___y_1689_ == 0)
{
lean_object* v___x_1690_; uint8_t v_tag_1691_; 
v___x_1690_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_1690_, 0, v___y_1680_);
lean_ctor_set(v___x_1690_, 1, v___y_1684_);
lean_ctor_set(v___x_1690_, 2, v___y_1686_);
lean_ctor_set(v___x_1690_, 3, v___y_1688_);
v_tag_1691_ = 0;
struct lean_results_1 _res = {v___x_1690_, v_tag_1691_};
return _res;
}
else
{
lean_dec(v___y_1686_);
lean_dec(v___y_1684_);
lean_dec(v___y_1680_);
struct lean_results_1 _res = {v___y_1688_, v___y_1689_};
return _res;
}
}
else
{
lean_dec(v___y_1684_);
lean_dec(v___y_1680_);
lean_dec_ref(v_k_1676_);
struct lean_results_1 _res = {v___y_1686_, v___y_1687_};
return _res;
}
}
else
{
uint8_t v_tag_1692_; 
lean_dec(v___y_1680_);
lean_dec_ref(v_value_1679_);
lean_dec_ref(v_k_1676_);
v_tag_1692_ = 1;
struct lean_results_1 _res = {v___y_1684_, v_tag_1692_};
return _res;
}
}
else
{
uint8_t v_tag_1693_; 
lean_dec_ref(v_value_1679_);
lean_dec_ref(v_params_1678_);
lean_dec_ref(v_k_1676_);
v_tag_1693_ = 1;
struct lean_results_1 _res = {v___y_1680_, v_tag_1693_};
return _res;
}
}
case 3:
{
lean_object* v_fvarId_1694_; lean_object* v_args_1695_; lean_object* v___x_1697_; uint8_t v_isShared_1698_; uint8_t v_isSharedCheck_1711_; 
v_fvarId_1694_ = lean_ctor_get(v_c_1627_, 0);
v_args_1695_ = lean_ctor_get(v_c_1627_, 1);
v_isSharedCheck_1711_ = !lean_is_exclusive(v_c_1627_);
if (v_isSharedCheck_1711_ == 0)
{
v___x_1697_ = v_c_1627_;
v_isShared_1698_ = v_isSharedCheck_1711_;
goto v_resetjp_1696_;
}
else
{
lean_inc(v_args_1695_);
lean_inc(v_fvarId_1694_);
lean_dec(v_c_1627_);
v___x_1697_ = lean_box(0);
v_isShared_1698_ = v_isSharedCheck_1711_;
goto v_resetjp_1696_;
}
v_resetjp_1696_:
{
lean_object* v___y_1699_; uint8_t v___y_1700_; 
{
struct lean_results_1 _res = l_Lean_IR_ToIR_getJoinPointValue___redArg(v_fvarId_1694_, v_a_1628_);
v___y_1699_ = _res.v0;
v___y_1700_ = _res.v1;
}
lean_dec(v_fvarId_1694_);
if (v___y_1700_ == 0)
{
size_t v_sz_1701_; size_t v___x_1702_; lean_object* v___y_1703_; uint8_t v___y_1704_; 
v_sz_1701_ = lean_array_size(v_args_1695_);
v___x_1702_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerReturnValues_spec__0___redArg(v_sz_1701_, v___x_1702_, v_args_1695_, v_a_1628_);
v___y_1703_ = _res.v0;
v___y_1704_ = _res.v1;
}
if (v___y_1704_ == 0)
{
lean_object* v___x_1706_; 
if (v_isShared_1698_ == 0)
{
lean_ctor_set_tag(v___x_1697_, 11);
lean_ctor_set(v___x_1697_, 1, v___y_1703_);
lean_ctor_set(v___x_1697_, 0, v___y_1699_);
v___x_1706_ = v___x_1697_;
goto v_reusejp_1705_;
}
else
{
lean_object* v_reuseFailAlloc_1708_; 
v_reuseFailAlloc_1708_ = lean_alloc_ctor(11, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1708_, 0, v___y_1699_);
lean_ctor_set(v_reuseFailAlloc_1708_, 1, v___y_1703_);
v___x_1706_ = v_reuseFailAlloc_1708_;
goto v_reusejp_1705_;
}
v_reusejp_1705_:
{
uint8_t v_tag_1707_; 
v_tag_1707_ = 0;
struct lean_results_1 _res = {v___x_1706_, v_tag_1707_};
return _res;
}
}
else
{
uint8_t v_tag_1709_; 
lean_dec(v___y_1699_);
lean_del_object(v___x_1697_);
v_tag_1709_ = 1;
struct lean_results_1 _res = {v___y_1703_, v_tag_1709_};
return _res;
}
}
else
{
uint8_t v_tag_1710_; 
lean_del_object(v___x_1697_);
lean_dec_ref(v_args_1695_);
v_tag_1710_ = 1;
struct lean_results_1 _res = {v___y_1699_, v_tag_1710_};
return _res;
}
}
}
case 4:
{
lean_object* v_cases_1712_; lean_object* v_typeName_1713_; lean_object* v_discr_1714_; lean_object* v_alts_1715_; lean_object* v___x_1717_; uint8_t v_isShared_1718_; uint8_t v_isSharedCheck_1736_; 
v_cases_1712_ = lean_ctor_get(v_c_1627_, 0);
lean_inc_ref(v_cases_1712_);
lean_dec_ref_known(v_c_1627_, 1);
v_typeName_1713_ = lean_ctor_get(v_cases_1712_, 0);
v_discr_1714_ = lean_ctor_get(v_cases_1712_, 2);
v_alts_1715_ = lean_ctor_get(v_cases_1712_, 3);
v_isSharedCheck_1736_ = !lean_is_exclusive(v_cases_1712_);
if (v_isSharedCheck_1736_ == 0)
{
lean_object* v_unused_1737_; 
v_unused_1737_ = lean_ctor_get(v_cases_1712_, 1);
lean_dec(v_unused_1737_);
v___x_1717_ = v_cases_1712_;
v_isShared_1718_ = v_isSharedCheck_1736_;
goto v_resetjp_1716_;
}
else
{
lean_inc(v_alts_1715_);
lean_inc(v_discr_1714_);
lean_inc(v_typeName_1713_);
lean_dec(v_cases_1712_);
v___x_1717_ = lean_box(0);
v_isShared_1718_ = v_isSharedCheck_1736_;
goto v_resetjp_1716_;
}
v_resetjp_1716_:
{
lean_object* v___y_1719_; uint8_t v___y_1720_; 
{
struct lean_results_1 _res = l_Lean_IR_ToIR_getFVarValue___redArg(v_discr_1714_, v_a_1628_);
v___y_1719_ = _res.v0;
v___y_1720_ = _res.v1;
}
lean_dec(v_discr_1714_);
if (v___y_1720_ == 0)
{
if (lean_obj_tag(v___y_1719_) == 0)
{
lean_object* v_id_1721_; size_t v_sz_1722_; size_t v___x_1723_; lean_object* v___y_1724_; uint8_t v___y_1725_; 
v_id_1721_ = lean_ctor_get(v___y_1719_, 0);
lean_inc(v_id_1721_);
lean_dec_ref_known(v___y_1719_, 1);
v_sz_1722_ = lean_array_size(v_alts_1715_);
v___x_1723_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__2(v_sz_1722_, v___x_1723_, v_alts_1715_, v_a_1628_, v_a_1629_, v_a_1630_);
v___y_1724_ = _res.v0;
v___y_1725_ = _res.v1;
}
if (v___y_1725_ == 0)
{
lean_object* v___x_1726_; lean_object* v___x_1728_; 
v___x_1726_ = l_Lean_IR_nameToIRType(v_typeName_1713_);
if (v_isShared_1718_ == 0)
{
lean_ctor_set_tag(v___x_1717_, 9);
lean_ctor_set(v___x_1717_, 3, v___y_1724_);
lean_ctor_set(v___x_1717_, 2, v___x_1726_);
lean_ctor_set(v___x_1717_, 1, v_id_1721_);
v___x_1728_ = v___x_1717_;
goto v_reusejp_1727_;
}
else
{
lean_object* v_reuseFailAlloc_1730_; 
v_reuseFailAlloc_1730_ = lean_alloc_ctor(9, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1730_, 0, v_typeName_1713_);
lean_ctor_set(v_reuseFailAlloc_1730_, 1, v_id_1721_);
lean_ctor_set(v_reuseFailAlloc_1730_, 2, v___x_1726_);
lean_ctor_set(v_reuseFailAlloc_1730_, 3, v___y_1724_);
v___x_1728_ = v_reuseFailAlloc_1730_;
goto v_reusejp_1727_;
}
v_reusejp_1727_:
{
uint8_t v_tag_1729_; 
v_tag_1729_ = 0;
struct lean_results_1 _res = {v___x_1728_, v_tag_1729_};
return _res;
}
}
else
{
uint8_t v_tag_1731_; 
lean_dec(v_id_1721_);
lean_del_object(v___x_1717_);
lean_dec(v_typeName_1713_);
v_tag_1731_ = 1;
struct lean_results_1 _res = {v___y_1724_, v_tag_1731_};
return _res;
}
}
else
{
lean_object* v___x_1732_; 
lean_dec(v___y_1719_);
lean_del_object(v___x_1717_);
lean_dec_ref(v_alts_1715_);
lean_dec(v_typeName_1713_);
v___x_1732_ = lean_obj_once(&l_Lean_IR_ToIR_lowerCode___closed__3, &l_Lean_IR_ToIR_lowerCode___closed__3_once, _init_l_Lean_IR_ToIR_lowerCode___closed__3);
return l_panic___at___00Lean_IR_ToIR_lowerReturnValues_spec__2(v___x_1732_, v_a_1628_, v_a_1629_, v_a_1630_);
}
}
else
{
uint8_t v_tag_1735_; 
lean_del_object(v___x_1717_);
lean_dec_ref(v_alts_1715_);
lean_dec(v_typeName_1713_);
v_tag_1735_ = 1;
struct lean_results_1 _res = {v___y_1719_, v_tag_1735_};
return _res;
}
}
}
case 5:
{
lean_object* v_fvarId_1738_; lean_object* v___x_1740_; uint8_t v_isShared_1741_; uint8_t v_isSharedCheck_1749_; 
v_fvarId_1738_ = lean_ctor_get(v_c_1627_, 0);
v_isSharedCheck_1749_ = !lean_is_exclusive(v_c_1627_);
if (v_isSharedCheck_1749_ == 0)
{
v___x_1740_ = v_c_1627_;
v_isShared_1741_ = v_isSharedCheck_1749_;
goto v_resetjp_1739_;
}
else
{
lean_inc(v_fvarId_1738_);
lean_dec(v_c_1627_);
v___x_1740_ = lean_box(0);
v_isShared_1741_ = v_isSharedCheck_1749_;
goto v_resetjp_1739_;
}
v_resetjp_1739_:
{
lean_object* v___y_1742_; uint8_t v___y_1743_; 
{
struct lean_results_1 _res = l_Lean_IR_ToIR_getFVarValue___redArg(v_fvarId_1738_, v_a_1628_);
v___y_1742_ = _res.v0;
v___y_1743_ = _res.v1;
}
lean_dec(v_fvarId_1738_);
if (v___y_1743_ == 0)
{
lean_object* v___x_1745_; 
if (v_isShared_1741_ == 0)
{
lean_ctor_set_tag(v___x_1740_, 10);
lean_ctor_set(v___x_1740_, 0, v___y_1742_);
v___x_1745_ = v___x_1740_;
goto v_reusejp_1744_;
}
else
{
lean_object* v_reuseFailAlloc_1747_; 
v_reuseFailAlloc_1747_ = lean_alloc_ctor(10, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1747_, 0, v___y_1742_);
v___x_1745_ = v_reuseFailAlloc_1747_;
goto v_reusejp_1744_;
}
v_reusejp_1744_:
{
uint8_t v_tag_1746_; 
v_tag_1746_ = 0;
struct lean_results_1 _res = {v___x_1745_, v_tag_1746_};
return _res;
}
}
else
{
uint8_t v_tag_1748_; 
lean_del_object(v___x_1740_);
v_tag_1748_ = 1;
struct lean_results_1 _res = {v___y_1742_, v_tag_1748_};
return _res;
}
}
}
case 6:
{
lean_object* v___x_1750_; uint8_t v_tag_1751_; 
lean_dec_ref_known(v_c_1627_, 1);
v___x_1750_ = lean_box(12);
v_tag_1751_ = 0;
struct lean_results_1 _res = {v___x_1750_, v_tag_1751_};
return _res;
}
case 7:
{
lean_object* v_fvarId_1752_; lean_object* v_i_1753_; lean_object* v_y_1754_; lean_object* v_k_1755_; lean_object* v___x_1757_; uint8_t v_isShared_1758_; uint8_t v_isSharedCheck_1775_; 
v_fvarId_1752_ = lean_ctor_get(v_c_1627_, 0);
v_i_1753_ = lean_ctor_get(v_c_1627_, 1);
v_y_1754_ = lean_ctor_get(v_c_1627_, 2);
v_k_1755_ = lean_ctor_get(v_c_1627_, 3);
v_isSharedCheck_1775_ = !lean_is_exclusive(v_c_1627_);
if (v_isSharedCheck_1775_ == 0)
{
v___x_1757_ = v_c_1627_;
v_isShared_1758_ = v_isSharedCheck_1775_;
goto v_resetjp_1756_;
}
else
{
lean_inc(v_k_1755_);
lean_inc(v_y_1754_);
lean_inc(v_i_1753_);
lean_inc(v_fvarId_1752_);
lean_dec(v_c_1627_);
v___x_1757_ = lean_box(0);
v_isShared_1758_ = v_isSharedCheck_1775_;
goto v_resetjp_1756_;
}
v_resetjp_1756_:
{
lean_object* v___y_1759_; uint8_t v___y_1760_; 
{
struct lean_results_1 _res = l_Lean_IR_ToIR_lowerArg___redArg(v_y_1754_, v_a_1628_);
v___y_1759_ = _res.v0;
v___y_1760_ = _res.v1;
}
lean_dec(v_y_1754_);
if (v___y_1760_ == 0)
{
lean_object* v___y_1761_; uint8_t v___y_1762_; 
{
struct lean_results_1 _res = l_Lean_IR_ToIR_getFVarValue___redArg(v_fvarId_1752_, v_a_1628_);
v___y_1761_ = _res.v0;
v___y_1762_ = _res.v1;
}
lean_dec(v_fvarId_1752_);
if (v___y_1762_ == 0)
{
if (lean_obj_tag(v___y_1761_) == 0)
{
lean_object* v_id_1763_; lean_object* v___y_1764_; uint8_t v___y_1765_; 
v_id_1763_ = lean_ctor_get(v___y_1761_, 0);
lean_inc(v_id_1763_);
lean_dec_ref_known(v___y_1761_, 1);
{
struct lean_results_1 _res = l_Lean_IR_ToIR_lowerCode(v_k_1755_, v_a_1628_, v_a_1629_, v_a_1630_);
v___y_1764_ = _res.v0;
v___y_1765_ = _res.v1;
}
if (v___y_1765_ == 0)
{
lean_object* v___x_1767_; 
if (v_isShared_1758_ == 0)
{
lean_ctor_set_tag(v___x_1757_, 2);
lean_ctor_set(v___x_1757_, 3, v___y_1764_);
lean_ctor_set(v___x_1757_, 2, v___y_1759_);
lean_ctor_set(v___x_1757_, 0, v_id_1763_);
v___x_1767_ = v___x_1757_;
goto v_reusejp_1766_;
}
else
{
lean_object* v_reuseFailAlloc_1769_; 
v_reuseFailAlloc_1769_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1769_, 0, v_id_1763_);
lean_ctor_set(v_reuseFailAlloc_1769_, 1, v_i_1753_);
lean_ctor_set(v_reuseFailAlloc_1769_, 2, v___y_1759_);
lean_ctor_set(v_reuseFailAlloc_1769_, 3, v___y_1764_);
v___x_1767_ = v_reuseFailAlloc_1769_;
goto v_reusejp_1766_;
}
v_reusejp_1766_:
{
uint8_t v_tag_1768_; 
v_tag_1768_ = 0;
struct lean_results_1 _res = {v___x_1767_, v_tag_1768_};
return _res;
}
}
else
{
lean_dec(v_id_1763_);
lean_dec(v___y_1759_);
lean_del_object(v___x_1757_);
lean_dec(v_i_1753_);
struct lean_results_1 _res = {v___y_1764_, v___y_1765_};
return _res;
}
}
else
{
lean_object* v___x_1770_; 
lean_dec(v___y_1761_);
lean_dec(v___y_1759_);
lean_del_object(v___x_1757_);
lean_dec_ref(v_k_1755_);
lean_dec(v_i_1753_);
v___x_1770_ = lean_obj_once(&l_Lean_IR_ToIR_lowerCode___closed__4, &l_Lean_IR_ToIR_lowerCode___closed__4_once, _init_l_Lean_IR_ToIR_lowerCode___closed__4);
return l_panic___at___00Lean_IR_ToIR_lowerReturnValues_spec__2(v___x_1770_, v_a_1628_, v_a_1629_, v_a_1630_);
}
}
else
{
uint8_t v_tag_1773_; 
lean_dec(v___y_1759_);
lean_del_object(v___x_1757_);
lean_dec_ref(v_k_1755_);
lean_dec(v_i_1753_);
v_tag_1773_ = 1;
struct lean_results_1 _res = {v___y_1761_, v_tag_1773_};
return _res;
}
}
else
{
uint8_t v_tag_1774_; 
lean_del_object(v___x_1757_);
lean_dec_ref(v_k_1755_);
lean_dec(v_i_1753_);
lean_dec(v_fvarId_1752_);
v_tag_1774_ = 1;
struct lean_results_1 _res = {v___y_1759_, v_tag_1774_};
return _res;
}
}
}
case 8:
{
lean_object* v_fvarId_1776_; lean_object* v_i_1777_; lean_object* v_y_1778_; lean_object* v_k_1779_; lean_object* v___x_1781_; uint8_t v_isShared_1782_; uint8_t v_isSharedCheck_1803_; 
v_fvarId_1776_ = lean_ctor_get(v_c_1627_, 0);
v_i_1777_ = lean_ctor_get(v_c_1627_, 1);
v_y_1778_ = lean_ctor_get(v_c_1627_, 2);
v_k_1779_ = lean_ctor_get(v_c_1627_, 3);
v_isSharedCheck_1803_ = !lean_is_exclusive(v_c_1627_);
if (v_isSharedCheck_1803_ == 0)
{
v___x_1781_ = v_c_1627_;
v_isShared_1782_ = v_isSharedCheck_1803_;
goto v_resetjp_1780_;
}
else
{
lean_inc(v_k_1779_);
lean_inc(v_y_1778_);
lean_inc(v_i_1777_);
lean_inc(v_fvarId_1776_);
lean_dec(v_c_1627_);
v___x_1781_ = lean_box(0);
v_isShared_1782_ = v_isSharedCheck_1803_;
goto v_resetjp_1780_;
}
v_resetjp_1780_:
{
lean_object* v___y_1783_; uint8_t v___y_1784_; 
{
struct lean_results_1 _res = l_Lean_IR_ToIR_getFVarValue___redArg(v_y_1778_, v_a_1628_);
v___y_1783_ = _res.v0;
v___y_1784_ = _res.v1;
}
lean_dec(v_y_1778_);
if (v___y_1784_ == 0)
{
if (lean_obj_tag(v___y_1783_) == 0)
{
lean_object* v_id_1785_; lean_object* v___y_1786_; uint8_t v___y_1787_; 
v_id_1785_ = lean_ctor_get(v___y_1783_, 0);
lean_inc(v_id_1785_);
lean_dec_ref_known(v___y_1783_, 1);
{
struct lean_results_1 _res = l_Lean_IR_ToIR_getFVarValue___redArg(v_fvarId_1776_, v_a_1628_);
v___y_1786_ = _res.v0;
v___y_1787_ = _res.v1;
}
lean_dec(v_fvarId_1776_);
if (v___y_1787_ == 0)
{
if (lean_obj_tag(v___y_1786_) == 0)
{
lean_object* v_id_1788_; lean_object* v___y_1789_; uint8_t v___y_1790_; 
v_id_1788_ = lean_ctor_get(v___y_1786_, 0);
lean_inc(v_id_1788_);
lean_dec_ref_known(v___y_1786_, 1);
{
struct lean_results_1 _res = l_Lean_IR_ToIR_lowerCode(v_k_1779_, v_a_1628_, v_a_1629_, v_a_1630_);
v___y_1789_ = _res.v0;
v___y_1790_ = _res.v1;
}
if (v___y_1790_ == 0)
{
lean_object* v___x_1792_; 
if (v_isShared_1782_ == 0)
{
lean_ctor_set_tag(v___x_1781_, 4);
lean_ctor_set(v___x_1781_, 3, v___y_1789_);
lean_ctor_set(v___x_1781_, 2, v_id_1785_);
lean_ctor_set(v___x_1781_, 0, v_id_1788_);
v___x_1792_ = v___x_1781_;
goto v_reusejp_1791_;
}
else
{
lean_object* v_reuseFailAlloc_1794_; 
v_reuseFailAlloc_1794_ = lean_alloc_ctor(4, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1794_, 0, v_id_1788_);
lean_ctor_set(v_reuseFailAlloc_1794_, 1, v_i_1777_);
lean_ctor_set(v_reuseFailAlloc_1794_, 2, v_id_1785_);
lean_ctor_set(v_reuseFailAlloc_1794_, 3, v___y_1789_);
v___x_1792_ = v_reuseFailAlloc_1794_;
goto v_reusejp_1791_;
}
v_reusejp_1791_:
{
uint8_t v_tag_1793_; 
v_tag_1793_ = 0;
struct lean_results_1 _res = {v___x_1792_, v_tag_1793_};
return _res;
}
}
else
{
lean_dec(v_id_1788_);
lean_dec(v_id_1785_);
lean_del_object(v___x_1781_);
lean_dec(v_i_1777_);
struct lean_results_1 _res = {v___y_1789_, v___y_1790_};
return _res;
}
}
else
{
lean_object* v___x_1795_; 
lean_dec(v___y_1786_);
lean_dec(v_id_1785_);
lean_del_object(v___x_1781_);
lean_dec_ref(v_k_1779_);
lean_dec(v_i_1777_);
v___x_1795_ = lean_obj_once(&l_Lean_IR_ToIR_lowerCode___closed__5, &l_Lean_IR_ToIR_lowerCode___closed__5_once, _init_l_Lean_IR_ToIR_lowerCode___closed__5);
return l_panic___at___00Lean_IR_ToIR_lowerReturnValues_spec__2(v___x_1795_, v_a_1628_, v_a_1629_, v_a_1630_);
}
}
else
{
uint8_t v_tag_1798_; 
lean_dec(v_id_1785_);
lean_del_object(v___x_1781_);
lean_dec_ref(v_k_1779_);
lean_dec(v_i_1777_);
v_tag_1798_ = 1;
struct lean_results_1 _res = {v___y_1786_, v_tag_1798_};
return _res;
}
}
else
{
lean_object* v___x_1799_; 
lean_dec(v___y_1783_);
lean_del_object(v___x_1781_);
lean_dec_ref(v_k_1779_);
lean_dec(v_i_1777_);
lean_dec(v_fvarId_1776_);
v___x_1799_ = lean_obj_once(&l_Lean_IR_ToIR_lowerCode___closed__6, &l_Lean_IR_ToIR_lowerCode___closed__6_once, _init_l_Lean_IR_ToIR_lowerCode___closed__6);
return l_panic___at___00Lean_IR_ToIR_lowerReturnValues_spec__2(v___x_1799_, v_a_1628_, v_a_1629_, v_a_1630_);
}
}
else
{
uint8_t v_tag_1802_; 
lean_del_object(v___x_1781_);
lean_dec_ref(v_k_1779_);
lean_dec(v_i_1777_);
lean_dec(v_fvarId_1776_);
v_tag_1802_ = 1;
struct lean_results_1 _res = {v___y_1783_, v_tag_1802_};
return _res;
}
}
}
case 9:
{
lean_object* v_fvarId_1804_; lean_object* v_i_1805_; lean_object* v_offset_1806_; lean_object* v_y_1807_; lean_object* v_ty_1808_; lean_object* v_k_1809_; lean_object* v___x_1811_; uint8_t v_isShared_1812_; uint8_t v_isSharedCheck_1834_; 
v_fvarId_1804_ = lean_ctor_get(v_c_1627_, 0);
v_i_1805_ = lean_ctor_get(v_c_1627_, 1);
v_offset_1806_ = lean_ctor_get(v_c_1627_, 2);
v_y_1807_ = lean_ctor_get(v_c_1627_, 3);
v_ty_1808_ = lean_ctor_get(v_c_1627_, 4);
v_k_1809_ = lean_ctor_get(v_c_1627_, 5);
v_isSharedCheck_1834_ = !lean_is_exclusive(v_c_1627_);
if (v_isSharedCheck_1834_ == 0)
{
v___x_1811_ = v_c_1627_;
v_isShared_1812_ = v_isSharedCheck_1834_;
goto v_resetjp_1810_;
}
else
{
lean_inc(v_k_1809_);
lean_inc(v_ty_1808_);
lean_inc(v_y_1807_);
lean_inc(v_offset_1806_);
lean_inc(v_i_1805_);
lean_inc(v_fvarId_1804_);
lean_dec(v_c_1627_);
v___x_1811_ = lean_box(0);
v_isShared_1812_ = v_isSharedCheck_1834_;
goto v_resetjp_1810_;
}
v_resetjp_1810_:
{
lean_object* v___y_1813_; uint8_t v___y_1814_; 
{
struct lean_results_1 _res = l_Lean_IR_ToIR_getFVarValue___redArg(v_y_1807_, v_a_1628_);
v___y_1813_ = _res.v0;
v___y_1814_ = _res.v1;
}
lean_dec(v_y_1807_);
if (v___y_1814_ == 0)
{
if (lean_obj_tag(v___y_1813_) == 0)
{
lean_object* v_id_1815_; lean_object* v___y_1816_; uint8_t v___y_1817_; 
v_id_1815_ = lean_ctor_get(v___y_1813_, 0);
lean_inc(v_id_1815_);
lean_dec_ref_known(v___y_1813_, 1);
{
struct lean_results_1 _res = l_Lean_IR_ToIR_getFVarValue___redArg(v_fvarId_1804_, v_a_1628_);
v___y_1816_ = _res.v0;
v___y_1817_ = _res.v1;
}
lean_dec(v_fvarId_1804_);
if (v___y_1817_ == 0)
{
if (lean_obj_tag(v___y_1816_) == 0)
{
lean_object* v_id_1818_; lean_object* v___y_1819_; uint8_t v___y_1820_; 
v_id_1818_ = lean_ctor_get(v___y_1816_, 0);
lean_inc(v_id_1818_);
lean_dec_ref_known(v___y_1816_, 1);
{
struct lean_results_1 _res = l_Lean_IR_ToIR_lowerCode(v_k_1809_, v_a_1628_, v_a_1629_, v_a_1630_);
v___y_1819_ = _res.v0;
v___y_1820_ = _res.v1;
}
if (v___y_1820_ == 0)
{
lean_object* v___x_1821_; lean_object* v___x_1823_; 
v___x_1821_ = l_Lean_IR_toIRType(v_ty_1808_);
lean_dec_ref(v_ty_1808_);
if (v_isShared_1812_ == 0)
{
lean_ctor_set_tag(v___x_1811_, 5);
lean_ctor_set(v___x_1811_, 5, v___y_1819_);
lean_ctor_set(v___x_1811_, 4, v___x_1821_);
lean_ctor_set(v___x_1811_, 3, v_id_1815_);
lean_ctor_set(v___x_1811_, 0, v_id_1818_);
v___x_1823_ = v___x_1811_;
goto v_reusejp_1822_;
}
else
{
lean_object* v_reuseFailAlloc_1825_; 
v_reuseFailAlloc_1825_ = lean_alloc_ctor(5, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1825_, 0, v_id_1818_);
lean_ctor_set(v_reuseFailAlloc_1825_, 1, v_i_1805_);
lean_ctor_set(v_reuseFailAlloc_1825_, 2, v_offset_1806_);
lean_ctor_set(v_reuseFailAlloc_1825_, 3, v_id_1815_);
lean_ctor_set(v_reuseFailAlloc_1825_, 4, v___x_1821_);
lean_ctor_set(v_reuseFailAlloc_1825_, 5, v___y_1819_);
v___x_1823_ = v_reuseFailAlloc_1825_;
goto v_reusejp_1822_;
}
v_reusejp_1822_:
{
uint8_t v_tag_1824_; 
v_tag_1824_ = 0;
struct lean_results_1 _res = {v___x_1823_, v_tag_1824_};
return _res;
}
}
else
{
lean_dec(v_id_1818_);
lean_dec(v_id_1815_);
lean_del_object(v___x_1811_);
lean_dec_ref(v_ty_1808_);
lean_dec(v_offset_1806_);
lean_dec(v_i_1805_);
struct lean_results_1 _res = {v___y_1819_, v___y_1820_};
return _res;
}
}
else
{
lean_object* v___x_1826_; 
lean_dec(v___y_1816_);
lean_dec(v_id_1815_);
lean_del_object(v___x_1811_);
lean_dec_ref(v_k_1809_);
lean_dec_ref(v_ty_1808_);
lean_dec(v_offset_1806_);
lean_dec(v_i_1805_);
v___x_1826_ = lean_obj_once(&l_Lean_IR_ToIR_lowerCode___closed__7, &l_Lean_IR_ToIR_lowerCode___closed__7_once, _init_l_Lean_IR_ToIR_lowerCode___closed__7);
return l_panic___at___00Lean_IR_ToIR_lowerReturnValues_spec__2(v___x_1826_, v_a_1628_, v_a_1629_, v_a_1630_);
}
}
else
{
uint8_t v_tag_1829_; 
lean_dec(v_id_1815_);
lean_del_object(v___x_1811_);
lean_dec_ref(v_k_1809_);
lean_dec_ref(v_ty_1808_);
lean_dec(v_offset_1806_);
lean_dec(v_i_1805_);
v_tag_1829_ = 1;
struct lean_results_1 _res = {v___y_1816_, v_tag_1829_};
return _res;
}
}
else
{
lean_object* v___x_1830_; 
lean_dec(v___y_1813_);
lean_del_object(v___x_1811_);
lean_dec_ref(v_k_1809_);
lean_dec_ref(v_ty_1808_);
lean_dec(v_offset_1806_);
lean_dec(v_i_1805_);
lean_dec(v_fvarId_1804_);
v___x_1830_ = lean_obj_once(&l_Lean_IR_ToIR_lowerCode___closed__8, &l_Lean_IR_ToIR_lowerCode___closed__8_once, _init_l_Lean_IR_ToIR_lowerCode___closed__8);
return l_panic___at___00Lean_IR_ToIR_lowerReturnValues_spec__2(v___x_1830_, v_a_1628_, v_a_1629_, v_a_1630_);
}
}
else
{
uint8_t v_tag_1833_; 
lean_del_object(v___x_1811_);
lean_dec_ref(v_k_1809_);
lean_dec_ref(v_ty_1808_);
lean_dec(v_offset_1806_);
lean_dec(v_i_1805_);
lean_dec(v_fvarId_1804_);
v_tag_1833_ = 1;
struct lean_results_1 _res = {v___y_1813_, v_tag_1833_};
return _res;
}
}
}
case 10:
{
lean_object* v_fvarId_1835_; lean_object* v_cidx_1836_; lean_object* v_k_1837_; lean_object* v___x_1839_; uint8_t v_isShared_1840_; uint8_t v_isSharedCheck_1854_; 
v_fvarId_1835_ = lean_ctor_get(v_c_1627_, 0);
v_cidx_1836_ = lean_ctor_get(v_c_1627_, 1);
v_k_1837_ = lean_ctor_get(v_c_1627_, 2);
v_isSharedCheck_1854_ = !lean_is_exclusive(v_c_1627_);
if (v_isSharedCheck_1854_ == 0)
{
v___x_1839_ = v_c_1627_;
v_isShared_1840_ = v_isSharedCheck_1854_;
goto v_resetjp_1838_;
}
else
{
lean_inc(v_k_1837_);
lean_inc(v_cidx_1836_);
lean_inc(v_fvarId_1835_);
lean_dec(v_c_1627_);
v___x_1839_ = lean_box(0);
v_isShared_1840_ = v_isSharedCheck_1854_;
goto v_resetjp_1838_;
}
v_resetjp_1838_:
{
lean_object* v___y_1841_; uint8_t v___y_1842_; 
{
struct lean_results_1 _res = l_Lean_IR_ToIR_getFVarValue___redArg(v_fvarId_1835_, v_a_1628_);
v___y_1841_ = _res.v0;
v___y_1842_ = _res.v1;
}
lean_dec(v_fvarId_1835_);
if (v___y_1842_ == 0)
{
if (lean_obj_tag(v___y_1841_) == 0)
{
lean_object* v_id_1843_; lean_object* v___y_1844_; uint8_t v___y_1845_; 
v_id_1843_ = lean_ctor_get(v___y_1841_, 0);
lean_inc(v_id_1843_);
lean_dec_ref_known(v___y_1841_, 1);
{
struct lean_results_1 _res = l_Lean_IR_ToIR_lowerCode(v_k_1837_, v_a_1628_, v_a_1629_, v_a_1630_);
v___y_1844_ = _res.v0;
v___y_1845_ = _res.v1;
}
if (v___y_1845_ == 0)
{
lean_object* v___x_1847_; 
if (v_isShared_1840_ == 0)
{
lean_ctor_set_tag(v___x_1839_, 3);
lean_ctor_set(v___x_1839_, 2, v___y_1844_);
lean_ctor_set(v___x_1839_, 0, v_id_1843_);
v___x_1847_ = v___x_1839_;
goto v_reusejp_1846_;
}
else
{
lean_object* v_reuseFailAlloc_1849_; 
v_reuseFailAlloc_1849_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1849_, 0, v_id_1843_);
lean_ctor_set(v_reuseFailAlloc_1849_, 1, v_cidx_1836_);
lean_ctor_set(v_reuseFailAlloc_1849_, 2, v___y_1844_);
v___x_1847_ = v_reuseFailAlloc_1849_;
goto v_reusejp_1846_;
}
v_reusejp_1846_:
{
uint8_t v_tag_1848_; 
v_tag_1848_ = 0;
struct lean_results_1 _res = {v___x_1847_, v_tag_1848_};
return _res;
}
}
else
{
lean_dec(v_id_1843_);
lean_del_object(v___x_1839_);
lean_dec(v_cidx_1836_);
struct lean_results_1 _res = {v___y_1844_, v___y_1845_};
return _res;
}
}
else
{
lean_object* v___x_1850_; 
lean_dec(v___y_1841_);
lean_del_object(v___x_1839_);
lean_dec_ref(v_k_1837_);
lean_dec(v_cidx_1836_);
v___x_1850_ = lean_obj_once(&l_Lean_IR_ToIR_lowerCode___closed__9, &l_Lean_IR_ToIR_lowerCode___closed__9_once, _init_l_Lean_IR_ToIR_lowerCode___closed__9);
return l_panic___at___00Lean_IR_ToIR_lowerReturnValues_spec__2(v___x_1850_, v_a_1628_, v_a_1629_, v_a_1630_);
}
}
else
{
uint8_t v_tag_1853_; 
lean_del_object(v___x_1839_);
lean_dec_ref(v_k_1837_);
lean_dec(v_cidx_1836_);
v_tag_1853_ = 1;
struct lean_results_1 _res = {v___y_1841_, v_tag_1853_};
return _res;
}
}
}
case 11:
{
lean_object* v_fvarId_1855_; lean_object* v_n_1856_; uint8_t v_check_1857_; uint8_t v_persistent_1858_; lean_object* v_k_1859_; lean_object* v___x_1861_; uint8_t v_isShared_1862_; uint8_t v_isSharedCheck_1876_; 
v_fvarId_1855_ = lean_ctor_get(v_c_1627_, 0);
v_n_1856_ = lean_ctor_get(v_c_1627_, 1);
v_check_1857_ = lean_ctor_get_uint8(v_c_1627_, sizeof(void*)*3);
v_persistent_1858_ = lean_ctor_get_uint8(v_c_1627_, sizeof(void*)*3 + 1);
v_k_1859_ = lean_ctor_get(v_c_1627_, 2);
v_isSharedCheck_1876_ = !lean_is_exclusive(v_c_1627_);
if (v_isSharedCheck_1876_ == 0)
{
v___x_1861_ = v_c_1627_;
v_isShared_1862_ = v_isSharedCheck_1876_;
goto v_resetjp_1860_;
}
else
{
lean_inc(v_k_1859_);
lean_inc(v_n_1856_);
lean_inc(v_fvarId_1855_);
lean_dec(v_c_1627_);
v___x_1861_ = lean_box(0);
v_isShared_1862_ = v_isSharedCheck_1876_;
goto v_resetjp_1860_;
}
v_resetjp_1860_:
{
lean_object* v___y_1863_; uint8_t v___y_1864_; 
{
struct lean_results_1 _res = l_Lean_IR_ToIR_getFVarValue___redArg(v_fvarId_1855_, v_a_1628_);
v___y_1863_ = _res.v0;
v___y_1864_ = _res.v1;
}
lean_dec(v_fvarId_1855_);
if (v___y_1864_ == 0)
{
if (lean_obj_tag(v___y_1863_) == 0)
{
lean_object* v_id_1865_; lean_object* v___y_1866_; uint8_t v___y_1867_; 
v_id_1865_ = lean_ctor_get(v___y_1863_, 0);
lean_inc(v_id_1865_);
lean_dec_ref_known(v___y_1863_, 1);
{
struct lean_results_1 _res = l_Lean_IR_ToIR_lowerCode(v_k_1859_, v_a_1628_, v_a_1629_, v_a_1630_);
v___y_1866_ = _res.v0;
v___y_1867_ = _res.v1;
}
if (v___y_1867_ == 0)
{
lean_object* v___x_1869_; 
if (v_isShared_1862_ == 0)
{
lean_ctor_set_tag(v___x_1861_, 6);
lean_ctor_set(v___x_1861_, 2, v___y_1866_);
lean_ctor_set(v___x_1861_, 0, v_id_1865_);
v___x_1869_ = v___x_1861_;
goto v_reusejp_1868_;
}
else
{
lean_object* v_reuseFailAlloc_1871_; 
v_reuseFailAlloc_1871_ = lean_alloc_ctor(6, 3, 2);
lean_ctor_set(v_reuseFailAlloc_1871_, 0, v_id_1865_);
lean_ctor_set(v_reuseFailAlloc_1871_, 1, v_n_1856_);
lean_ctor_set(v_reuseFailAlloc_1871_, 2, v___y_1866_);
lean_ctor_set_uint8(v_reuseFailAlloc_1871_, sizeof(void*)*3, v_check_1857_);
lean_ctor_set_uint8(v_reuseFailAlloc_1871_, sizeof(void*)*3 + 1, v_persistent_1858_);
v___x_1869_ = v_reuseFailAlloc_1871_;
goto v_reusejp_1868_;
}
v_reusejp_1868_:
{
uint8_t v_tag_1870_; 
v_tag_1870_ = 0;
struct lean_results_1 _res = {v___x_1869_, v_tag_1870_};
return _res;
}
}
else
{
lean_dec(v_id_1865_);
lean_del_object(v___x_1861_);
lean_dec(v_n_1856_);
struct lean_results_1 _res = {v___y_1866_, v___y_1867_};
return _res;
}
}
else
{
lean_object* v___x_1872_; 
lean_dec(v___y_1863_);
lean_del_object(v___x_1861_);
lean_dec_ref(v_k_1859_);
lean_dec(v_n_1856_);
v___x_1872_ = lean_obj_once(&l_Lean_IR_ToIR_lowerCode___closed__10, &l_Lean_IR_ToIR_lowerCode___closed__10_once, _init_l_Lean_IR_ToIR_lowerCode___closed__10);
return l_panic___at___00Lean_IR_ToIR_lowerReturnValues_spec__2(v___x_1872_, v_a_1628_, v_a_1629_, v_a_1630_);
}
}
else
{
uint8_t v_tag_1875_; 
lean_del_object(v___x_1861_);
lean_dec_ref(v_k_1859_);
lean_dec(v_n_1856_);
v_tag_1875_ = 1;
struct lean_results_1 _res = {v___y_1863_, v_tag_1875_};
return _res;
}
}
}
case 12:
{
lean_object* v_fvarId_1877_; lean_object* v_n_1878_; uint8_t v_check_1879_; uint8_t v_persistent_1880_; lean_object* v_k_1881_; lean_object* v___y_1882_; uint8_t v___y_1883_; 
v_fvarId_1877_ = lean_ctor_get(v_c_1627_, 0);
lean_inc(v_fvarId_1877_);
v_n_1878_ = lean_ctor_get(v_c_1627_, 1);
lean_inc(v_n_1878_);
v_check_1879_ = lean_ctor_get_uint8(v_c_1627_, sizeof(void*)*4);
v_persistent_1880_ = lean_ctor_get_uint8(v_c_1627_, sizeof(void*)*4 + 1);
v_k_1881_ = lean_ctor_get(v_c_1627_, 3);
lean_inc_ref(v_k_1881_);
lean_dec_ref_known(v_c_1627_, 4);
{
struct lean_results_1 _res = l_Lean_IR_ToIR_getFVarValue___redArg(v_fvarId_1877_, v_a_1628_);
v___y_1882_ = _res.v0;
v___y_1883_ = _res.v1;
}
lean_dec(v_fvarId_1877_);
if (v___y_1883_ == 0)
{
if (lean_obj_tag(v___y_1882_) == 0)
{
lean_object* v_id_1884_; lean_object* v___y_1885_; uint8_t v___y_1886_; 
v_id_1884_ = lean_ctor_get(v___y_1882_, 0);
lean_inc(v_id_1884_);
lean_dec_ref_known(v___y_1882_, 1);
{
struct lean_results_1 _res = l_Lean_IR_ToIR_lowerCode(v_k_1881_, v_a_1628_, v_a_1629_, v_a_1630_);
v___y_1885_ = _res.v0;
v___y_1886_ = _res.v1;
}
if (v___y_1886_ == 0)
{
lean_object* v___x_1887_; uint8_t v_tag_1888_; 
v___x_1887_ = lean_alloc_ctor(7, 3, 2);
lean_ctor_set(v___x_1887_, 0, v_id_1884_);
lean_ctor_set(v___x_1887_, 1, v_n_1878_);
lean_ctor_set(v___x_1887_, 2, v___y_1885_);
lean_ctor_set_uint8(v___x_1887_, sizeof(void*)*3, v_check_1879_);
lean_ctor_set_uint8(v___x_1887_, sizeof(void*)*3 + 1, v_persistent_1880_);
v_tag_1888_ = 0;
struct lean_results_1 _res = {v___x_1887_, v_tag_1888_};
return _res;
}
else
{
lean_dec(v_id_1884_);
lean_dec(v_n_1878_);
struct lean_results_1 _res = {v___y_1885_, v___y_1886_};
return _res;
}
}
else
{
lean_object* v___x_1889_; 
lean_dec(v___y_1882_);
lean_dec_ref(v_k_1881_);
lean_dec(v_n_1878_);
v___x_1889_ = lean_obj_once(&l_Lean_IR_ToIR_lowerCode___closed__11, &l_Lean_IR_ToIR_lowerCode___closed__11_once, _init_l_Lean_IR_ToIR_lowerCode___closed__11);
return l_panic___at___00Lean_IR_ToIR_lowerReturnValues_spec__2(v___x_1889_, v_a_1628_, v_a_1629_, v_a_1630_);
}
}
else
{
uint8_t v_tag_1892_; 
lean_dec_ref(v_k_1881_);
lean_dec(v_n_1878_);
v_tag_1892_ = 1;
struct lean_results_1 _res = {v___y_1882_, v_tag_1892_};
return _res;
}
}
case 13:
{
lean_object* v_fvarId_1893_; lean_object* v_k_1894_; lean_object* v___x_1896_; uint8_t v_isShared_1897_; uint8_t v_isSharedCheck_1911_; 
v_fvarId_1893_ = lean_ctor_get(v_c_1627_, 0);
v_k_1894_ = lean_ctor_get(v_c_1627_, 1);
v_isSharedCheck_1911_ = !lean_is_exclusive(v_c_1627_);
if (v_isSharedCheck_1911_ == 0)
{
v___x_1896_ = v_c_1627_;
v_isShared_1897_ = v_isSharedCheck_1911_;
goto v_resetjp_1895_;
}
else
{
lean_inc(v_k_1894_);
lean_inc(v_fvarId_1893_);
lean_dec(v_c_1627_);
v___x_1896_ = lean_box(0);
v_isShared_1897_ = v_isSharedCheck_1911_;
goto v_resetjp_1895_;
}
v_resetjp_1895_:
{
lean_object* v___y_1898_; uint8_t v___y_1899_; 
{
struct lean_results_1 _res = l_Lean_IR_ToIR_getFVarValue___redArg(v_fvarId_1893_, v_a_1628_);
v___y_1898_ = _res.v0;
v___y_1899_ = _res.v1;
}
lean_dec(v_fvarId_1893_);
if (v___y_1899_ == 0)
{
if (lean_obj_tag(v___y_1898_) == 0)
{
lean_object* v_id_1900_; lean_object* v___y_1901_; uint8_t v___y_1902_; 
v_id_1900_ = lean_ctor_get(v___y_1898_, 0);
lean_inc(v_id_1900_);
lean_dec_ref_known(v___y_1898_, 1);
{
struct lean_results_1 _res = l_Lean_IR_ToIR_lowerCode(v_k_1894_, v_a_1628_, v_a_1629_, v_a_1630_);
v___y_1901_ = _res.v0;
v___y_1902_ = _res.v1;
}
if (v___y_1902_ == 0)
{
lean_object* v___x_1904_; 
if (v_isShared_1897_ == 0)
{
lean_ctor_set_tag(v___x_1896_, 8);
lean_ctor_set(v___x_1896_, 1, v___y_1901_);
lean_ctor_set(v___x_1896_, 0, v_id_1900_);
v___x_1904_ = v___x_1896_;
goto v_reusejp_1903_;
}
else
{
lean_object* v_reuseFailAlloc_1906_; 
v_reuseFailAlloc_1906_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1906_, 0, v_id_1900_);
lean_ctor_set(v_reuseFailAlloc_1906_, 1, v___y_1901_);
v___x_1904_ = v_reuseFailAlloc_1906_;
goto v_reusejp_1903_;
}
v_reusejp_1903_:
{
uint8_t v_tag_1905_; 
v_tag_1905_ = 0;
struct lean_results_1 _res = {v___x_1904_, v_tag_1905_};
return _res;
}
}
else
{
lean_dec(v_id_1900_);
lean_del_object(v___x_1896_);
struct lean_results_1 _res = {v___y_1901_, v___y_1902_};
return _res;
}
}
else
{
lean_object* v___x_1907_; 
lean_dec(v___y_1898_);
lean_del_object(v___x_1896_);
lean_dec_ref(v_k_1894_);
v___x_1907_ = lean_obj_once(&l_Lean_IR_ToIR_lowerCode___closed__12, &l_Lean_IR_ToIR_lowerCode___closed__12_once, _init_l_Lean_IR_ToIR_lowerCode___closed__12);
return l_panic___at___00Lean_IR_ToIR_lowerReturnValues_spec__2(v___x_1907_, v_a_1628_, v_a_1629_, v_a_1630_);
}
}
else
{
uint8_t v_tag_1910_; 
lean_del_object(v___x_1896_);
lean_dec_ref(v_k_1894_);
v_tag_1910_ = 1;
struct lean_results_1 _res = {v___y_1898_, v_tag_1910_};
return _res;
}
}
}
case 14:
{
lean_object* v_results_1912_; lean_object* v_fn_1913_; lean_object* v_args_1914_; lean_object* v_k_1915_; lean_object* v___x_1917_; uint8_t v_isShared_1918_; uint8_t v_isSharedCheck_1981_; 
v_results_1912_ = lean_ctor_get(v_c_1627_, 0);
v_fn_1913_ = lean_ctor_get(v_c_1627_, 1);
v_args_1914_ = lean_ctor_get(v_c_1627_, 2);
v_k_1915_ = lean_ctor_get(v_c_1627_, 3);
v_isSharedCheck_1981_ = !lean_is_exclusive(v_c_1627_);
if (v_isSharedCheck_1981_ == 0)
{
v___x_1917_ = v_c_1627_;
v_isShared_1918_ = v_isSharedCheck_1981_;
goto v_resetjp_1916_;
}
else
{
lean_inc(v_k_1915_);
lean_inc(v_args_1914_);
lean_inc(v_fn_1913_);
lean_inc(v_results_1912_);
lean_dec(v_c_1627_);
v___x_1917_ = lean_box(0);
v_isShared_1918_ = v_isSharedCheck_1981_;
goto v_resetjp_1916_;
}
v_resetjp_1916_:
{
lean_object* v___x_1919_; size_t v_sz_1920_; size_t v___x_1921_; lean_object* v___y_1922_; uint8_t v___y_1923_; 
v___x_1919_ = l_Lean_IR_instInhabitedParam_default;
v_sz_1920_ = lean_array_size(v_args_1914_);
v___x_1921_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerReturnValues_spec__0___redArg(v_sz_1920_, v___x_1921_, v_args_1914_, v_a_1628_);
v___y_1922_ = _res.v0;
v___y_1923_ = _res.v1;
}
if (v___y_1923_ == 0)
{
lean_object* v___y_1924_; uint8_t v___y_1925_; 
{
struct lean_results_1 _res = l_Lean_IR_ToIR_getDeclModule___redArg(v_fn_1913_, v_a_1630_);
v___y_1924_ = _res.v0;
v___y_1925_ = _res.v1;
}
if (v___y_1925_ == 0)
{
lean_object* v___x_1926_; lean_object* v___y_1927_; uint8_t v___y_1928_; 
lean_inc(v_fn_1913_);
v___x_1926_ = lean_alloc_ctor(6, 3, 0);
lean_ctor_set(v___x_1926_, 0, v_fn_1913_);
lean_ctor_set(v___x_1926_, 1, v___y_1922_);
lean_ctor_set(v___x_1926_, 2, v___y_1924_);
{
struct lean_results_1 _res = l_Lean_IR_ToIR_freshVar___redArg(v_a_1628_);
v___y_1927_ = _res.v0;
v___y_1928_ = _res.v1;
}
if (v___y_1928_ == 0)
{
uint8_t v___x_1929_; uint8_t v___x_1930_; 
v___x_1929_ = 1;
lean_inc_ref(v_results_1912_);
v___x_1930_ = l_Lean_Compiler_LCNF_Code_isReturnOfValues(v___x_1929_, v_k_1915_, v_results_1912_);
if (v___x_1930_ == 0)
{
lean_object* v___y_1931_; uint8_t v___y_1932_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getResultLayout_x3f___redArg(v_fn_1913_, v_a_1630_);
v___y_1931_ = _res.v0;
v___y_1932_ = _res.v1;
}
if (v___y_1932_ == 0)
{
if (lean_obj_tag(v___y_1931_) == 1)
{
lean_object* v_val_1933_; size_t v_sz_1934_; lean_object* v___y_1935_; uint8_t v___y_1936_; 
v_val_1933_ = lean_ctor_get(v___y_1931_, 0);
lean_inc(v_val_1933_);
lean_dec_ref_known(v___y_1931_, 1);
v_sz_1934_ = lean_array_size(v_results_1912_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__1___redArg(v_sz_1934_, v___x_1921_, v_results_1912_, v_a_1628_);
v___y_1935_ = _res.v0;
v___y_1936_ = _res.v1;
}
if (v___y_1936_ == 0)
{
lean_object* v___y_1937_; uint8_t v___y_1938_; 
{
struct lean_results_1 _res = l_Lean_IR_ToIR_freshJP___redArg(v_a_1628_);
v___y_1937_ = _res.v0;
v___y_1938_ = _res.v1;
}
if (v___y_1938_ == 0)
{
lean_object* v_ctors_1939_; lean_object* v_numObjs_1940_; size_t v_sz_1941_; lean_object* v___y_1942_; uint8_t v___y_1943_; 
v_ctors_1939_ = lean_ctor_get(v_val_1933_, 0);
lean_inc_ref(v_ctors_1939_);
v_numObjs_1940_ = lean_ctor_get(v_val_1933_, 1);
lean_inc(v_numObjs_1940_);
v_sz_1941_ = lean_array_size(v_ctors_1939_);
lean_inc(v___y_1937_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__3___redArg(v_val_1933_, v___y_1937_, v_sz_1941_, v___x_1921_, v_ctors_1939_, v_a_1628_);
v___y_1942_ = _res.v0;
v___y_1943_ = _res.v1;
}
lean_dec(v_val_1933_);
if (v___y_1943_ == 0)
{
lean_object* v___y_1944_; uint8_t v___y_1945_; 
{
struct lean_results_1 _res = l_Lean_IR_ToIR_lowerCode(v_k_1915_, v_a_1628_, v_a_1629_, v_a_1630_);
v___y_1944_ = _res.v0;
v___y_1945_ = _res.v1;
}
if (v___y_1945_ == 0)
{
lean_object* v___x_1946_; lean_object* v___x_1947_; lean_object* v___x_1948_; lean_object* v___y_1949_; uint8_t v___y_1950_; 
v___x_1946_ = lean_unsigned_to_nat(1u);
lean_inc_n(v___y_1927_, 2);
v___x_1947_ = lean_alloc_ctor(7, 3, 2);
lean_ctor_set(v___x_1947_, 0, v___y_1927_);
lean_ctor_set(v___x_1947_, 1, v___x_1946_);
lean_ctor_set(v___x_1947_, 2, v___y_1944_);
lean_ctor_set_uint8(v___x_1947_, sizeof(void*)*3, v___x_1930_);
lean_ctor_set_uint8(v___x_1947_, sizeof(void*)*3 + 1, v___x_1930_);
v___x_1948_ = lean_unsigned_to_nat(0u);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_IR_ToIR_lowerCode_spec__4___redArg(v_numObjs_1940_, v___y_1935_, v___y_1927_, v___x_1930_, v___x_1948_, v___x_1947_);
v___y_1949_ = _res.v0;
v___y_1950_ = _res.v1;
}
lean_dec(v_numObjs_1940_);
if (v___y_1950_ == 0)
{
lean_object* v___x_1951_; lean_object* v___x_1952_; lean_object* v___x_1953_; lean_object* v___x_1954_; lean_object* v___x_1955_; lean_object* v___x_1956_; lean_object* v___x_1957_; lean_object* v___x_1959_; 
v___x_1951_ = lean_box(7);
v___x_1952_ = lean_array_get_size(v___y_1935_);
v___x_1953_ = lean_nat_sub(v___x_1952_, v___x_1946_);
v___x_1954_ = lean_array_get(v___x_1919_, v___y_1935_, v___x_1953_);
lean_dec(v___x_1953_);
lean_dec(v___y_1935_);
v___x_1955_ = lean_mk_empty_array_with_capacity(v___x_1946_);
v___x_1956_ = lean_array_push(v___x_1955_, v___x_1954_);
v___x_1957_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__14));
lean_inc(v___y_1927_);
if (v_isShared_1918_ == 0)
{
lean_ctor_set_tag(v___x_1917_, 9);
lean_ctor_set(v___x_1917_, 3, v___y_1942_);
lean_ctor_set(v___x_1917_, 2, v___x_1951_);
lean_ctor_set(v___x_1917_, 1, v___y_1927_);
lean_ctor_set(v___x_1917_, 0, v___x_1957_);
v___x_1959_ = v___x_1917_;
goto v_reusejp_1958_;
}
else
{
lean_object* v_reuseFailAlloc_1963_; 
v_reuseFailAlloc_1963_ = lean_alloc_ctor(9, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1963_, 0, v___x_1957_);
lean_ctor_set(v_reuseFailAlloc_1963_, 1, v___y_1927_);
lean_ctor_set(v_reuseFailAlloc_1963_, 2, v___x_1951_);
lean_ctor_set(v_reuseFailAlloc_1963_, 3, v___y_1942_);
v___x_1959_ = v_reuseFailAlloc_1963_;
goto v_reusejp_1958_;
}
v_reusejp_1958_:
{
lean_object* v___x_1960_; lean_object* v___x_1961_; uint8_t v_tag_1962_; 
v___x_1960_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_1960_, 0, v___y_1937_);
lean_ctor_set(v___x_1960_, 1, v___x_1956_);
lean_ctor_set(v___x_1960_, 2, v___y_1949_);
lean_ctor_set(v___x_1960_, 3, v___x_1959_);
v___x_1961_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1961_, 0, v___y_1927_);
lean_ctor_set(v___x_1961_, 1, v___x_1951_);
lean_ctor_set(v___x_1961_, 2, v___x_1926_);
lean_ctor_set(v___x_1961_, 3, v___x_1960_);
v_tag_1962_ = 0;
struct lean_results_1 _res = {v___x_1961_, v_tag_1962_};
return _res;
}
}
else
{
lean_dec(v___y_1942_);
lean_dec(v___y_1937_);
lean_dec(v___y_1935_);
lean_dec(v___y_1927_);
lean_dec_ref_known(v___x_1926_, 3);
lean_del_object(v___x_1917_);
struct lean_results_1 _res = {v___y_1949_, v___y_1950_};
return _res;
}
}
else
{
lean_dec(v___y_1942_);
lean_dec(v_numObjs_1940_);
lean_dec(v___y_1937_);
lean_dec(v___y_1935_);
lean_dec(v___y_1927_);
lean_dec_ref_known(v___x_1926_, 3);
lean_del_object(v___x_1917_);
struct lean_results_1 _res = {v___y_1944_, v___y_1945_};
return _res;
}
}
else
{
uint8_t v_tag_1964_; 
lean_dec(v_numObjs_1940_);
lean_dec(v___y_1937_);
lean_dec(v___y_1935_);
lean_dec(v___y_1927_);
lean_dec_ref_known(v___x_1926_, 3);
lean_del_object(v___x_1917_);
lean_dec_ref(v_k_1915_);
v_tag_1964_ = 1;
struct lean_results_1 _res = {v___y_1942_, v_tag_1964_};
return _res;
}
}
else
{
uint8_t v_tag_1965_; 
lean_dec(v___y_1935_);
lean_dec(v_val_1933_);
lean_dec(v___y_1927_);
lean_dec_ref_known(v___x_1926_, 3);
lean_del_object(v___x_1917_);
lean_dec_ref(v_k_1915_);
v_tag_1965_ = 1;
struct lean_results_1 _res = {v___y_1937_, v_tag_1965_};
return _res;
}
}
else
{
uint8_t v_tag_1966_; 
lean_dec(v_val_1933_);
lean_dec(v___y_1927_);
lean_dec_ref_known(v___x_1926_, 3);
lean_del_object(v___x_1917_);
lean_dec_ref(v_k_1915_);
v_tag_1966_ = 1;
struct lean_results_1 _res = {v___y_1935_, v_tag_1966_};
return _res;
}
}
else
{
lean_object* v___x_1967_; 
lean_dec(v___y_1931_);
lean_dec(v___y_1927_);
lean_dec_ref_known(v___x_1926_, 3);
lean_del_object(v___x_1917_);
lean_dec_ref(v_k_1915_);
lean_dec_ref(v_results_1912_);
v___x_1967_ = lean_obj_once(&l_Lean_IR_ToIR_lowerCode___closed__15, &l_Lean_IR_ToIR_lowerCode___closed__15_once, _init_l_Lean_IR_ToIR_lowerCode___closed__15);
return l_panic___at___00Lean_IR_ToIR_lowerReturnValues_spec__2(v___x_1967_, v_a_1628_, v_a_1629_, v_a_1630_);
}
}
else
{
uint8_t v_tag_1970_; 
lean_dec(v___y_1927_);
lean_dec_ref_known(v___x_1926_, 3);
lean_del_object(v___x_1917_);
lean_dec_ref(v_k_1915_);
lean_dec_ref(v_results_1912_);
v_tag_1970_ = 1;
struct lean_results_1 _res = {v___y_1931_, v_tag_1970_};
return _res;
}
}
else
{
lean_object* v___x_1971_; lean_object* v___x_1972_; lean_object* v___x_1973_; lean_object* v___x_1975_; 
lean_dec_ref(v_k_1915_);
lean_dec(v_fn_1913_);
lean_dec_ref(v_results_1912_);
v___x_1971_ = lean_box(7);
lean_inc(v___y_1927_);
v___x_1972_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1972_, 0, v___y_1927_);
v___x_1973_ = lean_alloc_ctor(10, 1, 0);
lean_ctor_set(v___x_1973_, 0, v___x_1972_);
if (v_isShared_1918_ == 0)
{
lean_ctor_set_tag(v___x_1917_, 0);
lean_ctor_set(v___x_1917_, 3, v___x_1973_);
lean_ctor_set(v___x_1917_, 2, v___x_1926_);
lean_ctor_set(v___x_1917_, 1, v___x_1971_);
lean_ctor_set(v___x_1917_, 0, v___y_1927_);
v___x_1975_ = v___x_1917_;
goto v_reusejp_1974_;
}
else
{
lean_object* v_reuseFailAlloc_1977_; 
v_reuseFailAlloc_1977_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1977_, 0, v___y_1927_);
lean_ctor_set(v_reuseFailAlloc_1977_, 1, v___x_1971_);
lean_ctor_set(v_reuseFailAlloc_1977_, 2, v___x_1926_);
lean_ctor_set(v_reuseFailAlloc_1977_, 3, v___x_1973_);
v___x_1975_ = v_reuseFailAlloc_1977_;
goto v_reusejp_1974_;
}
v_reusejp_1974_:
{
uint8_t v_tag_1976_; 
v_tag_1976_ = 0;
struct lean_results_1 _res = {v___x_1975_, v_tag_1976_};
return _res;
}
}
}
else
{
uint8_t v_tag_1978_; 
lean_dec_ref_known(v___x_1926_, 3);
lean_del_object(v___x_1917_);
lean_dec_ref(v_k_1915_);
lean_dec(v_fn_1913_);
lean_dec_ref(v_results_1912_);
v_tag_1978_ = 1;
struct lean_results_1 _res = {v___y_1927_, v_tag_1978_};
return _res;
}
}
else
{
uint8_t v_tag_1979_; 
lean_dec(v___y_1922_);
lean_del_object(v___x_1917_);
lean_dec_ref(v_k_1915_);
lean_dec(v_fn_1913_);
lean_dec_ref(v_results_1912_);
v_tag_1979_ = 1;
struct lean_results_1 _res = {v___y_1924_, v_tag_1979_};
return _res;
}
}
else
{
uint8_t v_tag_1980_; 
lean_del_object(v___x_1917_);
lean_dec_ref(v_k_1915_);
lean_dec(v_fn_1913_);
lean_dec_ref(v_results_1912_);
v_tag_1980_ = 1;
struct lean_results_1 _res = {v___y_1922_, v_tag_1980_};
return _res;
}
}
}
case 15:
{
lean_object* v_args_1982_; lean_object* v___x_1983_; 
v_args_1982_ = lean_ctor_get(v_c_1627_, 0);
lean_inc_ref(v_args_1982_);
lean_dec_ref_known(v_c_1627_, 1);
v___x_1983_ = lean_box(0);
return l_Lean_IR_ToIR_lowerReturnValues(v_args_1982_, v___x_1983_, v_a_1628_, v_a_1629_, v_a_1630_);
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_mkErased___redArg(lean_object* v_decl_1986_, lean_object* v_k_1987_, lean_object* v_a_1988_, lean_object* v_a_1989_, lean_object* v_a_1990_){
_start:
{
lean_object* v_fvarId_1992_; lean_object* v___y_1993_; uint8_t v___y_1994_; 
v_fvarId_1992_ = lean_ctor_get(v_decl_1986_, 0);
lean_inc(v_fvarId_1992_);
lean_dec_ref(v_decl_1986_);
{
struct lean_results_1 _res = l_Lean_IR_ToIR_bindErased___redArg(v_fvarId_1992_, v_a_1988_);
v___y_1993_ = _res.v0;
v___y_1994_ = _res.v1;
}
if (v___y_1994_ == 0)
{
lean_dec(v___y_1993_);
return l_Lean_IR_ToIR_lowerCode(v_k_1987_, v_a_1988_, v_a_1989_, v_a_1990_);
}
else
{
uint8_t v_tag_1997_; 
lean_dec_ref(v_k_1987_);
v_tag_1997_ = 1;
struct lean_results_1 _res = {v___y_1993_, v_tag_1997_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_mkErased___redArg___boxed(lean_object* v_decl_1998_, lean_object* v_k_1999_, lean_object* v_a_2000_, lean_object* v_a_2001_, lean_object* v_a_2002_, lean_object* v_a_2003_){
_start:
{
lean_object* v_res_2004_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_mkErased___redArg(v_decl_1998_, v_k_1999_, v_a_2000_, v_a_2001_, v_a_2002_);
v_res_2004_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2004_, 0, _res.v0);
}
lean_dec(v_a_2002_);
lean_dec_ref(v_a_2001_);
lean_dec(v_a_2000_);
return v_res_2004_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_withGetFVarValue___boxed(lean_object* v_decl_2005_, lean_object* v_k_2006_, lean_object* v_fvarId_2007_, lean_object* v_f_2008_, lean_object* v_a_2009_, lean_object* v_a_2010_, lean_object* v_a_2011_, lean_object* v_a_2012_){
_start:
{
lean_object* v_res_2013_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_withGetFVarValue(v_decl_2005_, v_k_2006_, v_fvarId_2007_, v_f_2008_, v_a_2009_, v_a_2010_, v_a_2011_);
v_res_2013_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2013_, 0, _res.v0);
}
lean_dec(v_a_2011_);
lean_dec_ref(v_a_2010_);
lean_dec(v_a_2009_);
lean_dec(v_fvarId_2007_);
return v_res_2013_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__2___boxed(lean_object* v_sz_2014_, lean_object* v_i_2015_, lean_object* v_bs_2016_, lean_object* v___y_2017_, lean_object* v___y_2018_, lean_object* v___y_2019_, lean_object* v___y_2020_){
_start:
{
size_t v_sz_boxed_2021_; size_t v_i_boxed_2022_; lean_object* v_res_2023_; 
v_sz_boxed_2021_ = lean_unbox_usize(v_sz_2014_);
lean_dec(v_sz_2014_);
v_i_boxed_2022_ = lean_unbox_usize(v_i_2015_);
lean_dec(v_i_2015_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__2(v_sz_boxed_2021_, v_i_boxed_2022_, v_bs_2016_, v___y_2017_, v___y_2018_, v___y_2019_);
v_res_2023_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2023_, 0, _res.v0);
}
lean_dec(v___y_2019_);
lean_dec_ref(v___y_2018_);
lean_dec(v___y_2017_);
return v_res_2023_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerAlt___boxed(lean_object* v_a_2024_, lean_object* v_a_2025_, lean_object* v_a_2026_, lean_object* v_a_2027_, lean_object* v_a_2028_){
_start:
{
lean_object* v_res_2029_; 
{
struct lean_results_1 _res = l_Lean_IR_ToIR_lowerAlt(v_a_2024_, v_a_2025_, v_a_2026_, v_a_2027_);
v_res_2029_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2029_, 0, _res.v0);
}
lean_dec(v_a_2027_);
lean_dec_ref(v_a_2026_);
lean_dec(v_a_2025_);
return v_res_2029_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___boxed(lean_object* v_decl_2030_, lean_object* v_k_2031_, lean_object* v_a_2032_, lean_object* v_a_2033_, lean_object* v_a_2034_, lean_object* v_a_2035_){
_start:
{
lean_object* v_res_2036_; 
{
struct lean_results_1 _res = l_Lean_IR_ToIR_lowerLet(v_decl_2030_, v_k_2031_, v_a_2032_, v_a_2033_, v_a_2034_);
v_res_2036_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2036_, 0, _res.v0);
}
lean_dec(v_a_2034_);
lean_dec_ref(v_a_2033_);
lean_dec(v_a_2032_);
return v_res_2036_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerCode___boxed(lean_object* v_c_2037_, lean_object* v_a_2038_, lean_object* v_a_2039_, lean_object* v_a_2040_, lean_object* v_a_2041_){
_start:
{
lean_object* v_res_2042_; 
{
struct lean_results_1 _res = l_Lean_IR_ToIR_lowerCode(v_c_2037_, v_a_2038_, v_a_2039_, v_a_2040_);
v_res_2042_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2042_, 0, _res.v0);
}
lean_dec(v_a_2040_);
lean_dec_ref(v_a_2039_);
lean_dec(v_a_2038_);
return v_res_2042_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_mkErased(lean_object* v_decl_2043_, lean_object* v_k_2044_, lean_object* v_x_2045_, lean_object* v_a_2046_, lean_object* v_a_2047_, lean_object* v_a_2048_){
_start:
{
return l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_mkErased___redArg(v_decl_2043_, v_k_2044_, v_a_2046_, v_a_2047_, v_a_2048_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_mkErased___boxed(lean_object* v_decl_2052_, lean_object* v_k_2053_, lean_object* v_x_2054_, lean_object* v_a_2055_, lean_object* v_a_2056_, lean_object* v_a_2057_, lean_object* v_a_2058_){
_start:
{
lean_object* v_res_2059_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_mkErased(v_decl_2052_, v_k_2053_, v_x_2054_, v_a_2055_, v_a_2056_, v_a_2057_);
v_res_2059_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2059_, 0, _res.v0);
}
lean_dec(v_a_2057_);
lean_dec_ref(v_a_2056_);
lean_dec(v_a_2055_);
return v_res_2059_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__1(size_t v_sz_2060_, size_t v_i_2061_, lean_object* v_bs_2062_, lean_object* v___y_2063_, lean_object* v___y_2064_, lean_object* v___y_2065_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__1___redArg(v_sz_2060_, v_i_2061_, v_bs_2062_, v___y_2063_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__1___boxed(lean_object* v_sz_2069_, lean_object* v_i_2070_, lean_object* v_bs_2071_, lean_object* v___y_2072_, lean_object* v___y_2073_, lean_object* v___y_2074_, lean_object* v___y_2075_){
_start:
{
size_t v_sz_boxed_2076_; size_t v_i_boxed_2077_; lean_object* v_res_2078_; 
v_sz_boxed_2076_ = lean_unbox_usize(v_sz_2069_);
lean_dec(v_sz_2069_);
v_i_boxed_2077_ = lean_unbox_usize(v_i_2070_);
lean_dec(v_i_2070_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__1(v_sz_boxed_2076_, v_i_boxed_2077_, v_bs_2071_, v___y_2072_, v___y_2073_, v___y_2074_);
v_res_2078_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2078_, 0, _res.v0);
}
lean_dec(v___y_2074_);
lean_dec_ref(v___y_2073_);
lean_dec(v___y_2072_);
return v_res_2078_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__3(lean_object* v_val_2079_, lean_object* v_a_2080_, lean_object* v_as_2081_, size_t v_sz_2082_, size_t v_i_2083_, lean_object* v_bs_2084_, lean_object* v___y_2085_, lean_object* v___y_2086_, lean_object* v___y_2087_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__3___redArg(v_val_2079_, v_a_2080_, v_sz_2082_, v_i_2083_, v_bs_2084_, v___y_2085_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__3___boxed(lean_object* v_val_2091_, lean_object* v_a_2092_, lean_object* v_as_2093_, lean_object* v_sz_2094_, lean_object* v_i_2095_, lean_object* v_bs_2096_, lean_object* v___y_2097_, lean_object* v___y_2098_, lean_object* v___y_2099_, lean_object* v___y_2100_){
_start:
{
size_t v_sz_boxed_2101_; size_t v_i_boxed_2102_; lean_object* v_res_2103_; 
v_sz_boxed_2101_ = lean_unbox_usize(v_sz_2094_);
lean_dec(v_sz_2094_);
v_i_boxed_2102_ = lean_unbox_usize(v_i_2095_);
lean_dec(v_i_2095_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__3(v_val_2091_, v_a_2092_, v_as_2093_, v_sz_boxed_2101_, v_i_boxed_2102_, v_bs_2096_, v___y_2097_, v___y_2098_, v___y_2099_);
v_res_2103_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2103_, 0, _res.v0);
}
lean_dec(v___y_2099_);
lean_dec_ref(v___y_2098_);
lean_dec(v___y_2097_);
lean_dec_ref(v_as_2093_);
lean_dec_ref(v_val_2091_);
return v_res_2103_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_IR_ToIR_lowerCode_spec__4(lean_object* v_upperBound_2104_, lean_object* v_a_2105_, lean_object* v_a_2106_, uint8_t v___x_2107_, lean_object* v_inst_2108_, lean_object* v_R_2109_, lean_object* v_a_2110_, lean_object* v_b_2111_, lean_object* v_c_2112_, lean_object* v___y_2113_, lean_object* v___y_2114_, lean_object* v___y_2115_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_IR_ToIR_lowerCode_spec__4___redArg(v_upperBound_2104_, v_a_2105_, v_a_2106_, v___x_2107_, v_a_2110_, v_b_2111_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_IR_ToIR_lowerCode_spec__4___boxed(lean_object* v_upperBound_2119_, lean_object* v_a_2120_, lean_object* v_a_2121_, lean_object* v___x_2122_, lean_object* v_inst_2123_, lean_object* v_R_2124_, lean_object* v_a_2125_, lean_object* v_b_2126_, lean_object* v_c_2127_, lean_object* v___y_2128_, lean_object* v___y_2129_, lean_object* v___y_2130_, lean_object* v___y_2131_){
_start:
{
uint8_t v___x_14981__boxed_2132_; lean_object* v_res_2133_; 
v___x_14981__boxed_2132_ = lean_unbox(v___x_2122_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_IR_ToIR_lowerCode_spec__4(v_upperBound_2119_, v_a_2120_, v_a_2121_, v___x_14981__boxed_2132_, v_inst_2123_, v_R_2124_, v_a_2125_, v_b_2126_, v_c_2127_, v___y_2128_, v___y_2129_, v___y_2130_);
v_res_2133_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2133_, 0, _res.v0);
}
lean_dec(v___y_2130_);
lean_dec_ref(v___y_2129_);
lean_dec(v___y_2128_);
lean_dec_ref(v_a_2120_);
lean_dec(v_upperBound_2119_);
return v_res_2133_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_ToIR_lowerDecl(lean_object* v_d_2134_, lean_object* v_a_2135_, lean_object* v_a_2136_, lean_object* v_a_2137_){
_start:
{
lean_object* v_toSignature_2139_; lean_object* v_value_2140_; lean_object* v_name_2141_; lean_object* v_type_2142_; lean_object* v_params_2143_; size_t v_sz_2144_; size_t v___x_2145_; lean_object* v___y_2146_; uint8_t v___y_2147_; 
v_toSignature_2139_ = lean_ctor_get(v_d_2134_, 0);
lean_inc_ref(v_toSignature_2139_);
v_value_2140_ = lean_ctor_get(v_d_2134_, 1);
lean_inc_ref(v_value_2140_);
lean_dec_ref(v_d_2134_);
v_name_2141_ = lean_ctor_get(v_toSignature_2139_, 0);
lean_inc(v_name_2141_);
v_type_2142_ = lean_ctor_get(v_toSignature_2139_, 2);
lean_inc_ref(v_type_2142_);
v_params_2143_ = lean_ctor_get(v_toSignature_2139_, 3);
lean_inc_ref(v_params_2143_);
lean_dec_ref(v_toSignature_2139_);
v_sz_2144_ = lean_array_size(v_params_2143_);
v___x_2145_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__1___redArg(v_sz_2144_, v___x_2145_, v_params_2143_, v_a_2135_);
v___y_2146_ = _res.v0;
v___y_2147_ = _res.v1;
}
if (v___y_2147_ == 0)
{
lean_object* v___x_2148_; 
v___x_2148_ = l_Lean_IR_toIRType(v_type_2142_);
lean_dec_ref(v_type_2142_);
if (lean_ptr_tag(v_value_2140_) == 0)
{
lean_object* v_code_2149_; lean_object* v___x_2151_; uint8_t v_isShared_2152_; uint8_t v_isSharedCheck_2197_; 
v_code_2149_ = lean_ctor_get(v_value_2140_, 0);
v_isSharedCheck_2197_ = !lean_is_exclusive(v_value_2140_);
if (v_isSharedCheck_2197_ == 0)
{
v___x_2151_ = v_value_2140_;
v_isShared_2152_ = v_isSharedCheck_2197_;
goto v_resetjp_2150_;
}
else
{
lean_inc(v_code_2149_);
lean_dec(v_value_2140_);
v___x_2151_ = lean_box(0);
v_isShared_2152_ = v_isSharedCheck_2197_;
goto v_resetjp_2150_;
}
v_resetjp_2150_:
{
lean_object* v___y_2153_; uint8_t v___y_2154_; 
lean_inc(v_name_2141_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getResultLayout_x3f___redArg(v_name_2141_, v_a_2137_);
v___y_2153_ = _res.v0;
v___y_2154_ = _res.v1;
}
if (v___y_2154_ == 0)
{
lean_object* v___x_2155_; lean_object* v_vars_2156_; lean_object* v_joinPoints_2157_; lean_object* v_nextVarId_2158_; lean_object* v_nextJpId_2159_; lean_object* v___x_2161_; uint8_t v_isShared_2162_; uint8_t v_isSharedCheck_2194_; 
v___x_2155_ = lean_st_ref_take(v_a_2135_);
v_vars_2156_ = lean_ctor_get(v___x_2155_, 1);
v_joinPoints_2157_ = lean_ctor_get(v___x_2155_, 2);
v_nextVarId_2158_ = lean_ctor_get(v___x_2155_, 3);
v_nextJpId_2159_ = lean_ctor_get(v___x_2155_, 4);
v_isSharedCheck_2194_ = !lean_is_exclusive(v___x_2155_);
if (v_isSharedCheck_2194_ == 0)
{
lean_object* v_unused_2195_; 
v_unused_2195_ = lean_ctor_get(v___x_2155_, 0);
lean_dec(v_unused_2195_);
v___x_2161_ = v___x_2155_;
v_isShared_2162_ = v_isSharedCheck_2194_;
goto v_resetjp_2160_;
}
else
{
lean_inc(v_nextJpId_2159_);
lean_inc(v_nextVarId_2158_);
lean_inc(v_joinPoints_2157_);
lean_inc(v_vars_2156_);
lean_dec(v___x_2155_);
v___x_2161_ = lean_box(0);
v_isShared_2162_ = v_isSharedCheck_2194_;
goto v_resetjp_2160_;
}
v_resetjp_2160_:
{
lean_object* v___x_2164_; 
if (v_isShared_2162_ == 0)
{
lean_ctor_set(v___x_2161_, 0, v___y_2153_);
v___x_2164_ = v___x_2161_;
goto v_reusejp_2163_;
}
else
{
lean_object* v_reuseFailAlloc_2193_; 
v_reuseFailAlloc_2193_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2193_, 0, v___y_2153_);
lean_ctor_set(v_reuseFailAlloc_2193_, 1, v_vars_2156_);
lean_ctor_set(v_reuseFailAlloc_2193_, 2, v_joinPoints_2157_);
lean_ctor_set(v_reuseFailAlloc_2193_, 3, v_nextVarId_2158_);
lean_ctor_set(v_reuseFailAlloc_2193_, 4, v_nextJpId_2159_);
v___x_2164_ = v_reuseFailAlloc_2193_;
goto v_reusejp_2163_;
}
v_reusejp_2163_:
{
lean_object* v___x_2165_; lean_object* v___y_2166_; uint8_t v___y_2167_; 
v___x_2165_ = lean_st_ref_put(v_a_2135_, v___x_2164_);
{
struct lean_results_1 _res = l_Lean_IR_ToIR_lowerCode(v_code_2149_, v_a_2135_, v_a_2136_, v_a_2137_);
v___y_2166_ = _res.v0;
v___y_2167_ = _res.v1;
}
if (v___y_2167_ == 0)
{
lean_object* v___x_2168_; lean_object* v_nextJpId_2169_; lean_object* v___x_2170_; lean_object* v___x_2171_; lean_object* v___x_2172_; lean_object* v_nextVarId_2173_; lean_object* v___x_2175_; uint8_t v_isShared_2176_; uint8_t v_isSharedCheck_2187_; 
v___x_2168_ = lean_st_ref_get(v_a_2135_);
v_nextJpId_2169_ = lean_ctor_get(v___x_2168_, 4);
lean_inc(v_nextJpId_2169_);
lean_dec(v___x_2168_);
v___x_2170_ = lean_unsigned_to_nat(1u);
v___x_2171_ = lean_nat_sub(v_nextJpId_2169_, v___x_2170_);
lean_dec(v_nextJpId_2169_);
v___x_2172_ = lean_st_ref_get(v_a_2135_);
v_nextVarId_2173_ = lean_ctor_get(v___x_2172_, 3);
v_isSharedCheck_2187_ = !lean_is_exclusive(v___x_2172_);
if (v_isSharedCheck_2187_ == 0)
{
lean_object* v_unused_2188_; lean_object* v_unused_2189_; lean_object* v_unused_2190_; lean_object* v_unused_2191_; 
v_unused_2188_ = lean_ctor_get(v___x_2172_, 4);
lean_dec(v_unused_2188_);
v_unused_2189_ = lean_ctor_get(v___x_2172_, 2);
lean_dec(v_unused_2189_);
v_unused_2190_ = lean_ctor_get(v___x_2172_, 1);
lean_dec(v_unused_2190_);
v_unused_2191_ = lean_ctor_get(v___x_2172_, 0);
lean_dec(v_unused_2191_);
v___x_2175_ = v___x_2172_;
v_isShared_2176_ = v_isSharedCheck_2187_;
goto v_resetjp_2174_;
}
else
{
lean_inc(v_nextVarId_2173_);
lean_dec(v___x_2172_);
v___x_2175_ = lean_box(0);
v_isShared_2176_ = v_isSharedCheck_2187_;
goto v_resetjp_2174_;
}
v_resetjp_2174_:
{
lean_object* v___x_2177_; lean_object* v___x_2178_; lean_object* v___x_2179_; lean_object* v___x_2181_; 
v___x_2177_ = lean_nat_sub(v_nextVarId_2173_, v___x_2170_);
lean_dec(v_nextVarId_2173_);
v___x_2178_ = lean_box(0);
v___x_2179_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2179_, 0, v___x_2178_);
lean_ctor_set(v___x_2179_, 1, v___x_2171_);
lean_ctor_set(v___x_2179_, 2, v___x_2177_);
if (v_isShared_2176_ == 0)
{
lean_ctor_set(v___x_2175_, 4, v___x_2179_);
lean_ctor_set(v___x_2175_, 3, v___y_2166_);
lean_ctor_set(v___x_2175_, 2, v___x_2148_);
lean_ctor_set(v___x_2175_, 1, v___y_2146_);
lean_ctor_set(v___x_2175_, 0, v_name_2141_);
v___x_2181_ = v___x_2175_;
goto v_reusejp_2180_;
}
else
{
lean_object* v_reuseFailAlloc_2186_; 
v_reuseFailAlloc_2186_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2186_, 0, v_name_2141_);
lean_ctor_set(v_reuseFailAlloc_2186_, 1, v___y_2146_);
lean_ctor_set(v_reuseFailAlloc_2186_, 2, v___x_2148_);
lean_ctor_set(v_reuseFailAlloc_2186_, 3, v___y_2166_);
lean_ctor_set(v_reuseFailAlloc_2186_, 4, v___x_2179_);
v___x_2181_ = v_reuseFailAlloc_2186_;
goto v_reusejp_2180_;
}
v_reusejp_2180_:
{
lean_object* v___x_2183_; 
if (v_isShared_2152_ == 0)
{
lean_ctor_set_tag(v___x_2151_, 1);
lean_ctor_set(v___x_2151_, 0, v___x_2181_);
v___x_2183_ = v___x_2151_;
goto v_reusejp_2182_;
}
else
{
lean_object* v_reuseFailAlloc_2185_; 
v_reuseFailAlloc_2185_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2185_, 0, v___x_2181_);
v___x_2183_ = v_reuseFailAlloc_2185_;
goto v_reusejp_2182_;
}
v_reusejp_2182_:
{
uint8_t v_tag_2184_; 
v_tag_2184_ = 0;
struct lean_results_1 _res = {v___x_2183_, v_tag_2184_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2192_; 
lean_del_object(v___x_2151_);
lean_dec(v___x_2148_);
lean_dec(v___y_2146_);
lean_dec(v_name_2141_);
v_tag_2192_ = 1;
struct lean_results_1 _res = {v___y_2166_, v_tag_2192_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2196_; 
lean_del_object(v___x_2151_);
lean_dec_ref(v_code_2149_);
lean_dec(v___x_2148_);
lean_dec(v___y_2146_);
lean_dec(v_name_2141_);
v_tag_2196_ = 1;
struct lean_results_1 _res = {v___y_2153_, v_tag_2196_};
return _res;
}
}
}
else
{
lean_object* v_externAttrData_2198_; lean_object* v___x_2200_; uint8_t v_isShared_2201_; uint8_t v_isSharedCheck_2213_; 
v_externAttrData_2198_ = lean_ctor_get(v_value_2140_, 0);
v_isSharedCheck_2213_ = !lean_is_exclusive(v_value_2140_);
if (v_isSharedCheck_2213_ == 0)
{
v___x_2200_ = v_value_2140_;
v_isShared_2201_ = v_isSharedCheck_2213_;
goto v_resetjp_2199_;
}
else
{
lean_inc(v_externAttrData_2198_);
lean_dec(v_value_2140_);
v___x_2200_ = lean_box(0);
v_isShared_2201_ = v_isSharedCheck_2213_;
goto v_resetjp_2199_;
}
v_resetjp_2199_:
{
uint8_t v___x_2202_; 
v___x_2202_ = l_List_isEmpty___redArg(v_externAttrData_2198_);
if (v___x_2202_ == 0)
{
lean_object* v___x_2203_; lean_object* v___x_2205_; 
v___x_2203_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_2203_, 0, v_name_2141_);
lean_ctor_set(v___x_2203_, 1, v___y_2146_);
lean_ctor_set(v___x_2203_, 2, v___x_2148_);
lean_ctor_set(v___x_2203_, 3, v_externAttrData_2198_);
if (v_isShared_2201_ == 0)
{
lean_ctor_set(v___x_2200_, 0, v___x_2203_);
v___x_2205_ = v___x_2200_;
goto v_reusejp_2204_;
}
else
{
lean_object* v_reuseFailAlloc_2207_; 
v_reuseFailAlloc_2207_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2207_, 0, v___x_2203_);
v___x_2205_ = v_reuseFailAlloc_2207_;
goto v_reusejp_2204_;
}
v_reusejp_2204_:
{
uint8_t v_tag_2206_; 
v_tag_2206_ = 0;
struct lean_results_1 _res = {v___x_2205_, v_tag_2206_};
return _res;
}
}
else
{
lean_object* v___x_2208_; lean_object* v___y_2209_; uint8_t v___y_2210_; lean_object* v___x_2211_; uint8_t v_tag_2212_; 
lean_del_object(v___x_2200_);
lean_dec(v_externAttrData_2198_);
v___x_2208_ = l_Lean_IR_mkDummyExternDecl(v_name_2141_, v___y_2146_, v___x_2148_);
{
struct lean_results_1 _res = l_Lean_IR_ToIR_addDecl___redArg(v___x_2208_, v_a_2137_);
v___y_2209_ = _res.v0;
v___y_2210_ = _res.v1;
}
lean_dec(v___y_2209_);
v___x_2211_ = lean_box(0);
v_tag_2212_ = 0;
struct lean_results_1 _res = {v___x_2211_, v_tag_2212_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2214_; 
lean_dec_ref(v_type_2142_);
lean_dec(v_name_2141_);
lean_dec_ref(v_value_2140_);
v_tag_2214_ = 1;
struct lean_results_1 _res = {v___y_2146_, v_tag_2214_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerDecl___boxed(lean_object* v_d_2215_, lean_object* v_a_2216_, lean_object* v_a_2217_, lean_object* v_a_2218_, lean_object* v_a_2219_){
_start:
{
lean_object* v_res_2220_; 
{
struct lean_results_1 _res = l_Lean_IR_ToIR_lowerDecl(v_d_2215_, v_a_2216_, v_a_2217_, v_a_2218_);
v_res_2220_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2220_, 0, _res.v0);
}
lean_dec(v_a_2218_);
lean_dec_ref(v_a_2217_);
lean_dec(v_a_2216_);
return v_res_2220_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_IR_toIR_spec__0(lean_object* v_as_2221_, size_t v_sz_2222_, size_t v_i_2223_, lean_object* v_b_2224_, lean_object* v___y_2225_, lean_object* v___y_2226_){
_start:
{
lean_object* v_a_2229_; uint8_t v___x_2234_; 
v___x_2234_ = lean_usize_dec_lt(v_i_2223_, v_sz_2222_);
if (v___x_2234_ == 0)
{
uint8_t v_tag_2235_; 
v_tag_2235_ = 0;
struct lean_results_1 _res = {v_b_2224_, v_tag_2235_};
return _res;
}
else
{
lean_object* v_a_2236_; lean_object* v___x_2237_; lean_object* v___y_2238_; uint8_t v___y_2239_; 
v_a_2236_ = lean_array_uget_borrowed(v_as_2221_, v_i_2223_);
lean_inc(v_a_2236_);
v___x_2237_ = lean_alloc_closure((void*)(l_Lean_IR_ToIR_lowerDecl___boxed), 5, 1);
lean_closure_set(v___x_2237_, 0, v_a_2236_);
{
struct lean_results_1 _res = l_Lean_IR_ToIR_M_run___redArg(v___x_2237_, v___y_2225_, v___y_2226_);
v___y_2238_ = _res.v0;
v___y_2239_ = _res.v1;
}
if (v___y_2239_ == 0)
{
if (lean_obj_tag(v___y_2238_) == 1)
{
lean_object* v_val_2240_; lean_object* v___x_2241_; 
v_val_2240_ = lean_ctor_get(v___y_2238_, 0);
lean_inc(v_val_2240_);
lean_dec_ref_known(v___y_2238_, 1);
v___x_2241_ = lean_array_push(v_b_2224_, v_val_2240_);
v_a_2229_ = v___x_2241_;
goto v___jp_2228_;
}
else
{
lean_dec(v___y_2238_);
v_a_2229_ = v_b_2224_;
goto v___jp_2228_;
}
}
else
{
uint8_t v_tag_2242_; 
lean_dec_ref(v_b_2224_);
v_tag_2242_ = 1;
struct lean_results_1 _res = {v___y_2238_, v_tag_2242_};
return _res;
}
}
v___jp_2228_:
{
size_t v___x_2230_; size_t v___x_2231_; 
v___x_2230_ = ((size_t)1ULL);
v___x_2231_ = lean_usize_add(v_i_2223_, v___x_2230_);
v_i_2223_ = v___x_2231_;
v_b_2224_ = v_a_2229_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_IR_toIR_spec__0___boxed(lean_object* v_as_2243_, lean_object* v_sz_2244_, lean_object* v_i_2245_, lean_object* v_b_2246_, lean_object* v___y_2247_, lean_object* v___y_2248_, lean_object* v___y_2249_){
_start:
{
size_t v_sz_boxed_2250_; size_t v_i_boxed_2251_; lean_object* v_res_2252_; 
v_sz_boxed_2250_ = lean_unbox_usize(v_sz_2244_);
lean_dec(v_sz_2244_);
v_i_boxed_2251_ = lean_unbox_usize(v_i_2245_);
lean_dec(v_i_2245_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_IR_toIR_spec__0(v_as_2243_, v_sz_boxed_2250_, v_i_boxed_2251_, v_b_2246_, v___y_2247_, v___y_2248_);
v_res_2252_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2252_, 0, _res.v0);
}
lean_dec(v___y_2248_);
lean_dec_ref(v___y_2247_);
lean_dec_ref(v_as_2243_);
return v_res_2252_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_toIR(lean_object* v_decls_2255_, lean_object* v_a_2256_, lean_object* v_a_2257_){
_start:
{
lean_object* v_irDecls_2259_; size_t v_sz_2260_; size_t v___x_2261_; 
v_irDecls_2259_ = ((lean_object*)(l_Lean_IR_toIR___closed__0));
v_sz_2260_ = lean_array_size(v_decls_2255_);
v___x_2261_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_IR_toIR_spec__0(v_decls_2255_, v_sz_2260_, v___x_2261_, v_irDecls_2259_, v_a_2256_, v_a_2257_);
}
}
LEAN_EXPORT lean_object* l_Lean_IR_toIR___boxed(lean_object* v_decls_2264_, lean_object* v_a_2265_, lean_object* v_a_2266_, lean_object* v_a_2267_){
_start:
{
lean_object* v_res_2268_; 
{
struct lean_results_1 _res = l_Lean_IR_toIR(v_decls_2264_, v_a_2265_, v_a_2266_);
v_res_2268_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2268_, 0, _res.v0);
}
lean_dec(v_a_2266_);
lean_dec_ref(v_a_2265_);
lean_dec_ref(v_decls_2264_);
return v_res_2268_;
}
}
lean_object* runtime_initialize_Lean_Compiler_IR_CompilerM(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_IR_ToIRType(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_LCNF_PhaseExt(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Compiler_IR_ToIR(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Compiler_IR_CompilerM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_IR_ToIRType(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_PhaseExt(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Compiler_IR_ToIR(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Compiler_IR_CompilerM(uint8_t builtin);
lean_object* initialize_Lean_Compiler_IR_ToIRType(uint8_t builtin);
lean_object* initialize_Lean_Compiler_LCNF_PhaseExt(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Compiler_IR_ToIR(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Compiler_IR_CompilerM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_IR_ToIRType(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_LCNF_PhaseExt(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_IR_ToIR(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Compiler_IR_ToIR(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Compiler_IR_ToIR(builtin);
}
#ifdef __cplusplus
}
#endif
