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
lean_object* l_Lean_Compiler_LCNF_getResultLayout_x3f___redArg(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_M_run___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_M_run___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_M_run(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_getFVarValue___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_getFVarValue___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_getFVarValue(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_getFVarValue___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getJoinPointValue_spec__0_spec__0_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getJoinPointValue_spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getJoinPointValue_spec__0_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getJoinPointValue_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getJoinPointValue_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_getJoinPointValue___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_getJoinPointValue___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_getJoinPointValue(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_getJoinPointValue___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_freshVar___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_freshVar___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_freshVar(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_freshVar___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_freshJP___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_freshJP___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_freshJP(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_freshJP___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__1_spec__2_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_bindVar___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_bindVar___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_bindVar(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_bindVar___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__1_spec__2_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_bindJoinPoint___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_bindJoinPoint___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_bindJoinPoint(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_bindJoinPoint___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_bindErased___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_bindErased___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_bindErased(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_bindErased___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_addDecl___redArg___lam__0(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_IR_ToIR_addDecl___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IR_ToIR_addDecl___redArg___closed__0;
static lean_once_cell_t l_Lean_IR_ToIR_addDecl___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IR_ToIR_addDecl___redArg___closed__1;
static lean_once_cell_t l_Lean_IR_ToIR_addDecl___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IR_ToIR_addDecl___redArg___closed__2;
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_addDecl___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_addDecl___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_addDecl(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_addDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_getDeclModule___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_getDeclModule___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_getDeclModule(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_getDeclModule___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLitValue(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerArg___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerArg___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerParam___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerParam___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerParam(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerParam___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerCtorInfo(lean_object*);
static lean_once_cell_t l_panic___at___00Lean_IR_ToIR_lowerReturnValues_spec__2___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Lean_IR_ToIR_lowerReturnValues_spec__2___closed__0;
static const lean_closure_object l_panic___at___00Lean_IR_ToIR_lowerReturnValues_spec__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_IR_ToIR_lowerReturnValues_spec__2___closed__1 = (const lean_object*)&l_panic___at___00Lean_IR_ToIR_lowerReturnValues_spec__2___closed__1_value;
static const lean_closure_object l_panic___at___00Lean_IR_ToIR_lowerReturnValues_spec__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_IR_ToIR_lowerReturnValues_spec__2___closed__2 = (const lean_object*)&l_panic___at___00Lean_IR_ToIR_lowerReturnValues_spec__2___closed__2_value;
LEAN_EXPORT lean_object* l_panic___at___00Lean_IR_ToIR_lowerReturnValues_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_IR_ToIR_lowerReturnValues_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerReturnValues_spec__0___redArg(size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerReturnValues_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_IR_ToIR_lowerReturnValues_spec__1_spec__1___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_IR_ToIR_lowerReturnValues_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_IR_ToIR_lowerReturnValues_spec__1(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerReturnValues(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerReturnValues___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerReturnValues_spec__0(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerReturnValues_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_IR_ToIR_lowerReturnValues_spec__1_spec__1(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_IR_ToIR_lowerReturnValues_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__3___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__6(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_IR_ToIR_lowerCode_spec__4___redArg(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_IR_ToIR_lowerCode_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__1___redArg(size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_withGetFVarValue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_IR_ToIR_lowerCode___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 38, .m_data = "all local functions should be λ-lifted"};
static const lean_object* l_Lean_IR_ToIR_lowerCode___closed__1 = (const lean_object*)&l_Lean_IR_ToIR_lowerCode___closed__1_value;
static const lean_string_object l_Lean_IR_ToIR_lowerCode___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "Lean.IR.ToIR.lowerCode"};
static const lean_object* l_Lean_IR_ToIR_lowerCode___closed__0 = (const lean_object*)&l_Lean_IR_ToIR_lowerCode___closed__0_value;
static lean_once_cell_t l_Lean_IR_ToIR_lowerCode___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IR_ToIR_lowerCode___closed__2;
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerAlt(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__2(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerCode(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_mkErased___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_mkErased___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_withGetFVarValue___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerAlt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerCode___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_mkErased(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_mkErased___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__1(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__3(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_IR_ToIR_lowerCode_spec__4(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_IR_ToIR_lowerCode_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerDecl(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_IR_toIR_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_IR_toIR_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_IR_toIR___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_IR_toIR___closed__0 = (const lean_object*)&l_Lean_IR_toIR___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_IR_toIR(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_M_run___redArg(lean_object* v_x_11_, lean_object* v_a_12_, lean_object* v_a_13_){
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
lean_object* v_a_18_; lean_object* v___x_20_; uint8_t v_isShared_21_; uint8_t v_isSharedCheck_26_; 
v_a_18_ = lean_ctor_get(v___x_17_, 0);
v_isSharedCheck_26_ = !lean_is_exclusive(v___x_17_);
if (v_isSharedCheck_26_ == 0)
{
v___x_20_ = v___x_17_;
v_isShared_21_ = v_isSharedCheck_26_;
goto v_resetjp_19_;
}
else
{
lean_inc(v_a_18_);
lean_dec(v___x_17_);
v___x_20_ = lean_box(0);
v_isShared_21_ = v_isSharedCheck_26_;
goto v_resetjp_19_;
}
v_resetjp_19_:
{
lean_object* v___x_22_; lean_object* v___x_24_; 
v___x_22_ = lean_st_ref_get(v___x_16_);
lean_dec(v___x_16_);
lean_dec(v___x_22_);
if (v_isShared_21_ == 0)
{
v___x_24_ = v___x_20_;
goto v_reusejp_23_;
}
else
{
lean_object* v_reuseFailAlloc_25_; 
v_reuseFailAlloc_25_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_25_, 0, v_a_18_);
v___x_24_ = v_reuseFailAlloc_25_;
goto v_reusejp_23_;
}
v_reusejp_23_:
{
return v___x_24_;
}
}
}
else
{
lean_dec(v___x_16_);
return v___x_17_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_M_run___redArg___boxed(lean_object* v_x_27_, lean_object* v_a_28_, lean_object* v_a_29_, lean_object* v_a_30_){
_start:
{
lean_object* v_res_31_; 
v_res_31_ = l_Lean_IR_ToIR_M_run___redArg(v_x_27_, v_a_28_, v_a_29_);
lean_dec(v_a_29_);
lean_dec_ref(v_a_28_);
return v_res_31_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_M_run(lean_object* v_00_u03b1_32_, lean_object* v_x_33_, lean_object* v_a_34_, lean_object* v_a_35_){
_start:
{
lean_object* v___x_37_; 
v___x_37_ = l_Lean_IR_ToIR_M_run___redArg(v_x_33_, v_a_34_, v_a_35_);
return v___x_37_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_M_run___boxed(lean_object* v_00_u03b1_38_, lean_object* v_x_39_, lean_object* v_a_40_, lean_object* v_a_41_, lean_object* v_a_42_){
_start:
{
lean_object* v_res_43_; 
v_res_43_ = l_Lean_IR_ToIR_M_run(v_00_u03b1_38_, v_x_39_, v_a_40_, v_a_41_);
lean_dec(v_a_41_);
lean_dec_ref(v_a_40_);
return v_res_43_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0_spec__0_spec__1(lean_object* v_msg_44_){
_start:
{
lean_object* v___x_45_; lean_object* v___x_46_; 
v___x_45_ = l_Lean_IR_instInhabitedArg_default;
v___x_46_ = lean_panic_fn_borrowed(v___x_45_, v_msg_44_);
return v___x_46_;
}
}
static lean_object* _init_l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0_spec__0___closed__3(void){
_start:
{
lean_object* v___x_50_; lean_object* v___x_51_; lean_object* v___x_52_; lean_object* v___x_53_; lean_object* v___x_54_; lean_object* v___x_55_; 
v___x_50_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0_spec__0___closed__2));
v___x_51_ = lean_unsigned_to_nat(11u);
v___x_52_ = lean_unsigned_to_nat(163u);
v___x_53_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0_spec__0___closed__1));
v___x_54_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0_spec__0___closed__0));
v___x_55_ = l_mkPanicMessageWithDecl(v___x_54_, v___x_53_, v___x_52_, v___x_51_, v___x_50_);
return v___x_55_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0_spec__0(lean_object* v_a_56_, lean_object* v_x_57_){
_start:
{
if (!lean_is_scalar(v_x_57_))
{
lean_object* v_key_60_; lean_object* v_value_61_; lean_object* v_tail_62_; uint8_t v___x_63_; 
v_key_60_ = lean_ctor_get(v_x_57_, 0);
v_value_61_ = lean_ctor_get(v_x_57_, 1);
v_tail_62_ = lean_ctor_get(v_x_57_, 2);
v___x_63_ = l_Lean_instBEqFVarId_beq(v_key_60_, v_a_56_);
if (v___x_63_ == 0)
{
v_x_57_ = v_tail_62_;
goto _start;
}
else
{
lean_inc(v_value_61_);
return v_value_61_;
}
}
else
{
lean_object* v___x_58_; lean_object* v___x_59_; 
v___x_58_ = lean_obj_once(&l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0_spec__0___closed__3, &l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0_spec__0___closed__3_once, _init_l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0_spec__0___closed__3);
v___x_59_ = l_panic___at___00Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0_spec__0_spec__1(v___x_58_);
return v___x_59_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0_spec__0___boxed(lean_object* v_a_65_, lean_object* v_x_66_){
_start:
{
lean_object* v_res_67_; 
v_res_67_ = l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0_spec__0(v_a_65_, v_x_66_);
lean_dec(v_x_66_);
lean_dec(v_a_65_);
return v_res_67_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0(lean_object* v_m_68_, lean_object* v_a_69_){
_start:
{
lean_object* v_buckets_70_; lean_object* v___x_71_; uint64_t v___x_72_; uint64_t v___x_73_; uint64_t v___x_74_; uint64_t v_fold_75_; uint64_t v___x_76_; uint64_t v___x_77_; uint64_t v___x_78_; size_t v___x_79_; size_t v___x_80_; size_t v___x_81_; size_t v___x_82_; size_t v___x_83_; lean_object* v___x_84_; lean_object* v___x_85_; 
v_buckets_70_ = lean_ctor_get(v_m_68_, 1);
v___x_71_ = lean_array_get_size(v_buckets_70_);
v___x_72_ = l_Lean_instHashableFVarId_hash(v_a_69_);
v___x_73_ = 32ULL;
v___x_74_ = lean_uint64_shift_right(v___x_72_, v___x_73_);
v_fold_75_ = lean_uint64_xor(v___x_72_, v___x_74_);
v___x_76_ = 16ULL;
v___x_77_ = lean_uint64_shift_right(v_fold_75_, v___x_76_);
v___x_78_ = lean_uint64_xor(v_fold_75_, v___x_77_);
v___x_79_ = lean_uint64_to_usize(v___x_78_);
v___x_80_ = lean_usize_of_nat(v___x_71_);
v___x_81_ = ((size_t)1ULL);
v___x_82_ = lean_usize_sub(v___x_80_, v___x_81_);
v___x_83_ = lean_usize_land(v___x_79_, v___x_82_);
v___x_84_ = lean_array_uget_borrowed(v_buckets_70_, v___x_83_);
v___x_85_ = l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0_spec__0(v_a_69_, v___x_84_);
return v___x_85_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0___boxed(lean_object* v_m_86_, lean_object* v_a_87_){
_start:
{
lean_object* v_res_88_; 
v_res_88_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0(v_m_86_, v_a_87_);
lean_dec(v_a_87_);
lean_dec_ref(v_m_86_);
return v_res_88_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_getFVarValue___redArg(lean_object* v_fvarId_89_, lean_object* v_a_90_){
_start:
{
lean_object* v___x_92_; lean_object* v_vars_93_; lean_object* v___x_94_; lean_object* v___x_95_; 
v___x_92_ = lean_st_ref_get(v_a_90_);
v_vars_93_ = lean_ctor_get(v___x_92_, 1);
lean_inc_ref(v_vars_93_);
lean_dec(v___x_92_);
v___x_94_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0(v_vars_93_, v_fvarId_89_);
lean_dec_ref(v_vars_93_);
v___x_95_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_95_, 0, v___x_94_);
return v___x_95_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_getFVarValue___redArg___boxed(lean_object* v_fvarId_96_, lean_object* v_a_97_, lean_object* v_a_98_){
_start:
{
lean_object* v_res_99_; 
v_res_99_ = l_Lean_IR_ToIR_getFVarValue___redArg(v_fvarId_96_, v_a_97_);
lean_dec(v_a_97_);
lean_dec(v_fvarId_96_);
return v_res_99_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_getFVarValue(lean_object* v_fvarId_100_, lean_object* v_a_101_, lean_object* v_a_102_, lean_object* v_a_103_){
_start:
{
lean_object* v___x_105_; 
v___x_105_ = l_Lean_IR_ToIR_getFVarValue___redArg(v_fvarId_100_, v_a_101_);
return v___x_105_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_getFVarValue___boxed(lean_object* v_fvarId_106_, lean_object* v_a_107_, lean_object* v_a_108_, lean_object* v_a_109_, lean_object* v_a_110_){
_start:
{
lean_object* v_res_111_; 
v_res_111_ = l_Lean_IR_ToIR_getFVarValue(v_fvarId_106_, v_a_107_, v_a_108_, v_a_109_);
lean_dec(v_a_109_);
lean_dec_ref(v_a_108_);
lean_dec(v_a_107_);
lean_dec(v_fvarId_106_);
return v_res_111_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getJoinPointValue_spec__0_spec__0_spec__1(lean_object* v_msg_112_){
_start:
{
lean_object* v___x_113_; lean_object* v___x_114_; 
v___x_113_ = lean_unsigned_to_nat(0u);
v___x_114_ = lean_panic_fn_borrowed(v___x_113_, v_msg_112_);
return v___x_114_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getJoinPointValue_spec__0_spec__0(lean_object* v_a_115_, lean_object* v_x_116_){
_start:
{
if (!lean_is_scalar(v_x_116_))
{
lean_object* v_key_119_; lean_object* v_value_120_; lean_object* v_tail_121_; uint8_t v___x_122_; 
v_key_119_ = lean_ctor_get(v_x_116_, 0);
v_value_120_ = lean_ctor_get(v_x_116_, 1);
v_tail_121_ = lean_ctor_get(v_x_116_, 2);
v___x_122_ = l_Lean_instBEqFVarId_beq(v_key_119_, v_a_115_);
if (v___x_122_ == 0)
{
v_x_116_ = v_tail_121_;
goto _start;
}
else
{
lean_inc(v_value_120_);
return v_value_120_;
}
}
else
{
lean_object* v___x_117_; lean_object* v___x_118_; 
v___x_117_ = lean_obj_once(&l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0_spec__0___closed__3, &l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0_spec__0___closed__3_once, _init_l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0_spec__0___closed__3);
v___x_118_ = l_panic___at___00Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getJoinPointValue_spec__0_spec__0_spec__1(v___x_117_);
return v___x_118_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getJoinPointValue_spec__0_spec__0___boxed(lean_object* v_a_124_, lean_object* v_x_125_){
_start:
{
lean_object* v_res_126_; 
v_res_126_ = l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getJoinPointValue_spec__0_spec__0(v_a_124_, v_x_125_);
lean_dec(v_x_125_);
lean_dec(v_a_124_);
return v_res_126_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getJoinPointValue_spec__0(lean_object* v_m_127_, lean_object* v_a_128_){
_start:
{
lean_object* v_buckets_129_; lean_object* v___x_130_; uint64_t v___x_131_; uint64_t v___x_132_; uint64_t v___x_133_; uint64_t v_fold_134_; uint64_t v___x_135_; uint64_t v___x_136_; uint64_t v___x_137_; size_t v___x_138_; size_t v___x_139_; size_t v___x_140_; size_t v___x_141_; size_t v___x_142_; lean_object* v___x_143_; lean_object* v___x_144_; 
v_buckets_129_ = lean_ctor_get(v_m_127_, 1);
v___x_130_ = lean_array_get_size(v_buckets_129_);
v___x_131_ = l_Lean_instHashableFVarId_hash(v_a_128_);
v___x_132_ = 32ULL;
v___x_133_ = lean_uint64_shift_right(v___x_131_, v___x_132_);
v_fold_134_ = lean_uint64_xor(v___x_131_, v___x_133_);
v___x_135_ = 16ULL;
v___x_136_ = lean_uint64_shift_right(v_fold_134_, v___x_135_);
v___x_137_ = lean_uint64_xor(v_fold_134_, v___x_136_);
v___x_138_ = lean_uint64_to_usize(v___x_137_);
v___x_139_ = lean_usize_of_nat(v___x_130_);
v___x_140_ = ((size_t)1ULL);
v___x_141_ = lean_usize_sub(v___x_139_, v___x_140_);
v___x_142_ = lean_usize_land(v___x_138_, v___x_141_);
v___x_143_ = lean_array_uget_borrowed(v_buckets_129_, v___x_142_);
v___x_144_ = l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getJoinPointValue_spec__0_spec__0(v_a_128_, v___x_143_);
return v___x_144_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getJoinPointValue_spec__0___boxed(lean_object* v_m_145_, lean_object* v_a_146_){
_start:
{
lean_object* v_res_147_; 
v_res_147_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getJoinPointValue_spec__0(v_m_145_, v_a_146_);
lean_dec(v_a_146_);
lean_dec_ref(v_m_145_);
return v_res_147_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_getJoinPointValue___redArg(lean_object* v_fvarId_148_, lean_object* v_a_149_){
_start:
{
lean_object* v___x_151_; lean_object* v_joinPoints_152_; lean_object* v___x_153_; lean_object* v___x_154_; 
v___x_151_ = lean_st_ref_get(v_a_149_);
v_joinPoints_152_ = lean_ctor_get(v___x_151_, 2);
lean_inc_ref(v_joinPoints_152_);
lean_dec(v___x_151_);
v___x_153_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getJoinPointValue_spec__0(v_joinPoints_152_, v_fvarId_148_);
lean_dec_ref(v_joinPoints_152_);
v___x_154_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_154_, 0, v___x_153_);
return v___x_154_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_getJoinPointValue___redArg___boxed(lean_object* v_fvarId_155_, lean_object* v_a_156_, lean_object* v_a_157_){
_start:
{
lean_object* v_res_158_; 
v_res_158_ = l_Lean_IR_ToIR_getJoinPointValue___redArg(v_fvarId_155_, v_a_156_);
lean_dec(v_a_156_);
lean_dec(v_fvarId_155_);
return v_res_158_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_getJoinPointValue(lean_object* v_fvarId_159_, lean_object* v_a_160_, lean_object* v_a_161_, lean_object* v_a_162_){
_start:
{
lean_object* v___x_164_; 
v___x_164_ = l_Lean_IR_ToIR_getJoinPointValue___redArg(v_fvarId_159_, v_a_160_);
return v___x_164_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_getJoinPointValue___boxed(lean_object* v_fvarId_165_, lean_object* v_a_166_, lean_object* v_a_167_, lean_object* v_a_168_, lean_object* v_a_169_){
_start:
{
lean_object* v_res_170_; 
v_res_170_ = l_Lean_IR_ToIR_getJoinPointValue(v_fvarId_165_, v_a_166_, v_a_167_, v_a_168_);
lean_dec(v_a_168_);
lean_dec_ref(v_a_167_);
lean_dec(v_a_166_);
lean_dec(v_fvarId_165_);
return v_res_170_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_freshVar___redArg(lean_object* v_a_171_){
_start:
{
lean_object* v___x_173_; lean_object* v_resultLayout_x3f_174_; lean_object* v_vars_175_; lean_object* v_joinPoints_176_; lean_object* v_nextVarId_177_; lean_object* v_nextJpId_178_; lean_object* v___x_180_; uint8_t v_isShared_181_; uint8_t v_isSharedCheck_189_; 
v___x_173_ = lean_st_ref_take(v_a_171_);
v_resultLayout_x3f_174_ = lean_ctor_get(v___x_173_, 0);
v_vars_175_ = lean_ctor_get(v___x_173_, 1);
v_joinPoints_176_ = lean_ctor_get(v___x_173_, 2);
v_nextVarId_177_ = lean_ctor_get(v___x_173_, 3);
v_nextJpId_178_ = lean_ctor_get(v___x_173_, 4);
v_isSharedCheck_189_ = !lean_is_exclusive(v___x_173_);
if (v_isSharedCheck_189_ == 0)
{
v___x_180_ = v___x_173_;
v_isShared_181_ = v_isSharedCheck_189_;
goto v_resetjp_179_;
}
else
{
lean_inc(v_nextJpId_178_);
lean_inc(v_nextVarId_177_);
lean_inc(v_joinPoints_176_);
lean_inc(v_vars_175_);
lean_inc(v_resultLayout_x3f_174_);
lean_dec(v___x_173_);
v___x_180_ = lean_box(0);
v_isShared_181_ = v_isSharedCheck_189_;
goto v_resetjp_179_;
}
v_resetjp_179_:
{
lean_object* v___x_182_; lean_object* v___x_183_; lean_object* v___x_185_; 
v___x_182_ = lean_unsigned_to_nat(1u);
v___x_183_ = lean_nat_add(v_nextVarId_177_, v___x_182_);
if (v_isShared_181_ == 0)
{
lean_ctor_set(v___x_180_, 3, v___x_183_);
v___x_185_ = v___x_180_;
goto v_reusejp_184_;
}
else
{
lean_object* v_reuseFailAlloc_188_; 
v_reuseFailAlloc_188_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_188_, 0, v_resultLayout_x3f_174_);
lean_ctor_set(v_reuseFailAlloc_188_, 1, v_vars_175_);
lean_ctor_set(v_reuseFailAlloc_188_, 2, v_joinPoints_176_);
lean_ctor_set(v_reuseFailAlloc_188_, 3, v___x_183_);
lean_ctor_set(v_reuseFailAlloc_188_, 4, v_nextJpId_178_);
v___x_185_ = v_reuseFailAlloc_188_;
goto v_reusejp_184_;
}
v_reusejp_184_:
{
lean_object* v___x_186_; lean_object* v___x_187_; 
v___x_186_ = lean_st_ref_put(v_a_171_, v___x_185_);
v___x_187_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_187_, 0, v_nextVarId_177_);
return v___x_187_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_freshVar___redArg___boxed(lean_object* v_a_190_, lean_object* v_a_191_){
_start:
{
lean_object* v_res_192_; 
v_res_192_ = l_Lean_IR_ToIR_freshVar___redArg(v_a_190_);
lean_dec(v_a_190_);
return v_res_192_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_freshVar(lean_object* v_a_193_, lean_object* v_a_194_, lean_object* v_a_195_){
_start:
{
lean_object* v___x_197_; 
v___x_197_ = l_Lean_IR_ToIR_freshVar___redArg(v_a_193_);
return v___x_197_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_freshVar___boxed(lean_object* v_a_198_, lean_object* v_a_199_, lean_object* v_a_200_, lean_object* v_a_201_){
_start:
{
lean_object* v_res_202_; 
v_res_202_ = l_Lean_IR_ToIR_freshVar(v_a_198_, v_a_199_, v_a_200_);
lean_dec(v_a_200_);
lean_dec_ref(v_a_199_);
lean_dec(v_a_198_);
return v_res_202_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_freshJP___redArg(lean_object* v_a_203_){
_start:
{
lean_object* v___x_205_; lean_object* v_resultLayout_x3f_206_; lean_object* v_vars_207_; lean_object* v_joinPoints_208_; lean_object* v_nextVarId_209_; lean_object* v_nextJpId_210_; lean_object* v___x_212_; uint8_t v_isShared_213_; uint8_t v_isSharedCheck_221_; 
v___x_205_ = lean_st_ref_take(v_a_203_);
v_resultLayout_x3f_206_ = lean_ctor_get(v___x_205_, 0);
v_vars_207_ = lean_ctor_get(v___x_205_, 1);
v_joinPoints_208_ = lean_ctor_get(v___x_205_, 2);
v_nextVarId_209_ = lean_ctor_get(v___x_205_, 3);
v_nextJpId_210_ = lean_ctor_get(v___x_205_, 4);
v_isSharedCheck_221_ = !lean_is_exclusive(v___x_205_);
if (v_isSharedCheck_221_ == 0)
{
v___x_212_ = v___x_205_;
v_isShared_213_ = v_isSharedCheck_221_;
goto v_resetjp_211_;
}
else
{
lean_inc(v_nextJpId_210_);
lean_inc(v_nextVarId_209_);
lean_inc(v_joinPoints_208_);
lean_inc(v_vars_207_);
lean_inc(v_resultLayout_x3f_206_);
lean_dec(v___x_205_);
v___x_212_ = lean_box(0);
v_isShared_213_ = v_isSharedCheck_221_;
goto v_resetjp_211_;
}
v_resetjp_211_:
{
lean_object* v___x_214_; lean_object* v___x_215_; lean_object* v___x_217_; 
v___x_214_ = lean_unsigned_to_nat(1u);
v___x_215_ = lean_nat_add(v_nextJpId_210_, v___x_214_);
if (v_isShared_213_ == 0)
{
lean_ctor_set(v___x_212_, 4, v___x_215_);
v___x_217_ = v___x_212_;
goto v_reusejp_216_;
}
else
{
lean_object* v_reuseFailAlloc_220_; 
v_reuseFailAlloc_220_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_220_, 0, v_resultLayout_x3f_206_);
lean_ctor_set(v_reuseFailAlloc_220_, 1, v_vars_207_);
lean_ctor_set(v_reuseFailAlloc_220_, 2, v_joinPoints_208_);
lean_ctor_set(v_reuseFailAlloc_220_, 3, v_nextVarId_209_);
lean_ctor_set(v_reuseFailAlloc_220_, 4, v___x_215_);
v___x_217_ = v_reuseFailAlloc_220_;
goto v_reusejp_216_;
}
v_reusejp_216_:
{
lean_object* v___x_218_; lean_object* v___x_219_; 
v___x_218_ = lean_st_ref_put(v_a_203_, v___x_217_);
v___x_219_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_219_, 0, v_nextJpId_210_);
return v___x_219_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_freshJP___redArg___boxed(lean_object* v_a_222_, lean_object* v_a_223_){
_start:
{
lean_object* v_res_224_; 
v_res_224_ = l_Lean_IR_ToIR_freshJP___redArg(v_a_222_);
lean_dec(v_a_222_);
return v_res_224_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_freshJP(lean_object* v_a_225_, lean_object* v_a_226_, lean_object* v_a_227_){
_start:
{
lean_object* v___x_229_; 
v___x_229_ = l_Lean_IR_ToIR_freshJP___redArg(v_a_225_);
return v___x_229_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_freshJP___boxed(lean_object* v_a_230_, lean_object* v_a_231_, lean_object* v_a_232_, lean_object* v_a_233_){
_start:
{
lean_object* v_res_234_; 
v_res_234_ = l_Lean_IR_ToIR_freshJP(v_a_230_, v_a_231_, v_a_232_);
lean_dec(v_a_232_);
lean_dec_ref(v_a_231_);
lean_dec(v_a_230_);
return v_res_234_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__0___redArg(lean_object* v_a_235_, lean_object* v_x_236_){
_start:
{
if (!lean_is_scalar(v_x_236_))
{
lean_object* v_key_238_; lean_object* v_tail_239_; uint8_t v___x_240_; 
v_key_238_ = lean_ctor_get(v_x_236_, 0);
v_tail_239_ = lean_ctor_get(v_x_236_, 2);
v___x_240_ = l_Lean_instBEqFVarId_beq(v_key_238_, v_a_235_);
if (v___x_240_ == 0)
{
v_x_236_ = v_tail_239_;
goto _start;
}
else
{
return v___x_240_;
}
}
else
{
uint8_t v___x_237_; 
v___x_237_ = 0;
return v___x_237_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__0___redArg___boxed(lean_object* v_a_242_, lean_object* v_x_243_){
_start:
{
uint8_t v_res_244_; lean_object* v_r_245_; 
v_res_244_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__0___redArg(v_a_242_, v_x_243_);
lean_dec(v_x_243_);
lean_dec(v_a_242_);
v_r_245_ = lean_box(v_res_244_);
return v_r_245_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__1_spec__2_spec__3___redArg(lean_object* v_x_246_, lean_object* v_x_247_){
_start:
{
if (!lean_is_scalar(v_x_247_))
{
lean_object* v_key_248_; lean_object* v_value_249_; lean_object* v_tail_250_; lean_object* v___x_252_; uint8_t v_isShared_253_; uint8_t v_isSharedCheck_273_; 
v_key_248_ = lean_ctor_get(v_x_247_, 0);
v_value_249_ = lean_ctor_get(v_x_247_, 1);
v_tail_250_ = lean_ctor_get(v_x_247_, 2);
v_isSharedCheck_273_ = !lean_is_exclusive(v_x_247_);
if (v_isSharedCheck_273_ == 0)
{
v___x_252_ = v_x_247_;
v_isShared_253_ = v_isSharedCheck_273_;
goto v_resetjp_251_;
}
else
{
lean_inc(v_tail_250_);
lean_inc(v_value_249_);
lean_inc(v_key_248_);
lean_dec(v_x_247_);
v___x_252_ = lean_box(0);
v_isShared_253_ = v_isSharedCheck_273_;
goto v_resetjp_251_;
}
v_resetjp_251_:
{
lean_object* v___x_254_; uint64_t v___x_255_; uint64_t v___x_256_; uint64_t v___x_257_; uint64_t v_fold_258_; uint64_t v___x_259_; uint64_t v___x_260_; uint64_t v___x_261_; size_t v___x_262_; size_t v___x_263_; size_t v___x_264_; size_t v___x_265_; size_t v___x_266_; lean_object* v___x_267_; lean_object* v___x_269_; 
v___x_254_ = lean_array_get_size(v_x_246_);
v___x_255_ = l_Lean_instHashableFVarId_hash(v_key_248_);
v___x_256_ = 32ULL;
v___x_257_ = lean_uint64_shift_right(v___x_255_, v___x_256_);
v_fold_258_ = lean_uint64_xor(v___x_255_, v___x_257_);
v___x_259_ = 16ULL;
v___x_260_ = lean_uint64_shift_right(v_fold_258_, v___x_259_);
v___x_261_ = lean_uint64_xor(v_fold_258_, v___x_260_);
v___x_262_ = lean_uint64_to_usize(v___x_261_);
v___x_263_ = lean_usize_of_nat(v___x_254_);
v___x_264_ = ((size_t)1ULL);
v___x_265_ = lean_usize_sub(v___x_263_, v___x_264_);
v___x_266_ = lean_usize_land(v___x_262_, v___x_265_);
v___x_267_ = lean_array_uget_borrowed(v_x_246_, v___x_266_);
lean_inc(v___x_267_);
if (v_isShared_253_ == 0)
{
lean_ctor_set(v___x_252_, 2, v___x_267_);
v___x_269_ = v___x_252_;
goto v_reusejp_268_;
}
else
{
lean_object* v_reuseFailAlloc_272_; 
v_reuseFailAlloc_272_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_272_, 0, v_key_248_);
lean_ctor_set(v_reuseFailAlloc_272_, 1, v_value_249_);
lean_ctor_set(v_reuseFailAlloc_272_, 2, v___x_267_);
v___x_269_ = v_reuseFailAlloc_272_;
goto v_reusejp_268_;
}
v_reusejp_268_:
{
lean_object* v___x_270_; 
v___x_270_ = lean_array_uset(v_x_246_, v___x_266_, v___x_269_);
v_x_246_ = v___x_270_;
v_x_247_ = v_tail_250_;
goto _start;
}
}
}
else
{
return v_x_246_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__1_spec__2___redArg(lean_object* v_i_274_, lean_object* v_source_275_, lean_object* v_target_276_){
_start:
{
lean_object* v___x_277_; uint8_t v___x_278_; 
v___x_277_ = lean_array_get_size(v_source_275_);
v___x_278_ = lean_nat_dec_lt(v_i_274_, v___x_277_);
if (v___x_278_ == 0)
{
lean_dec_ref(v_source_275_);
lean_dec(v_i_274_);
return v_target_276_;
}
else
{
lean_object* v_xs_279_; lean_object* v_es_280_; lean_object* v___x_281_; lean_object* v_source_282_; lean_object* v_target_283_; lean_object* v___x_284_; lean_object* v___x_285_; 
v_xs_279_ = lean_ensure_exclusive_array(v_source_275_);
v_es_280_ = lean_array_fget_borrowed(v_xs_279_, v_i_274_);
v___x_281_ = lean_box(0);
v_source_282_ = lean_array_fset_exclusive_no_dec(v_xs_279_, v_i_274_, v___x_281_);
v_target_283_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__1_spec__2_spec__3___redArg(v_target_276_, v_es_280_);
v___x_284_ = lean_unsigned_to_nat(1u);
v___x_285_ = lean_nat_add(v_i_274_, v___x_284_);
lean_dec(v_i_274_);
v_i_274_ = v___x_285_;
v_source_275_ = v_source_282_;
v_target_276_ = v_target_283_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__1___redArg(lean_object* v_data_287_){
_start:
{
lean_object* v___x_288_; lean_object* v___x_289_; lean_object* v_nbuckets_290_; lean_object* v___x_291_; lean_object* v___x_292_; lean_object* v___x_293_; lean_object* v___x_294_; lean_object* v___x_295_; 
v___x_288_ = lean_array_get_size(v_data_287_);
v___x_289_ = lean_unsigned_to_nat(2u);
v_nbuckets_290_ = lean_nat_mul(v___x_288_, v___x_289_);
v___x_291_ = lean_unsigned_to_nat(0u);
v___x_292_ = lean_box(0);
v___x_293_ = lean_mk_array(v_nbuckets_290_, v___x_292_);
v___x_294_ = lean_array_propagate_mark(v_data_287_, v___x_293_);
v___x_295_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__1_spec__2___redArg(v___x_291_, v_data_287_, v___x_294_);
return v___x_295_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0___redArg(lean_object* v_m_296_, lean_object* v_a_297_, lean_object* v_b_298_){
_start:
{
lean_object* v_size_299_; lean_object* v_buckets_300_; lean_object* v___x_301_; uint64_t v___x_302_; uint64_t v___x_303_; uint64_t v___x_304_; uint64_t v_fold_305_; uint64_t v___x_306_; uint64_t v___x_307_; uint64_t v___x_308_; size_t v___x_309_; size_t v___x_310_; size_t v___x_311_; size_t v___x_312_; size_t v___x_313_; lean_object* v_bkt_314_; uint8_t v___x_315_; 
v_size_299_ = lean_ctor_get(v_m_296_, 0);
v_buckets_300_ = lean_ctor_get(v_m_296_, 1);
v___x_301_ = lean_array_get_size(v_buckets_300_);
v___x_302_ = l_Lean_instHashableFVarId_hash(v_a_297_);
v___x_303_ = 32ULL;
v___x_304_ = lean_uint64_shift_right(v___x_302_, v___x_303_);
v_fold_305_ = lean_uint64_xor(v___x_302_, v___x_304_);
v___x_306_ = 16ULL;
v___x_307_ = lean_uint64_shift_right(v_fold_305_, v___x_306_);
v___x_308_ = lean_uint64_xor(v_fold_305_, v___x_307_);
v___x_309_ = lean_uint64_to_usize(v___x_308_);
v___x_310_ = lean_usize_of_nat(v___x_301_);
v___x_311_ = ((size_t)1ULL);
v___x_312_ = lean_usize_sub(v___x_310_, v___x_311_);
v___x_313_ = lean_usize_land(v___x_309_, v___x_312_);
v_bkt_314_ = lean_array_uget_borrowed(v_buckets_300_, v___x_313_);
v___x_315_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__0___redArg(v_a_297_, v_bkt_314_);
if (v___x_315_ == 0)
{
lean_object* v___x_317_; uint8_t v_isShared_318_; uint8_t v_isSharedCheck_336_; 
lean_inc_ref(v_buckets_300_);
lean_inc(v_size_299_);
v_isSharedCheck_336_ = !lean_is_exclusive(v_m_296_);
if (v_isSharedCheck_336_ == 0)
{
lean_object* v_unused_337_; lean_object* v_unused_338_; 
v_unused_337_ = lean_ctor_get(v_m_296_, 1);
lean_dec(v_unused_337_);
v_unused_338_ = lean_ctor_get(v_m_296_, 0);
lean_dec(v_unused_338_);
v___x_317_ = v_m_296_;
v_isShared_318_ = v_isSharedCheck_336_;
goto v_resetjp_316_;
}
else
{
lean_dec(v_m_296_);
v___x_317_ = lean_box(0);
v_isShared_318_ = v_isSharedCheck_336_;
goto v_resetjp_316_;
}
v_resetjp_316_:
{
lean_object* v___x_319_; lean_object* v_size_x27_320_; lean_object* v___x_321_; lean_object* v_buckets_x27_322_; lean_object* v___x_323_; lean_object* v___x_324_; lean_object* v___x_325_; lean_object* v___x_326_; lean_object* v___x_327_; uint8_t v___x_328_; 
v___x_319_ = lean_unsigned_to_nat(1u);
v_size_x27_320_ = lean_nat_add(v_size_299_, v___x_319_);
lean_dec(v_size_299_);
lean_inc(v_bkt_314_);
v___x_321_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_321_, 0, v_a_297_);
lean_ctor_set(v___x_321_, 1, v_b_298_);
lean_ctor_set(v___x_321_, 2, v_bkt_314_);
v_buckets_x27_322_ = lean_array_uset(v_buckets_300_, v___x_313_, v___x_321_);
v___x_323_ = lean_unsigned_to_nat(4u);
v___x_324_ = lean_nat_mul(v_size_x27_320_, v___x_323_);
v___x_325_ = lean_unsigned_to_nat(3u);
v___x_326_ = lean_nat_div(v___x_324_, v___x_325_);
lean_dec(v___x_324_);
v___x_327_ = lean_array_get_size(v_buckets_x27_322_);
v___x_328_ = lean_nat_dec_le(v___x_326_, v___x_327_);
lean_dec(v___x_326_);
if (v___x_328_ == 0)
{
lean_object* v_val_329_; lean_object* v___x_331_; 
v_val_329_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__1___redArg(v_buckets_x27_322_);
if (v_isShared_318_ == 0)
{
lean_ctor_set(v___x_317_, 1, v_val_329_);
lean_ctor_set(v___x_317_, 0, v_size_x27_320_);
v___x_331_ = v___x_317_;
goto v_reusejp_330_;
}
else
{
lean_object* v_reuseFailAlloc_332_; 
v_reuseFailAlloc_332_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_332_, 0, v_size_x27_320_);
lean_ctor_set(v_reuseFailAlloc_332_, 1, v_val_329_);
v___x_331_ = v_reuseFailAlloc_332_;
goto v_reusejp_330_;
}
v_reusejp_330_:
{
return v___x_331_;
}
}
else
{
lean_object* v___x_334_; 
if (v_isShared_318_ == 0)
{
lean_ctor_set(v___x_317_, 1, v_buckets_x27_322_);
lean_ctor_set(v___x_317_, 0, v_size_x27_320_);
v___x_334_ = v___x_317_;
goto v_reusejp_333_;
}
else
{
lean_object* v_reuseFailAlloc_335_; 
v_reuseFailAlloc_335_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_335_, 0, v_size_x27_320_);
lean_ctor_set(v_reuseFailAlloc_335_, 1, v_buckets_x27_322_);
v___x_334_ = v_reuseFailAlloc_335_;
goto v_reusejp_333_;
}
v_reusejp_333_:
{
return v___x_334_;
}
}
}
}
else
{
lean_dec(v_b_298_);
lean_dec(v_a_297_);
return v_m_296_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_bindVar___redArg(lean_object* v_fvarId_339_, lean_object* v_a_340_){
_start:
{
lean_object* v___x_342_; lean_object* v_a_343_; lean_object* v___x_345_; uint8_t v_isShared_346_; uint8_t v_isSharedCheck_366_; 
v___x_342_ = l_Lean_IR_ToIR_freshVar___redArg(v_a_340_);
v_a_343_ = lean_ctor_get(v___x_342_, 0);
v_isSharedCheck_366_ = !lean_is_exclusive(v___x_342_);
if (v_isSharedCheck_366_ == 0)
{
v___x_345_ = v___x_342_;
v_isShared_346_ = v_isSharedCheck_366_;
goto v_resetjp_344_;
}
else
{
lean_inc(v_a_343_);
lean_dec(v___x_342_);
v___x_345_ = lean_box(0);
v_isShared_346_ = v_isSharedCheck_366_;
goto v_resetjp_344_;
}
v_resetjp_344_:
{
lean_object* v___x_347_; lean_object* v_resultLayout_x3f_348_; lean_object* v_vars_349_; lean_object* v_joinPoints_350_; lean_object* v_nextVarId_351_; lean_object* v_nextJpId_352_; lean_object* v___x_354_; uint8_t v_isShared_355_; uint8_t v_isSharedCheck_365_; 
v___x_347_ = lean_st_ref_take(v_a_340_);
v_resultLayout_x3f_348_ = lean_ctor_get(v___x_347_, 0);
v_vars_349_ = lean_ctor_get(v___x_347_, 1);
v_joinPoints_350_ = lean_ctor_get(v___x_347_, 2);
v_nextVarId_351_ = lean_ctor_get(v___x_347_, 3);
v_nextJpId_352_ = lean_ctor_get(v___x_347_, 4);
v_isSharedCheck_365_ = !lean_is_exclusive(v___x_347_);
if (v_isSharedCheck_365_ == 0)
{
v___x_354_ = v___x_347_;
v_isShared_355_ = v_isSharedCheck_365_;
goto v_resetjp_353_;
}
else
{
lean_inc(v_nextJpId_352_);
lean_inc(v_nextVarId_351_);
lean_inc(v_joinPoints_350_);
lean_inc(v_vars_349_);
lean_inc(v_resultLayout_x3f_348_);
lean_dec(v___x_347_);
v___x_354_ = lean_box(0);
v_isShared_355_ = v_isSharedCheck_365_;
goto v_resetjp_353_;
}
v_resetjp_353_:
{
lean_object* v___x_356_; lean_object* v___x_357_; lean_object* v___x_359_; 
lean_inc(v_a_343_);
v___x_356_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_356_, 0, v_a_343_);
v___x_357_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0___redArg(v_vars_349_, v_fvarId_339_, v___x_356_);
if (v_isShared_355_ == 0)
{
lean_ctor_set(v___x_354_, 1, v___x_357_);
v___x_359_ = v___x_354_;
goto v_reusejp_358_;
}
else
{
lean_object* v_reuseFailAlloc_364_; 
v_reuseFailAlloc_364_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_364_, 0, v_resultLayout_x3f_348_);
lean_ctor_set(v_reuseFailAlloc_364_, 1, v___x_357_);
lean_ctor_set(v_reuseFailAlloc_364_, 2, v_joinPoints_350_);
lean_ctor_set(v_reuseFailAlloc_364_, 3, v_nextVarId_351_);
lean_ctor_set(v_reuseFailAlloc_364_, 4, v_nextJpId_352_);
v___x_359_ = v_reuseFailAlloc_364_;
goto v_reusejp_358_;
}
v_reusejp_358_:
{
lean_object* v___x_360_; lean_object* v___x_362_; 
v___x_360_ = lean_st_ref_put(v_a_340_, v___x_359_);
if (v_isShared_346_ == 0)
{
v___x_362_ = v___x_345_;
goto v_reusejp_361_;
}
else
{
lean_object* v_reuseFailAlloc_363_; 
v_reuseFailAlloc_363_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_363_, 0, v_a_343_);
v___x_362_ = v_reuseFailAlloc_363_;
goto v_reusejp_361_;
}
v_reusejp_361_:
{
return v___x_362_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_bindVar___redArg___boxed(lean_object* v_fvarId_367_, lean_object* v_a_368_, lean_object* v_a_369_){
_start:
{
lean_object* v_res_370_; 
v_res_370_ = l_Lean_IR_ToIR_bindVar___redArg(v_fvarId_367_, v_a_368_);
lean_dec(v_a_368_);
return v_res_370_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_bindVar(lean_object* v_fvarId_371_, lean_object* v_a_372_, lean_object* v_a_373_, lean_object* v_a_374_){
_start:
{
lean_object* v___x_376_; 
v___x_376_ = l_Lean_IR_ToIR_bindVar___redArg(v_fvarId_371_, v_a_372_);
return v___x_376_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_bindVar___boxed(lean_object* v_fvarId_377_, lean_object* v_a_378_, lean_object* v_a_379_, lean_object* v_a_380_, lean_object* v_a_381_){
_start:
{
lean_object* v_res_382_; 
v_res_382_ = l_Lean_IR_ToIR_bindVar(v_fvarId_377_, v_a_378_, v_a_379_, v_a_380_);
lean_dec(v_a_380_);
lean_dec_ref(v_a_379_);
lean_dec(v_a_378_);
return v_res_382_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0(lean_object* v_00_u03b2_383_, lean_object* v_m_384_, lean_object* v_a_385_, lean_object* v_b_386_){
_start:
{
lean_object* v___x_387_; 
v___x_387_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0___redArg(v_m_384_, v_a_385_, v_b_386_);
return v___x_387_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__0(lean_object* v_00_u03b2_388_, lean_object* v_a_389_, lean_object* v_x_390_){
_start:
{
uint8_t v___x_391_; 
v___x_391_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__0___redArg(v_a_389_, v_x_390_);
return v___x_391_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__0___boxed(lean_object* v_00_u03b2_392_, lean_object* v_a_393_, lean_object* v_x_394_){
_start:
{
uint8_t v_res_395_; lean_object* v_r_396_; 
v_res_395_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__0(v_00_u03b2_392_, v_a_393_, v_x_394_);
lean_dec(v_x_394_);
lean_dec(v_a_393_);
v_r_396_ = lean_box(v_res_395_);
return v_r_396_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__1(lean_object* v_00_u03b2_397_, lean_object* v_data_398_){
_start:
{
lean_object* v___x_399_; 
v___x_399_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__1___redArg(v_data_398_);
return v___x_399_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_400_, lean_object* v_i_401_, lean_object* v_source_402_, lean_object* v_target_403_){
_start:
{
lean_object* v___x_404_; 
v___x_404_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__1_spec__2___redArg(v_i_401_, v_source_402_, v_target_403_);
return v___x_404_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_405_, lean_object* v_x_406_, lean_object* v_x_407_){
_start:
{
lean_object* v___x_408_; 
v___x_408_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__1_spec__2_spec__3___redArg(v_x_406_, v_x_407_);
return v___x_408_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_bindJoinPoint___redArg(lean_object* v_fvarId_409_, lean_object* v_a_410_){
_start:
{
lean_object* v___x_412_; lean_object* v_a_413_; lean_object* v___x_415_; uint8_t v_isShared_416_; uint8_t v_isSharedCheck_435_; 
v___x_412_ = l_Lean_IR_ToIR_freshJP___redArg(v_a_410_);
v_a_413_ = lean_ctor_get(v___x_412_, 0);
v_isSharedCheck_435_ = !lean_is_exclusive(v___x_412_);
if (v_isSharedCheck_435_ == 0)
{
v___x_415_ = v___x_412_;
v_isShared_416_ = v_isSharedCheck_435_;
goto v_resetjp_414_;
}
else
{
lean_inc(v_a_413_);
lean_dec(v___x_412_);
v___x_415_ = lean_box(0);
v_isShared_416_ = v_isSharedCheck_435_;
goto v_resetjp_414_;
}
v_resetjp_414_:
{
lean_object* v___x_417_; lean_object* v_resultLayout_x3f_418_; lean_object* v_vars_419_; lean_object* v_joinPoints_420_; lean_object* v_nextVarId_421_; lean_object* v_nextJpId_422_; lean_object* v___x_424_; uint8_t v_isShared_425_; uint8_t v_isSharedCheck_434_; 
v___x_417_ = lean_st_ref_take(v_a_410_);
v_resultLayout_x3f_418_ = lean_ctor_get(v___x_417_, 0);
v_vars_419_ = lean_ctor_get(v___x_417_, 1);
v_joinPoints_420_ = lean_ctor_get(v___x_417_, 2);
v_nextVarId_421_ = lean_ctor_get(v___x_417_, 3);
v_nextJpId_422_ = lean_ctor_get(v___x_417_, 4);
v_isSharedCheck_434_ = !lean_is_exclusive(v___x_417_);
if (v_isSharedCheck_434_ == 0)
{
v___x_424_ = v___x_417_;
v_isShared_425_ = v_isSharedCheck_434_;
goto v_resetjp_423_;
}
else
{
lean_inc(v_nextJpId_422_);
lean_inc(v_nextVarId_421_);
lean_inc(v_joinPoints_420_);
lean_inc(v_vars_419_);
lean_inc(v_resultLayout_x3f_418_);
lean_dec(v___x_417_);
v___x_424_ = lean_box(0);
v_isShared_425_ = v_isSharedCheck_434_;
goto v_resetjp_423_;
}
v_resetjp_423_:
{
lean_object* v___x_426_; lean_object* v___x_428_; 
lean_inc(v_a_413_);
v___x_426_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0___redArg(v_joinPoints_420_, v_fvarId_409_, v_a_413_);
if (v_isShared_425_ == 0)
{
lean_ctor_set(v___x_424_, 2, v___x_426_);
v___x_428_ = v___x_424_;
goto v_reusejp_427_;
}
else
{
lean_object* v_reuseFailAlloc_433_; 
v_reuseFailAlloc_433_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_433_, 0, v_resultLayout_x3f_418_);
lean_ctor_set(v_reuseFailAlloc_433_, 1, v_vars_419_);
lean_ctor_set(v_reuseFailAlloc_433_, 2, v___x_426_);
lean_ctor_set(v_reuseFailAlloc_433_, 3, v_nextVarId_421_);
lean_ctor_set(v_reuseFailAlloc_433_, 4, v_nextJpId_422_);
v___x_428_ = v_reuseFailAlloc_433_;
goto v_reusejp_427_;
}
v_reusejp_427_:
{
lean_object* v___x_429_; lean_object* v___x_431_; 
v___x_429_ = lean_st_ref_put(v_a_410_, v___x_428_);
if (v_isShared_416_ == 0)
{
v___x_431_ = v___x_415_;
goto v_reusejp_430_;
}
else
{
lean_object* v_reuseFailAlloc_432_; 
v_reuseFailAlloc_432_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_432_, 0, v_a_413_);
v___x_431_ = v_reuseFailAlloc_432_;
goto v_reusejp_430_;
}
v_reusejp_430_:
{
return v___x_431_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_bindJoinPoint___redArg___boxed(lean_object* v_fvarId_436_, lean_object* v_a_437_, lean_object* v_a_438_){
_start:
{
lean_object* v_res_439_; 
v_res_439_ = l_Lean_IR_ToIR_bindJoinPoint___redArg(v_fvarId_436_, v_a_437_);
lean_dec(v_a_437_);
return v_res_439_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_bindJoinPoint(lean_object* v_fvarId_440_, lean_object* v_a_441_, lean_object* v_a_442_, lean_object* v_a_443_){
_start:
{
lean_object* v___x_445_; 
v___x_445_ = l_Lean_IR_ToIR_bindJoinPoint___redArg(v_fvarId_440_, v_a_441_);
return v___x_445_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_bindJoinPoint___boxed(lean_object* v_fvarId_446_, lean_object* v_a_447_, lean_object* v_a_448_, lean_object* v_a_449_, lean_object* v_a_450_){
_start:
{
lean_object* v_res_451_; 
v_res_451_ = l_Lean_IR_ToIR_bindJoinPoint(v_fvarId_446_, v_a_447_, v_a_448_, v_a_449_);
lean_dec(v_a_449_);
lean_dec_ref(v_a_448_);
lean_dec(v_a_447_);
return v_res_451_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_bindErased___redArg(lean_object* v_fvarId_452_, lean_object* v_a_453_){
_start:
{
lean_object* v___x_455_; lean_object* v_resultLayout_x3f_456_; lean_object* v_vars_457_; lean_object* v_joinPoints_458_; lean_object* v_nextVarId_459_; lean_object* v_nextJpId_460_; lean_object* v___x_462_; uint8_t v_isShared_463_; uint8_t v_isSharedCheck_472_; 
v___x_455_ = lean_st_ref_take(v_a_453_);
v_resultLayout_x3f_456_ = lean_ctor_get(v___x_455_, 0);
v_vars_457_ = lean_ctor_get(v___x_455_, 1);
v_joinPoints_458_ = lean_ctor_get(v___x_455_, 2);
v_nextVarId_459_ = lean_ctor_get(v___x_455_, 3);
v_nextJpId_460_ = lean_ctor_get(v___x_455_, 4);
v_isSharedCheck_472_ = !lean_is_exclusive(v___x_455_);
if (v_isSharedCheck_472_ == 0)
{
v___x_462_ = v___x_455_;
v_isShared_463_ = v_isSharedCheck_472_;
goto v_resetjp_461_;
}
else
{
lean_inc(v_nextJpId_460_);
lean_inc(v_nextVarId_459_);
lean_inc(v_joinPoints_458_);
lean_inc(v_vars_457_);
lean_inc(v_resultLayout_x3f_456_);
lean_dec(v___x_455_);
v___x_462_ = lean_box(0);
v_isShared_463_ = v_isSharedCheck_472_;
goto v_resetjp_461_;
}
v_resetjp_461_:
{
lean_object* v___x_464_; lean_object* v___x_465_; lean_object* v___x_466_; lean_object* v___x_468_; 
v___x_464_ = lean_box(0);
v___x_465_ = lean_box(1);
v___x_466_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0___redArg(v_vars_457_, v_fvarId_452_, v___x_465_);
if (v_isShared_463_ == 0)
{
lean_ctor_set(v___x_462_, 1, v___x_466_);
v___x_468_ = v___x_462_;
goto v_reusejp_467_;
}
else
{
lean_object* v_reuseFailAlloc_471_; 
v_reuseFailAlloc_471_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_471_, 0, v_resultLayout_x3f_456_);
lean_ctor_set(v_reuseFailAlloc_471_, 1, v___x_466_);
lean_ctor_set(v_reuseFailAlloc_471_, 2, v_joinPoints_458_);
lean_ctor_set(v_reuseFailAlloc_471_, 3, v_nextVarId_459_);
lean_ctor_set(v_reuseFailAlloc_471_, 4, v_nextJpId_460_);
v___x_468_ = v_reuseFailAlloc_471_;
goto v_reusejp_467_;
}
v_reusejp_467_:
{
lean_object* v___x_469_; lean_object* v___x_470_; 
v___x_469_ = lean_st_ref_put(v_a_453_, v___x_468_);
v___x_470_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_470_, 0, v___x_464_);
return v___x_470_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_bindErased___redArg___boxed(lean_object* v_fvarId_473_, lean_object* v_a_474_, lean_object* v_a_475_){
_start:
{
lean_object* v_res_476_; 
v_res_476_ = l_Lean_IR_ToIR_bindErased___redArg(v_fvarId_473_, v_a_474_);
lean_dec(v_a_474_);
return v_res_476_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_bindErased(lean_object* v_fvarId_477_, lean_object* v_a_478_, lean_object* v_a_479_, lean_object* v_a_480_){
_start:
{
lean_object* v___x_482_; 
v___x_482_ = l_Lean_IR_ToIR_bindErased___redArg(v_fvarId_477_, v_a_478_);
return v___x_482_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_bindErased___boxed(lean_object* v_fvarId_483_, lean_object* v_a_484_, lean_object* v_a_485_, lean_object* v_a_486_, lean_object* v_a_487_){
_start:
{
lean_object* v_res_488_; 
v_res_488_ = l_Lean_IR_ToIR_bindErased(v_fvarId_483_, v_a_484_, v_a_485_, v_a_486_);
lean_dec(v_a_486_);
lean_dec_ref(v_a_485_);
lean_dec(v_a_484_);
return v_res_488_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_addDecl___redArg___lam__0(lean_object* v_addEntryFn_489_, lean_object* v_d_490_, lean_object* v_s_491_){
_start:
{
lean_object* v_importedEntries_492_; lean_object* v_state_493_; lean_object* v___x_495_; uint8_t v_isShared_496_; uint8_t v_isSharedCheck_501_; 
v_importedEntries_492_ = lean_ctor_get(v_s_491_, 0);
v_state_493_ = lean_ctor_get(v_s_491_, 1);
v_isSharedCheck_501_ = !lean_is_exclusive(v_s_491_);
if (v_isSharedCheck_501_ == 0)
{
v___x_495_ = v_s_491_;
v_isShared_496_ = v_isSharedCheck_501_;
goto v_resetjp_494_;
}
else
{
lean_inc(v_state_493_);
lean_inc(v_importedEntries_492_);
lean_dec(v_s_491_);
v___x_495_ = lean_box(0);
v_isShared_496_ = v_isSharedCheck_501_;
goto v_resetjp_494_;
}
v_resetjp_494_:
{
lean_object* v_state_497_; lean_object* v___x_499_; 
v_state_497_ = lean_apply_2(v_addEntryFn_489_, v_state_493_, v_d_490_);
if (v_isShared_496_ == 0)
{
lean_ctor_set(v___x_495_, 1, v_state_497_);
v___x_499_ = v___x_495_;
goto v_reusejp_498_;
}
else
{
lean_object* v_reuseFailAlloc_500_; 
v_reuseFailAlloc_500_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_500_, 0, v_importedEntries_492_);
lean_ctor_set(v_reuseFailAlloc_500_, 1, v_state_497_);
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
static lean_object* _init_l_Lean_IR_ToIR_addDecl___redArg___closed__0(void){
_start:
{
lean_object* v___x_502_; 
v___x_502_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_502_;
}
}
static lean_object* _init_l_Lean_IR_ToIR_addDecl___redArg___closed__1(void){
_start:
{
lean_object* v___x_503_; lean_object* v___x_504_; 
v___x_503_ = lean_obj_once(&l_Lean_IR_ToIR_addDecl___redArg___closed__0, &l_Lean_IR_ToIR_addDecl___redArg___closed__0_once, _init_l_Lean_IR_ToIR_addDecl___redArg___closed__0);
v___x_504_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_504_, 0, v___x_503_);
return v___x_504_;
}
}
static lean_object* _init_l_Lean_IR_ToIR_addDecl___redArg___closed__2(void){
_start:
{
lean_object* v___x_505_; lean_object* v___x_506_; 
v___x_505_ = lean_obj_once(&l_Lean_IR_ToIR_addDecl___redArg___closed__1, &l_Lean_IR_ToIR_addDecl___redArg___closed__1_once, _init_l_Lean_IR_ToIR_addDecl___redArg___closed__1);
v___x_506_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_506_, 0, v___x_505_);
lean_ctor_set(v___x_506_, 1, v___x_505_);
return v___x_506_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_addDecl___redArg(lean_object* v_d_507_, lean_object* v_a_508_){
_start:
{
lean_object* v___x_510_; lean_object* v_env_511_; lean_object* v_nextMacroScope_512_; lean_object* v_ngen_513_; lean_object* v_auxDeclNGen_514_; lean_object* v_traceState_515_; lean_object* v_recordedDeps_516_; lean_object* v_messages_517_; lean_object* v_infoState_518_; lean_object* v_snapshotTasks_519_; lean_object* v___x_521_; uint8_t v_isShared_522_; uint8_t v_isSharedCheck_543_; 
v___x_510_ = lean_st_ref_take(v_a_508_);
v_env_511_ = lean_ctor_get(v___x_510_, 0);
v_nextMacroScope_512_ = lean_ctor_get(v___x_510_, 1);
v_ngen_513_ = lean_ctor_get(v___x_510_, 2);
v_auxDeclNGen_514_ = lean_ctor_get(v___x_510_, 3);
v_traceState_515_ = lean_ctor_get(v___x_510_, 4);
v_recordedDeps_516_ = lean_ctor_get(v___x_510_, 6);
v_messages_517_ = lean_ctor_get(v___x_510_, 7);
v_infoState_518_ = lean_ctor_get(v___x_510_, 8);
v_snapshotTasks_519_ = lean_ctor_get(v___x_510_, 9);
v_isSharedCheck_543_ = !lean_is_exclusive(v___x_510_);
if (v_isSharedCheck_543_ == 0)
{
lean_object* v_unused_544_; 
v_unused_544_ = lean_ctor_get(v___x_510_, 5);
lean_dec(v_unused_544_);
v___x_521_ = v___x_510_;
v_isShared_522_ = v_isSharedCheck_543_;
goto v_resetjp_520_;
}
else
{
lean_inc(v_snapshotTasks_519_);
lean_inc(v_infoState_518_);
lean_inc(v_messages_517_);
lean_inc(v_recordedDeps_516_);
lean_inc(v_traceState_515_);
lean_inc(v_auxDeclNGen_514_);
lean_inc(v_ngen_513_);
lean_inc(v_nextMacroScope_512_);
lean_inc(v_env_511_);
lean_dec(v___x_510_);
v___x_521_ = lean_box(0);
v_isShared_522_ = v_isSharedCheck_543_;
goto v_resetjp_520_;
}
v_resetjp_520_:
{
lean_object* v___x_523_; lean_object* v_toEnvExtension_524_; lean_object* v_addEntryFn_525_; lean_object* v_asyncMode_526_; uint8_t v_logWrites_527_; lean_object* v___x_528_; lean_object* v___y_530_; lean_object* v___f_537_; lean_object* v___x_538_; uint8_t v___x_539_; 
v___x_523_ = l_Lean_IR_declMapExt;
v_toEnvExtension_524_ = lean_ctor_get(v___x_523_, 0);
v_addEntryFn_525_ = lean_ctor_get(v___x_523_, 3);
v_asyncMode_526_ = lean_ctor_get(v_toEnvExtension_524_, 2);
v_logWrites_527_ = lean_ctor_get_uint8(v_toEnvExtension_524_, sizeof(void*)*6);
v___x_528_ = lean_box(0);
lean_inc(v_addEntryFn_525_);
v___f_537_ = lean_alloc_closure((void*)(l_Lean_IR_ToIR_addDecl___redArg___lam__0), 3, 2);
lean_closure_set(v___f_537_, 0, v_addEntryFn_525_);
lean_closure_set(v___f_537_, 1, v_d_507_);
v___x_538_ = lean_box(0);
v___x_539_ = 1;
if (v_logWrites_527_ == 0)
{
lean_object* v___x_540_; 
lean_inc_ref(v_toEnvExtension_524_);
v___x_540_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_524_, v_env_511_, v___f_537_, v_asyncMode_526_, v___x_538_, v___x_539_);
v___y_530_ = v___x_540_;
goto v___jp_529_;
}
else
{
lean_object* v___x_541_; lean_object* v___x_542_; 
lean_inc_ref_n(v_toEnvExtension_524_, 2);
v___x_541_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_524_, v_env_511_);
lean_dec_ref(v_env_511_);
v___x_542_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_524_, v___x_541_, v___f_537_, v_asyncMode_526_, v___x_538_, v___x_539_);
v___y_530_ = v___x_542_;
goto v___jp_529_;
}
v___jp_529_:
{
lean_object* v___x_531_; lean_object* v___x_533_; 
v___x_531_ = lean_obj_once(&l_Lean_IR_ToIR_addDecl___redArg___closed__2, &l_Lean_IR_ToIR_addDecl___redArg___closed__2_once, _init_l_Lean_IR_ToIR_addDecl___redArg___closed__2);
if (v_isShared_522_ == 0)
{
lean_ctor_set(v___x_521_, 5, v___x_531_);
lean_ctor_set(v___x_521_, 0, v___y_530_);
v___x_533_ = v___x_521_;
goto v_reusejp_532_;
}
else
{
lean_object* v_reuseFailAlloc_536_; 
v_reuseFailAlloc_536_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_536_, 0, v___y_530_);
lean_ctor_set(v_reuseFailAlloc_536_, 1, v_nextMacroScope_512_);
lean_ctor_set(v_reuseFailAlloc_536_, 2, v_ngen_513_);
lean_ctor_set(v_reuseFailAlloc_536_, 3, v_auxDeclNGen_514_);
lean_ctor_set(v_reuseFailAlloc_536_, 4, v_traceState_515_);
lean_ctor_set(v_reuseFailAlloc_536_, 5, v___x_531_);
lean_ctor_set(v_reuseFailAlloc_536_, 6, v_recordedDeps_516_);
lean_ctor_set(v_reuseFailAlloc_536_, 7, v_messages_517_);
lean_ctor_set(v_reuseFailAlloc_536_, 8, v_infoState_518_);
lean_ctor_set(v_reuseFailAlloc_536_, 9, v_snapshotTasks_519_);
v___x_533_ = v_reuseFailAlloc_536_;
goto v_reusejp_532_;
}
v_reusejp_532_:
{
lean_object* v___x_534_; lean_object* v___x_535_; 
v___x_534_ = lean_st_ref_put(v_a_508_, v___x_533_);
v___x_535_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_535_, 0, v___x_528_);
return v___x_535_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_addDecl___redArg___boxed(lean_object* v_d_545_, lean_object* v_a_546_, lean_object* v_a_547_){
_start:
{
lean_object* v_res_548_; 
v_res_548_ = l_Lean_IR_ToIR_addDecl___redArg(v_d_545_, v_a_546_);
lean_dec(v_a_546_);
return v_res_548_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_addDecl(lean_object* v_d_549_, lean_object* v_a_550_, lean_object* v_a_551_, lean_object* v_a_552_){
_start:
{
lean_object* v___x_554_; 
v___x_554_ = l_Lean_IR_ToIR_addDecl___redArg(v_d_549_, v_a_552_);
return v___x_554_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_addDecl___boxed(lean_object* v_d_555_, lean_object* v_a_556_, lean_object* v_a_557_, lean_object* v_a_558_, lean_object* v_a_559_){
_start:
{
lean_object* v_res_560_; 
v_res_560_ = l_Lean_IR_ToIR_addDecl(v_d_555_, v_a_556_, v_a_557_, v_a_558_);
lean_dec(v_a_558_);
lean_dec_ref(v_a_557_);
lean_dec(v_a_556_);
return v_res_560_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_getDeclModule___redArg(lean_object* v_fn_561_, lean_object* v_a_562_){
_start:
{
lean_object* v___x_564_; lean_object* v___x_565_; lean_object* v_env_566_; lean_object* v___x_567_; 
v___x_564_ = lean_box(0);
v___x_565_ = lean_st_ref_get(v_a_562_);
v_env_566_ = lean_ctor_get(v___x_565_, 0);
lean_inc_ref(v_env_566_);
lean_dec(v___x_565_);
v___x_567_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_566_, v_fn_561_);
if (!lean_is_scalar(v___x_567_))
{
lean_object* v_val_570_; lean_object* v___x_572_; uint8_t v_isShared_573_; uint8_t v_isSharedCheck_580_; 
v_val_570_ = lean_ctor_get(v___x_567_, 0);
v_isSharedCheck_580_ = !lean_is_exclusive(v___x_567_);
if (v_isSharedCheck_580_ == 0)
{
v___x_572_ = v___x_567_;
v_isShared_573_ = v_isSharedCheck_580_;
goto v_resetjp_571_;
}
else
{
lean_inc(v_val_570_);
lean_dec(v___x_567_);
v___x_572_ = lean_box(0);
v_isShared_573_ = v_isSharedCheck_580_;
goto v_resetjp_571_;
}
v_resetjp_571_:
{
lean_object* v___x_574_; lean_object* v_moduleNames_575_; lean_object* v___x_576_; lean_object* v___x_578_; 
v___x_574_ = l_Lean_Environment_header(v_env_566_);
lean_dec_ref(v_env_566_);
v_moduleNames_575_ = lean_ctor_get(v___x_574_, 4);
lean_inc_ref(v_moduleNames_575_);
lean_dec_ref(v___x_574_);
v___x_576_ = lean_array_get(v___x_564_, v_moduleNames_575_, v_val_570_);
lean_dec(v_val_570_);
lean_dec_ref(v_moduleNames_575_);
if (v_isShared_573_ == 0)
{
lean_ctor_set_tag(v___x_572_, 0);
lean_ctor_set(v___x_572_, 0, v___x_576_);
v___x_578_ = v___x_572_;
goto v_reusejp_577_;
}
else
{
lean_object* v_reuseFailAlloc_579_; 
v_reuseFailAlloc_579_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_579_, 0, v___x_576_);
v___x_578_ = v_reuseFailAlloc_579_;
goto v_reusejp_577_;
}
v_reusejp_577_:
{
return v___x_578_;
}
}
}
else
{
lean_object* v___x_568_; lean_object* v___x_569_; 
v___x_568_ = l_Lean_Environment_mainModule(v_env_566_);
lean_dec_ref(v_env_566_);
v___x_569_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_569_, 0, v___x_568_);
return v___x_569_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_getDeclModule___redArg___boxed(lean_object* v_fn_581_, lean_object* v_a_582_, lean_object* v_a_583_){
_start:
{
lean_object* v_res_584_; 
v_res_584_ = l_Lean_IR_ToIR_getDeclModule___redArg(v_fn_581_, v_a_582_);
lean_dec(v_a_582_);
lean_dec(v_fn_581_);
return v_res_584_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_getDeclModule(lean_object* v_fn_585_, lean_object* v_a_586_, lean_object* v_a_587_, lean_object* v_a_588_){
_start:
{
lean_object* v___x_590_; 
v___x_590_ = l_Lean_IR_ToIR_getDeclModule___redArg(v_fn_585_, v_a_588_);
return v___x_590_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_getDeclModule___boxed(lean_object* v_fn_591_, lean_object* v_a_592_, lean_object* v_a_593_, lean_object* v_a_594_, lean_object* v_a_595_){
_start:
{
lean_object* v_res_596_; 
v_res_596_ = l_Lean_IR_ToIR_getDeclModule(v_fn_591_, v_a_592_, v_a_593_, v_a_594_);
lean_dec(v_a_594_);
lean_dec_ref(v_a_593_);
lean_dec(v_a_592_);
lean_dec(v_fn_591_);
return v_res_596_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLitValue(lean_object* v_v_597_){
_start:
{
switch(lean_ptr_tag(v_v_597_))
{
case 0:
{
lean_object* v_val_598_; lean_object* v___x_600_; uint8_t v_isShared_601_; uint8_t v_isSharedCheck_612_; 
v_val_598_ = lean_ctor_get(v_v_597_, 0);
v_isSharedCheck_612_ = !lean_is_exclusive(v_v_597_);
if (v_isSharedCheck_612_ == 0)
{
v___x_600_ = v_v_597_;
v_isShared_601_ = v_isSharedCheck_612_;
goto v_resetjp_599_;
}
else
{
lean_inc(v_val_598_);
lean_dec(v_v_597_);
v___x_600_ = lean_box(0);
v_isShared_601_ = v_isSharedCheck_612_;
goto v_resetjp_599_;
}
v_resetjp_599_:
{
lean_object* v___y_603_; lean_object* v___x_608_; uint8_t v___x_609_; 
v___x_608_ = lean_uint64_to_nat(4294967296ULL);
v___x_609_ = lean_nat_dec_lt(v_val_598_, v___x_608_);
lean_dec(v___x_608_);
if (v___x_609_ == 0)
{
lean_object* v___x_610_; 
v___x_610_ = lean_box(8);
v___y_603_ = v___x_610_;
goto v___jp_602_;
}
else
{
lean_object* v___x_611_; 
v___x_611_ = lean_box(12);
v___y_603_ = v___x_611_;
goto v___jp_602_;
}
v___jp_602_:
{
lean_object* v___x_605_; 
if (v_isShared_601_ == 0)
{
v___x_605_ = v___x_600_;
goto v_reusejp_604_;
}
else
{
lean_object* v_reuseFailAlloc_607_; 
v_reuseFailAlloc_607_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_607_, 0, v_val_598_);
v___x_605_ = v_reuseFailAlloc_607_;
goto v_reusejp_604_;
}
v_reusejp_604_:
{
lean_object* v___x_606_; 
lean_inc(v___y_603_);
v___x_606_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_606_, 0, v___x_605_);
lean_ctor_set(v___x_606_, 1, v___y_603_);
return v___x_606_;
}
}
}
}
case 1:
{
lean_object* v_val_613_; lean_object* v___x_615_; uint8_t v_isShared_616_; uint8_t v_isSharedCheck_622_; 
v_val_613_ = lean_ctor_get(v_v_597_, 0);
v_isSharedCheck_622_ = !lean_is_exclusive(v_v_597_);
if (v_isSharedCheck_622_ == 0)
{
v___x_615_ = v_v_597_;
v_isShared_616_ = v_isSharedCheck_622_;
goto v_resetjp_614_;
}
else
{
lean_inc(v_val_613_);
lean_dec(v_v_597_);
v___x_615_ = lean_box(0);
v_isShared_616_ = v_isSharedCheck_622_;
goto v_resetjp_614_;
}
v_resetjp_614_:
{
lean_object* v___x_618_; 
if (v_isShared_616_ == 0)
{
v___x_618_ = v___x_615_;
goto v_reusejp_617_;
}
else
{
lean_object* v_reuseFailAlloc_621_; 
v_reuseFailAlloc_621_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_621_, 0, v_val_613_);
v___x_618_ = v_reuseFailAlloc_621_;
goto v_reusejp_617_;
}
v_reusejp_617_:
{
lean_object* v___x_619_; lean_object* v___x_620_; 
v___x_619_ = lean_box(7);
v___x_620_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_620_, 0, v___x_618_);
lean_ctor_set(v___x_620_, 1, v___x_619_);
return v___x_620_;
}
}
}
case 2:
{
uint8_t v_val_623_; lean_object* v___x_624_; lean_object* v___x_625_; lean_object* v___x_626_; lean_object* v___x_627_; 
v_val_623_ = lean_ctor_get_uint8(v_v_597_, 0);
lean_dec_ref_known(v_v_597_, 0);
v___x_624_ = lean_uint8_to_nat(v_val_623_);
v___x_625_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_625_, 0, v___x_624_);
v___x_626_ = lean_box(1);
v___x_627_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_627_, 0, v___x_625_);
lean_ctor_set(v___x_627_, 1, v___x_626_);
return v___x_627_;
}
case 3:
{
uint16_t v_val_628_; lean_object* v___x_629_; lean_object* v___x_630_; lean_object* v___x_631_; lean_object* v___x_632_; 
v_val_628_ = lean_ctor_get_uint16(v_v_597_, 0);
lean_dec_ref_known(v_v_597_, 0);
v___x_629_ = lean_uint16_to_nat(v_val_628_);
v___x_630_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_630_, 0, v___x_629_);
v___x_631_ = lean_box(2);
v___x_632_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_632_, 0, v___x_630_);
lean_ctor_set(v___x_632_, 1, v___x_631_);
return v___x_632_;
}
case 4:
{
uint32_t v_val_633_; lean_object* v___x_634_; lean_object* v___x_635_; lean_object* v___x_636_; lean_object* v___x_637_; 
v_val_633_ = lean_ctor_get_uint32(v_v_597_, 0);
lean_dec_ref_known(v_v_597_, 0);
v___x_634_ = lean_uint32_to_nat(v_val_633_);
v___x_635_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_635_, 0, v___x_634_);
v___x_636_ = lean_box(3);
v___x_637_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_637_, 0, v___x_635_);
lean_ctor_set(v___x_637_, 1, v___x_636_);
return v___x_637_;
}
case 5:
{
uint64_t v_val_638_; lean_object* v___x_639_; lean_object* v___x_640_; lean_object* v___x_641_; lean_object* v___x_642_; 
v_val_638_ = lean_ctor_get_uint64(v_v_597_, 0);
lean_dec_ref_known(v_v_597_, 0);
v___x_639_ = lean_uint64_to_nat(v_val_638_);
v___x_640_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_640_, 0, v___x_639_);
v___x_641_ = lean_box(4);
v___x_642_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_642_, 0, v___x_640_);
lean_ctor_set(v___x_642_, 1, v___x_641_);
return v___x_642_;
}
case 6:
{
uint64_t v_val_643_; lean_object* v___x_644_; lean_object* v___x_645_; lean_object* v___x_646_; lean_object* v___x_647_; 
v_val_643_ = lean_ctor_get_uint64(v_v_597_, 0);
lean_dec_ref_known(v_v_597_, 0);
v___x_644_ = lean_uint64_to_nat(v_val_643_);
v___x_645_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_645_, 0, v___x_644_);
v___x_646_ = lean_box(5);
v___x_647_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_647_, 0, v___x_645_);
lean_ctor_set(v___x_647_, 1, v___x_646_);
return v___x_647_;
}
case 7:
{
lean_object* v_val_648_; lean_object* v___x_650_; uint8_t v_isShared_651_; uint8_t v_isSharedCheck_657_; 
v_val_648_ = lean_ctor_get(v_v_597_, 0);
v_isSharedCheck_657_ = !lean_is_exclusive(v_v_597_);
if (v_isSharedCheck_657_ == 0)
{
v___x_650_ = v_v_597_;
v_isShared_651_ = v_isSharedCheck_657_;
goto v_resetjp_649_;
}
else
{
lean_inc(v_val_648_);
lean_dec(v_v_597_);
v___x_650_ = lean_box(0);
v_isShared_651_ = v_isSharedCheck_657_;
goto v_resetjp_649_;
}
v_resetjp_649_:
{
lean_object* v___x_653_; 
if (v_isShared_651_ == 0)
{
lean_ctor_set_tag(v___x_650_, 2);
v___x_653_ = v___x_650_;
goto v_reusejp_652_;
}
else
{
lean_object* v_reuseFailAlloc_656_; 
v_reuseFailAlloc_656_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_656_, 0, v_val_648_);
v___x_653_ = v_reuseFailAlloc_656_;
goto v_reusejp_652_;
}
v_reusejp_652_:
{
lean_object* v___x_654_; lean_object* v___x_655_; 
v___x_654_ = lean_box(7);
v___x_655_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_655_, 0, v___x_653_);
lean_ctor_set(v___x_655_, 1, v___x_654_);
return v___x_655_;
}
}
}
case 8:
{
uint64_t v_bits_658_; lean_object* v___x_660_; uint8_t v_isShared_661_; uint8_t v_isSharedCheck_667_; 
v_bits_658_ = lean_ctor_get_uint64(v_v_597_, 0);
v_isSharedCheck_667_ = !lean_is_exclusive(v_v_597_);
if (v_isSharedCheck_667_ == 0)
{
v___x_660_ = v_v_597_;
v_isShared_661_ = v_isSharedCheck_667_;
goto v_resetjp_659_;
}
else
{
lean_dec(v_v_597_);
v___x_660_ = lean_box(0);
v_isShared_661_ = v_isSharedCheck_667_;
goto v_resetjp_659_;
}
v_resetjp_659_:
{
lean_object* v___x_663_; 
if (v_isShared_661_ == 0)
{
lean_ctor_set_tag(v___x_660_, 3);
v___x_663_ = v___x_660_;
goto v_reusejp_662_;
}
else
{
lean_object* v_reuseFailAlloc_666_; 
v_reuseFailAlloc_666_ = lean_alloc_ctor(3, 0, 8);
lean_ctor_set_uint64(v_reuseFailAlloc_666_, 0, v_bits_658_);
v___x_663_ = v_reuseFailAlloc_666_;
goto v_reusejp_662_;
}
v_reusejp_662_:
{
lean_object* v___x_664_; lean_object* v___x_665_; 
v___x_664_ = lean_box(0);
v___x_665_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_665_, 0, v___x_663_);
lean_ctor_set(v___x_665_, 1, v___x_664_);
return v___x_665_;
}
}
}
case 9:
{
uint32_t v_bits_668_; lean_object* v___x_670_; uint8_t v_isShared_671_; uint8_t v_isSharedCheck_677_; 
v_bits_668_ = lean_ctor_get_uint32(v_v_597_, 0);
v_isSharedCheck_677_ = !lean_is_exclusive(v_v_597_);
if (v_isSharedCheck_677_ == 0)
{
v___x_670_ = v_v_597_;
v_isShared_671_ = v_isSharedCheck_677_;
goto v_resetjp_669_;
}
else
{
lean_dec(v_v_597_);
v___x_670_ = lean_box(0);
v_isShared_671_ = v_isSharedCheck_677_;
goto v_resetjp_669_;
}
v_resetjp_669_:
{
lean_object* v___x_673_; 
if (v_isShared_671_ == 0)
{
lean_ctor_set_tag(v___x_670_, 4);
v___x_673_ = v___x_670_;
goto v_reusejp_672_;
}
else
{
lean_object* v_reuseFailAlloc_676_; 
v_reuseFailAlloc_676_ = lean_alloc_ctor(4, 0, 4);
lean_ctor_set_uint32(v_reuseFailAlloc_676_, 0, v_bits_668_);
v___x_673_ = v_reuseFailAlloc_676_;
goto v_reusejp_672_;
}
v_reusejp_672_:
{
lean_object* v___x_674_; lean_object* v___x_675_; 
v___x_674_ = lean_box(9);
v___x_675_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_675_, 0, v___x_673_);
lean_ctor_set(v___x_675_, 1, v___x_674_);
return v___x_675_;
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerArg___redArg(lean_object* v_a_678_, lean_object* v_a_679_){
_start:
{
if (!lean_is_scalar(v_a_678_))
{
lean_object* v_fvarId_683_; lean_object* v___x_684_; 
v_fvarId_683_ = lean_ctor_get(v_a_678_, 0);
v___x_684_ = l_Lean_IR_ToIR_getFVarValue___redArg(v_fvarId_683_, v_a_679_);
return v___x_684_;
}
else
{
lean_object* v___x_681_; lean_object* v___x_682_; 
v___x_681_ = lean_box(1);
v___x_682_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_682_, 0, v___x_681_);
return v___x_682_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerArg___redArg___boxed(lean_object* v_a_685_, lean_object* v_a_686_, lean_object* v_a_687_){
_start:
{
lean_object* v_res_688_; 
v_res_688_ = l_Lean_IR_ToIR_lowerArg___redArg(v_a_685_, v_a_686_);
lean_dec(v_a_686_);
lean_dec(v_a_685_);
return v_res_688_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerArg(lean_object* v_a_689_, lean_object* v_a_690_, lean_object* v_a_691_, lean_object* v_a_692_){
_start:
{
lean_object* v___x_694_; 
v___x_694_ = l_Lean_IR_ToIR_lowerArg___redArg(v_a_689_, v_a_690_);
return v___x_694_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerArg___boxed(lean_object* v_a_695_, lean_object* v_a_696_, lean_object* v_a_697_, lean_object* v_a_698_, lean_object* v_a_699_){
_start:
{
lean_object* v_res_700_; 
v_res_700_ = l_Lean_IR_ToIR_lowerArg(v_a_695_, v_a_696_, v_a_697_, v_a_698_);
lean_dec(v_a_698_);
lean_dec_ref(v_a_697_);
lean_dec(v_a_696_);
lean_dec(v_a_695_);
return v_res_700_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerParam___redArg(lean_object* v_p_701_, lean_object* v_a_702_){
_start:
{
lean_object* v_fvarId_704_; lean_object* v_type_705_; uint8_t v_borrow_706_; lean_object* v___x_707_; lean_object* v_a_708_; lean_object* v___x_710_; uint8_t v_isShared_711_; uint8_t v_isSharedCheck_721_; 
v_fvarId_704_ = lean_ctor_get(v_p_701_, 0);
lean_inc(v_fvarId_704_);
v_type_705_ = lean_ctor_get(v_p_701_, 2);
lean_inc_ref(v_type_705_);
v_borrow_706_ = lean_ctor_get_uint8(v_p_701_, sizeof(void*)*3);
lean_dec_ref(v_p_701_);
v___x_707_ = l_Lean_IR_ToIR_bindVar___redArg(v_fvarId_704_, v_a_702_);
v_a_708_ = lean_ctor_get(v___x_707_, 0);
v_isSharedCheck_721_ = !lean_is_exclusive(v___x_707_);
if (v_isSharedCheck_721_ == 0)
{
v___x_710_ = v___x_707_;
v_isShared_711_ = v_isSharedCheck_721_;
goto v_resetjp_709_;
}
else
{
lean_inc(v_a_708_);
lean_dec(v___x_707_);
v___x_710_ = lean_box(0);
v_isShared_711_ = v_isSharedCheck_721_;
goto v_resetjp_709_;
}
v_resetjp_709_:
{
lean_object* v___x_712_; uint8_t v___y_714_; 
v___x_712_ = l_Lean_IR_toIRType(v_type_705_);
lean_dec_ref(v_type_705_);
if (v_borrow_706_ == 0)
{
v___y_714_ = v_borrow_706_;
goto v___jp_713_;
}
else
{
uint8_t v___x_719_; 
v___x_719_ = l_Lean_IR_IRType_isScalar(v___x_712_);
if (v___x_719_ == 0)
{
v___y_714_ = v_borrow_706_;
goto v___jp_713_;
}
else
{
uint8_t v___x_720_; 
v___x_720_ = 0;
v___y_714_ = v___x_720_;
goto v___jp_713_;
}
}
v___jp_713_:
{
lean_object* v___x_715_; lean_object* v___x_717_; 
v___x_715_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_715_, 0, v_a_708_);
lean_ctor_set(v___x_715_, 1, v___x_712_);
lean_ctor_set_uint8(v___x_715_, sizeof(void*)*2, v___y_714_);
if (v_isShared_711_ == 0)
{
lean_ctor_set(v___x_710_, 0, v___x_715_);
v___x_717_ = v___x_710_;
goto v_reusejp_716_;
}
else
{
lean_object* v_reuseFailAlloc_718_; 
v_reuseFailAlloc_718_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_718_, 0, v___x_715_);
v___x_717_ = v_reuseFailAlloc_718_;
goto v_reusejp_716_;
}
v_reusejp_716_:
{
return v___x_717_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerParam___redArg___boxed(lean_object* v_p_722_, lean_object* v_a_723_, lean_object* v_a_724_){
_start:
{
lean_object* v_res_725_; 
v_res_725_ = l_Lean_IR_ToIR_lowerParam___redArg(v_p_722_, v_a_723_);
lean_dec(v_a_723_);
return v_res_725_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerParam(lean_object* v_p_726_, lean_object* v_a_727_, lean_object* v_a_728_, lean_object* v_a_729_){
_start:
{
lean_object* v___x_731_; 
v___x_731_ = l_Lean_IR_ToIR_lowerParam___redArg(v_p_726_, v_a_727_);
return v___x_731_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerParam___boxed(lean_object* v_p_732_, lean_object* v_a_733_, lean_object* v_a_734_, lean_object* v_a_735_, lean_object* v_a_736_){
_start:
{
lean_object* v_res_737_; 
v_res_737_ = l_Lean_IR_ToIR_lowerParam(v_p_732_, v_a_733_, v_a_734_, v_a_735_);
lean_dec(v_a_735_);
lean_dec_ref(v_a_734_);
lean_dec(v_a_733_);
return v_res_737_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerCtorInfo(lean_object* v_i_738_){
_start:
{
lean_object* v_name_739_; lean_object* v_cidx_740_; lean_object* v_size_741_; lean_object* v_usize_742_; lean_object* v_ssize_743_; lean_object* v___x_745_; uint8_t v_isShared_746_; uint8_t v_isSharedCheck_750_; 
v_name_739_ = lean_ctor_get(v_i_738_, 0);
v_cidx_740_ = lean_ctor_get(v_i_738_, 1);
v_size_741_ = lean_ctor_get(v_i_738_, 2);
v_usize_742_ = lean_ctor_get(v_i_738_, 3);
v_ssize_743_ = lean_ctor_get(v_i_738_, 4);
v_isSharedCheck_750_ = !lean_is_exclusive(v_i_738_);
if (v_isSharedCheck_750_ == 0)
{
v___x_745_ = v_i_738_;
v_isShared_746_ = v_isSharedCheck_750_;
goto v_resetjp_744_;
}
else
{
lean_inc(v_ssize_743_);
lean_inc(v_usize_742_);
lean_inc(v_size_741_);
lean_inc(v_cidx_740_);
lean_inc(v_name_739_);
lean_dec(v_i_738_);
v___x_745_ = lean_box(0);
v_isShared_746_ = v_isSharedCheck_750_;
goto v_resetjp_744_;
}
v_resetjp_744_:
{
lean_object* v___x_748_; 
if (v_isShared_746_ == 0)
{
v___x_748_ = v___x_745_;
goto v_reusejp_747_;
}
else
{
lean_object* v_reuseFailAlloc_749_; 
v_reuseFailAlloc_749_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_749_, 0, v_name_739_);
lean_ctor_set(v_reuseFailAlloc_749_, 1, v_cidx_740_);
lean_ctor_set(v_reuseFailAlloc_749_, 2, v_size_741_);
lean_ctor_set(v_reuseFailAlloc_749_, 3, v_usize_742_);
lean_ctor_set(v_reuseFailAlloc_749_, 4, v_ssize_743_);
v___x_748_ = v_reuseFailAlloc_749_;
goto v_reusejp_747_;
}
v_reusejp_747_:
{
return v___x_748_;
}
}
}
}
static lean_object* _init_l_panic___at___00Lean_IR_ToIR_lowerReturnValues_spec__2___closed__0(void){
_start:
{
lean_object* v___x_751_; 
v___x_751_ = l_instMonadEIO___redArg();
return v___x_751_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_IR_ToIR_lowerReturnValues_spec__2(lean_object* v_msg_754_, lean_object* v___y_755_, lean_object* v___y_756_, lean_object* v___y_757_){
_start:
{
lean_object* v___x_759_; lean_object* v___x_760_; lean_object* v_toApplicative_761_; lean_object* v___x_763_; uint8_t v_isShared_764_; uint8_t v_isSharedCheck_793_; 
v___x_759_ = lean_obj_once(&l_panic___at___00Lean_IR_ToIR_lowerReturnValues_spec__2___closed__0, &l_panic___at___00Lean_IR_ToIR_lowerReturnValues_spec__2___closed__0_once, _init_l_panic___at___00Lean_IR_ToIR_lowerReturnValues_spec__2___closed__0);
v___x_760_ = l_StateRefT_x27_instMonad___redArg(v___x_759_);
v_toApplicative_761_ = lean_ctor_get(v___x_760_, 0);
v_isSharedCheck_793_ = !lean_is_exclusive(v___x_760_);
if (v_isSharedCheck_793_ == 0)
{
lean_object* v_unused_794_; 
v_unused_794_ = lean_ctor_get(v___x_760_, 1);
lean_dec(v_unused_794_);
v___x_763_ = v___x_760_;
v_isShared_764_ = v_isSharedCheck_793_;
goto v_resetjp_762_;
}
else
{
lean_inc(v_toApplicative_761_);
lean_dec(v___x_760_);
v___x_763_ = lean_box(0);
v_isShared_764_ = v_isSharedCheck_793_;
goto v_resetjp_762_;
}
v_resetjp_762_:
{
lean_object* v_toFunctor_765_; lean_object* v_toSeq_766_; lean_object* v_toSeqLeft_767_; lean_object* v_toSeqRight_768_; lean_object* v___x_770_; uint8_t v_isShared_771_; uint8_t v_isSharedCheck_791_; 
v_toFunctor_765_ = lean_ctor_get(v_toApplicative_761_, 0);
v_toSeq_766_ = lean_ctor_get(v_toApplicative_761_, 2);
v_toSeqLeft_767_ = lean_ctor_get(v_toApplicative_761_, 3);
v_toSeqRight_768_ = lean_ctor_get(v_toApplicative_761_, 4);
v_isSharedCheck_791_ = !lean_is_exclusive(v_toApplicative_761_);
if (v_isSharedCheck_791_ == 0)
{
lean_object* v_unused_792_; 
v_unused_792_ = lean_ctor_get(v_toApplicative_761_, 1);
lean_dec(v_unused_792_);
v___x_770_ = v_toApplicative_761_;
v_isShared_771_ = v_isSharedCheck_791_;
goto v_resetjp_769_;
}
else
{
lean_inc(v_toSeqRight_768_);
lean_inc(v_toSeqLeft_767_);
lean_inc(v_toSeq_766_);
lean_inc(v_toFunctor_765_);
lean_dec(v_toApplicative_761_);
v___x_770_ = lean_box(0);
v_isShared_771_ = v_isSharedCheck_791_;
goto v_resetjp_769_;
}
v_resetjp_769_:
{
lean_object* v___f_772_; lean_object* v___f_773_; lean_object* v___f_774_; lean_object* v___f_775_; lean_object* v___x_776_; lean_object* v___f_777_; lean_object* v___f_778_; lean_object* v___f_779_; lean_object* v___x_781_; 
v___f_772_ = ((lean_object*)(l_panic___at___00Lean_IR_ToIR_lowerReturnValues_spec__2___closed__1));
v___f_773_ = ((lean_object*)(l_panic___at___00Lean_IR_ToIR_lowerReturnValues_spec__2___closed__2));
lean_inc_ref(v_toFunctor_765_);
v___f_774_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_774_, 0, v_toFunctor_765_);
v___f_775_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_775_, 0, v_toFunctor_765_);
v___x_776_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_776_, 0, v___f_774_);
lean_ctor_set(v___x_776_, 1, v___f_775_);
v___f_777_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_777_, 0, v_toSeqRight_768_);
v___f_778_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_778_, 0, v_toSeqLeft_767_);
v___f_779_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_779_, 0, v_toSeq_766_);
if (v_isShared_771_ == 0)
{
lean_ctor_set(v___x_770_, 4, v___f_777_);
lean_ctor_set(v___x_770_, 3, v___f_778_);
lean_ctor_set(v___x_770_, 2, v___f_779_);
lean_ctor_set(v___x_770_, 1, v___f_772_);
lean_ctor_set(v___x_770_, 0, v___x_776_);
v___x_781_ = v___x_770_;
goto v_reusejp_780_;
}
else
{
lean_object* v_reuseFailAlloc_790_; 
v_reuseFailAlloc_790_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_790_, 0, v___x_776_);
lean_ctor_set(v_reuseFailAlloc_790_, 1, v___f_772_);
lean_ctor_set(v_reuseFailAlloc_790_, 2, v___f_779_);
lean_ctor_set(v_reuseFailAlloc_790_, 3, v___f_778_);
lean_ctor_set(v_reuseFailAlloc_790_, 4, v___f_777_);
v___x_781_ = v_reuseFailAlloc_790_;
goto v_reusejp_780_;
}
v_reusejp_780_:
{
lean_object* v___x_783_; 
if (v_isShared_764_ == 0)
{
lean_ctor_set(v___x_763_, 1, v___f_773_);
lean_ctor_set(v___x_763_, 0, v___x_781_);
v___x_783_ = v___x_763_;
goto v_reusejp_782_;
}
else
{
lean_object* v_reuseFailAlloc_789_; 
v_reuseFailAlloc_789_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_789_, 0, v___x_781_);
lean_ctor_set(v_reuseFailAlloc_789_, 1, v___f_773_);
v___x_783_ = v_reuseFailAlloc_789_;
goto v_reusejp_782_;
}
v_reusejp_782_:
{
lean_object* v___x_784_; lean_object* v___x_785_; lean_object* v___x_786_; lean_object* v___x_2299__overap_787_; lean_object* v___x_788_; 
v___x_784_ = l_StateRefT_x27_instMonad___redArg(v___x_783_);
v___x_785_ = l_Lean_IR_instInhabitedFnBody_default__1;
v___x_786_ = l_instInhabitedOfMonad___redArg(v___x_784_, v___x_785_);
v___x_2299__overap_787_ = lean_panic_fn_borrowed(v___x_786_, v_msg_754_);
lean_dec(v___x_786_);
lean_inc(v___y_757_);
lean_inc_ref(v___y_756_);
lean_inc(v___y_755_);
v___x_788_ = lean_apply_4(v___x_2299__overap_787_, v___y_755_, v___y_756_, v___y_757_, lean_box(0));
return v___x_788_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_IR_ToIR_lowerReturnValues_spec__2___boxed(lean_object* v_msg_795_, lean_object* v___y_796_, lean_object* v___y_797_, lean_object* v___y_798_, lean_object* v___y_799_){
_start:
{
lean_object* v_res_800_; 
v_res_800_ = l_panic___at___00Lean_IR_ToIR_lowerReturnValues_spec__2(v_msg_795_, v___y_796_, v___y_797_, v___y_798_);
lean_dec(v___y_798_);
lean_dec_ref(v___y_797_);
lean_dec(v___y_796_);
return v_res_800_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerReturnValues_spec__0___redArg(size_t v_sz_801_, size_t v_i_802_, lean_object* v_bs_803_, lean_object* v___y_804_){
_start:
{
uint8_t v___x_806_; 
v___x_806_ = lean_usize_dec_lt(v_i_802_, v_sz_801_);
if (v___x_806_ == 0)
{
lean_object* v___x_807_; 
v___x_807_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_807_, 0, v_bs_803_);
return v___x_807_;
}
else
{
lean_object* v_v_808_; lean_object* v___x_809_; lean_object* v_bs_x27_810_; lean_object* v___x_811_; 
v_v_808_ = lean_array_uget(v_bs_803_, v_i_802_);
v___x_809_ = lean_unsigned_to_nat(0u);
v_bs_x27_810_ = lean_array_uset(v_bs_803_, v_i_802_, v___x_809_);
v___x_811_ = l_Lean_IR_ToIR_lowerArg___redArg(v_v_808_, v___y_804_);
lean_dec(v_v_808_);
if (lean_ptr_tag(v___x_811_) == 0)
{
lean_object* v_a_812_; size_t v___x_813_; size_t v___x_814_; lean_object* v___x_815_; 
v_a_812_ = lean_ctor_get(v___x_811_, 0);
lean_inc(v_a_812_);
lean_dec_ref_known(v___x_811_, 1);
v___x_813_ = ((size_t)1ULL);
v___x_814_ = lean_usize_add(v_i_802_, v___x_813_);
v___x_815_ = lean_array_uset(v_bs_x27_810_, v_i_802_, v_a_812_);
v_i_802_ = v___x_814_;
v_bs_803_ = v___x_815_;
goto _start;
}
else
{
lean_object* v_a_817_; lean_object* v___x_819_; uint8_t v_isShared_820_; uint8_t v_isSharedCheck_824_; 
lean_dec_ref(v_bs_x27_810_);
v_a_817_ = lean_ctor_get(v___x_811_, 0);
v_isSharedCheck_824_ = !lean_is_exclusive(v___x_811_);
if (v_isSharedCheck_824_ == 0)
{
v___x_819_ = v___x_811_;
v_isShared_820_ = v_isSharedCheck_824_;
goto v_resetjp_818_;
}
else
{
lean_inc(v_a_817_);
lean_dec(v___x_811_);
v___x_819_ = lean_box(0);
v_isShared_820_ = v_isSharedCheck_824_;
goto v_resetjp_818_;
}
v_resetjp_818_:
{
lean_object* v___x_822_; 
if (v_isShared_820_ == 0)
{
v___x_822_ = v___x_819_;
goto v_reusejp_821_;
}
else
{
lean_object* v_reuseFailAlloc_823_; 
v_reuseFailAlloc_823_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_823_, 0, v_a_817_);
v___x_822_ = v_reuseFailAlloc_823_;
goto v_reusejp_821_;
}
v_reusejp_821_:
{
return v___x_822_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerReturnValues_spec__0___redArg___boxed(lean_object* v_sz_825_, lean_object* v_i_826_, lean_object* v_bs_827_, lean_object* v___y_828_, lean_object* v___y_829_){
_start:
{
size_t v_sz_boxed_830_; size_t v_i_boxed_831_; lean_object* v_res_832_; 
v_sz_boxed_830_ = lean_unbox_usize(v_sz_825_);
lean_dec(v_sz_825_);
v_i_boxed_831_ = lean_unbox_usize(v_i_826_);
lean_dec(v_i_826_);
v_res_832_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerReturnValues_spec__0___redArg(v_sz_boxed_830_, v_i_boxed_831_, v_bs_827_, v___y_828_);
lean_dec(v___y_828_);
return v_res_832_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_IR_ToIR_lowerReturnValues_spec__1_spec__1___redArg(lean_object* v_val_833_, lean_object* v_a_834_, size_t v_sz_835_, size_t v_i_836_, lean_object* v_bs_837_, lean_object* v___y_838_){
_start:
{
uint8_t v___x_840_; 
v___x_840_ = lean_usize_dec_lt(v_i_836_, v_sz_835_);
if (v___x_840_ == 0)
{
lean_object* v___x_841_; 
lean_dec_ref(v_a_834_);
v___x_841_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_841_, 0, v_bs_837_);
return v___x_841_;
}
else
{
lean_object* v_v_842_; lean_object* v_numObjs_843_; lean_object* v___x_844_; lean_object* v_bs_x27_845_; lean_object* v___x_846_; lean_object* v___x_847_; lean_object* v___x_848_; 
v_v_842_ = lean_array_uget(v_bs_837_, v_i_836_);
v_numObjs_843_ = lean_ctor_get(v_val_833_, 1);
v___x_844_ = lean_unsigned_to_nat(0u);
v_bs_x27_845_ = lean_array_uset(v_bs_837_, v_i_836_, v___x_844_);
v___x_846_ = lean_usize_to_nat(v_i_836_);
lean_inc(v_numObjs_843_);
lean_inc(v___x_846_);
lean_inc(v_v_842_);
v___x_847_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_847_, 0, v_v_842_);
lean_ctor_set(v___x_847_, 1, v___x_846_);
lean_ctor_set(v___x_847_, 2, v_numObjs_843_);
lean_ctor_set(v___x_847_, 3, v___x_844_);
lean_ctor_set(v___x_847_, 4, v___x_844_);
v___x_848_ = l_Lean_IR_ToIR_freshVar___redArg(v___y_838_);
if (lean_ptr_tag(v___x_848_) == 0)
{
lean_object* v_a_849_; lean_object* v___x_850_; lean_object* v___x_851_; lean_object* v___x_852_; lean_object* v___x_853_; lean_object* v___x_854_; lean_object* v___x_855_; lean_object* v___x_856_; size_t v___x_857_; size_t v___x_858_; lean_object* v___x_859_; 
v_a_849_ = lean_ctor_get(v___x_848_, 0);
lean_inc_n(v_a_849_, 2);
lean_dec_ref_known(v___x_848_, 1);
v___x_850_ = lean_box(7);
lean_inc_ref(v_a_834_);
v___x_851_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_851_, 0, v___x_847_);
lean_ctor_set(v___x_851_, 1, v_a_834_);
v___x_852_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_852_, 0, v_a_849_);
v___x_853_ = lean_alloc_ctor(10, 1, 0);
lean_ctor_set(v___x_853_, 0, v___x_852_);
v___x_854_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_854_, 0, v_a_849_);
lean_ctor_set(v___x_854_, 1, v___x_850_);
lean_ctor_set(v___x_854_, 2, v___x_851_);
lean_ctor_set(v___x_854_, 3, v___x_853_);
v___x_855_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_855_, 0, v_v_842_);
lean_ctor_set(v___x_855_, 1, v___x_846_);
lean_ctor_set(v___x_855_, 2, v___x_844_);
lean_ctor_set(v___x_855_, 3, v___x_844_);
lean_ctor_set(v___x_855_, 4, v___x_844_);
v___x_856_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_856_, 0, v___x_855_);
lean_ctor_set(v___x_856_, 1, v___x_854_);
v___x_857_ = ((size_t)1ULL);
v___x_858_ = lean_usize_add(v_i_836_, v___x_857_);
v___x_859_ = lean_array_uset(v_bs_x27_845_, v_i_836_, v___x_856_);
v_i_836_ = v___x_858_;
v_bs_837_ = v___x_859_;
goto _start;
}
else
{
lean_object* v_a_861_; lean_object* v___x_863_; uint8_t v_isShared_864_; uint8_t v_isSharedCheck_868_; 
lean_dec_ref_known(v___x_847_, 5);
lean_dec(v___x_846_);
lean_dec_ref(v_bs_x27_845_);
lean_dec(v_v_842_);
lean_dec_ref(v_a_834_);
v_a_861_ = lean_ctor_get(v___x_848_, 0);
v_isSharedCheck_868_ = !lean_is_exclusive(v___x_848_);
if (v_isSharedCheck_868_ == 0)
{
v___x_863_ = v___x_848_;
v_isShared_864_ = v_isSharedCheck_868_;
goto v_resetjp_862_;
}
else
{
lean_inc(v_a_861_);
lean_dec(v___x_848_);
v___x_863_ = lean_box(0);
v_isShared_864_ = v_isSharedCheck_868_;
goto v_resetjp_862_;
}
v_resetjp_862_:
{
lean_object* v___x_866_; 
if (v_isShared_864_ == 0)
{
v___x_866_ = v___x_863_;
goto v_reusejp_865_;
}
else
{
lean_object* v_reuseFailAlloc_867_; 
v_reuseFailAlloc_867_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_867_, 0, v_a_861_);
v___x_866_ = v_reuseFailAlloc_867_;
goto v_reusejp_865_;
}
v_reusejp_865_:
{
return v___x_866_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_IR_ToIR_lowerReturnValues_spec__1_spec__1___redArg___boxed(lean_object* v_val_869_, lean_object* v_a_870_, lean_object* v_sz_871_, lean_object* v_i_872_, lean_object* v_bs_873_, lean_object* v___y_874_, lean_object* v___y_875_){
_start:
{
size_t v_sz_boxed_876_; size_t v_i_boxed_877_; lean_object* v_res_878_; 
v_sz_boxed_876_ = lean_unbox_usize(v_sz_871_);
lean_dec(v_sz_871_);
v_i_boxed_877_ = lean_unbox_usize(v_i_872_);
lean_dec(v_i_872_);
v_res_878_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_IR_ToIR_lowerReturnValues_spec__1_spec__1___redArg(v_val_869_, v_a_870_, v_sz_boxed_876_, v_i_boxed_877_, v_bs_873_, v___y_874_);
lean_dec(v___y_874_);
lean_dec_ref(v_val_869_);
return v_res_878_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_IR_ToIR_lowerReturnValues_spec__1(lean_object* v_val_879_, lean_object* v_a_880_, lean_object* v_as_881_, size_t v_sz_882_, size_t v_i_883_, lean_object* v_bs_884_, lean_object* v___y_885_, lean_object* v___y_886_, lean_object* v___y_887_){
_start:
{
uint8_t v___x_889_; 
v___x_889_ = lean_usize_dec_lt(v_i_883_, v_sz_882_);
if (v___x_889_ == 0)
{
lean_object* v___x_890_; 
lean_dec_ref(v_a_880_);
v___x_890_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_890_, 0, v_bs_884_);
return v___x_890_;
}
else
{
lean_object* v_v_891_; lean_object* v_numObjs_892_; lean_object* v___x_893_; lean_object* v_bs_x27_894_; lean_object* v___x_895_; lean_object* v___x_896_; lean_object* v___x_897_; 
v_v_891_ = lean_array_uget(v_bs_884_, v_i_883_);
v_numObjs_892_ = lean_ctor_get(v_val_879_, 1);
v___x_893_ = lean_unsigned_to_nat(0u);
v_bs_x27_894_ = lean_array_uset(v_bs_884_, v_i_883_, v___x_893_);
v___x_895_ = lean_usize_to_nat(v_i_883_);
lean_inc(v_numObjs_892_);
lean_inc(v___x_895_);
lean_inc(v_v_891_);
v___x_896_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_896_, 0, v_v_891_);
lean_ctor_set(v___x_896_, 1, v___x_895_);
lean_ctor_set(v___x_896_, 2, v_numObjs_892_);
lean_ctor_set(v___x_896_, 3, v___x_893_);
lean_ctor_set(v___x_896_, 4, v___x_893_);
v___x_897_ = l_Lean_IR_ToIR_freshVar___redArg(v___y_885_);
if (lean_ptr_tag(v___x_897_) == 0)
{
lean_object* v_a_898_; lean_object* v___x_899_; lean_object* v___x_900_; lean_object* v___x_901_; lean_object* v___x_902_; lean_object* v___x_903_; lean_object* v___x_904_; lean_object* v___x_905_; size_t v___x_906_; size_t v___x_907_; lean_object* v___x_908_; lean_object* v___x_909_; 
v_a_898_ = lean_ctor_get(v___x_897_, 0);
lean_inc_n(v_a_898_, 2);
lean_dec_ref_known(v___x_897_, 1);
v___x_899_ = lean_box(7);
lean_inc_ref(v_a_880_);
v___x_900_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_900_, 0, v___x_896_);
lean_ctor_set(v___x_900_, 1, v_a_880_);
v___x_901_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_901_, 0, v_a_898_);
v___x_902_ = lean_alloc_ctor(10, 1, 0);
lean_ctor_set(v___x_902_, 0, v___x_901_);
v___x_903_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_903_, 0, v_a_898_);
lean_ctor_set(v___x_903_, 1, v___x_899_);
lean_ctor_set(v___x_903_, 2, v___x_900_);
lean_ctor_set(v___x_903_, 3, v___x_902_);
v___x_904_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_904_, 0, v_v_891_);
lean_ctor_set(v___x_904_, 1, v___x_895_);
lean_ctor_set(v___x_904_, 2, v___x_893_);
lean_ctor_set(v___x_904_, 3, v___x_893_);
lean_ctor_set(v___x_904_, 4, v___x_893_);
v___x_905_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_905_, 0, v___x_904_);
lean_ctor_set(v___x_905_, 1, v___x_903_);
v___x_906_ = ((size_t)1ULL);
v___x_907_ = lean_usize_add(v_i_883_, v___x_906_);
v___x_908_ = lean_array_uset(v_bs_x27_894_, v_i_883_, v___x_905_);
v___x_909_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_IR_ToIR_lowerReturnValues_spec__1_spec__1___redArg(v_val_879_, v_a_880_, v_sz_882_, v___x_907_, v___x_908_, v___y_885_);
return v___x_909_;
}
else
{
lean_object* v_a_910_; lean_object* v___x_912_; uint8_t v_isShared_913_; uint8_t v_isSharedCheck_917_; 
lean_dec_ref_known(v___x_896_, 5);
lean_dec(v___x_895_);
lean_dec_ref(v_bs_x27_894_);
lean_dec(v_v_891_);
lean_dec_ref(v_a_880_);
v_a_910_ = lean_ctor_get(v___x_897_, 0);
v_isSharedCheck_917_ = !lean_is_exclusive(v___x_897_);
if (v_isSharedCheck_917_ == 0)
{
v___x_912_ = v___x_897_;
v_isShared_913_ = v_isSharedCheck_917_;
goto v_resetjp_911_;
}
else
{
lean_inc(v_a_910_);
lean_dec(v___x_897_);
v___x_912_ = lean_box(0);
v_isShared_913_ = v_isSharedCheck_917_;
goto v_resetjp_911_;
}
v_resetjp_911_:
{
lean_object* v___x_915_; 
if (v_isShared_913_ == 0)
{
v___x_915_ = v___x_912_;
goto v_reusejp_914_;
}
else
{
lean_object* v_reuseFailAlloc_916_; 
v_reuseFailAlloc_916_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_916_, 0, v_a_910_);
v___x_915_ = v_reuseFailAlloc_916_;
goto v_reusejp_914_;
}
v_reusejp_914_:
{
return v___x_915_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_IR_ToIR_lowerReturnValues_spec__1___boxed(lean_object* v_val_918_, lean_object* v_a_919_, lean_object* v_as_920_, lean_object* v_sz_921_, lean_object* v_i_922_, lean_object* v_bs_923_, lean_object* v___y_924_, lean_object* v___y_925_, lean_object* v___y_926_, lean_object* v___y_927_){
_start:
{
size_t v_sz_boxed_928_; size_t v_i_boxed_929_; lean_object* v_res_930_; 
v_sz_boxed_928_ = lean_unbox_usize(v_sz_921_);
lean_dec(v_sz_921_);
v_i_boxed_929_ = lean_unbox_usize(v_i_922_);
lean_dec(v_i_922_);
v_res_930_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_IR_ToIR_lowerReturnValues_spec__1(v_val_918_, v_a_919_, v_as_920_, v_sz_boxed_928_, v_i_boxed_929_, v_bs_923_, v___y_924_, v___y_925_, v___y_926_);
lean_dec(v___y_926_);
lean_dec_ref(v___y_925_);
lean_dec(v___y_924_);
lean_dec_ref(v_as_920_);
lean_dec_ref(v_val_918_);
return v_res_930_;
}
}
static lean_object* _init_l_Lean_IR_ToIR_lowerReturnValues___closed__5(void){
_start:
{
lean_object* v___x_937_; lean_object* v___x_938_; lean_object* v___x_939_; lean_object* v___x_940_; lean_object* v___x_941_; lean_object* v___x_942_; 
v___x_937_ = ((lean_object*)(l_Lean_IR_ToIR_lowerReturnValues___closed__4));
v___x_938_ = lean_unsigned_to_nat(39u);
v___x_939_ = lean_unsigned_to_nat(109u);
v___x_940_ = ((lean_object*)(l_Lean_IR_ToIR_lowerReturnValues___closed__3));
v___x_941_ = ((lean_object*)(l_Lean_IR_ToIR_lowerReturnValues___closed__2));
v___x_942_ = l_mkPanicMessageWithDecl(v___x_941_, v___x_940_, v___x_939_, v___x_938_, v___x_937_);
return v___x_942_;
}
}
static lean_object* _init_l_Lean_IR_ToIR_lowerReturnValues___closed__6(void){
_start:
{
lean_object* v___x_943_; lean_object* v___x_944_; lean_object* v___x_945_; lean_object* v___x_946_; lean_object* v___x_947_; lean_object* v___x_948_; 
v___x_943_ = ((lean_object*)(l_Lean_IR_ToIR_lowerReturnValues___closed__4));
v___x_944_ = lean_unsigned_to_nat(45u);
v___x_945_ = lean_unsigned_to_nat(102u);
v___x_946_ = ((lean_object*)(l_Lean_IR_ToIR_lowerReturnValues___closed__3));
v___x_947_ = ((lean_object*)(l_Lean_IR_ToIR_lowerReturnValues___closed__2));
v___x_948_ = l_mkPanicMessageWithDecl(v___x_947_, v___x_946_, v___x_945_, v___x_944_, v___x_943_);
return v___x_948_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerReturnValues(lean_object* v_args_949_, lean_object* v_knownTag_x3f_950_, lean_object* v_a_951_, lean_object* v_a_952_, lean_object* v_a_953_){
_start:
{
lean_object* v___x_955_; lean_object* v___x_956_; lean_object* v_resultLayout_x3f_957_; lean_object* v___x_959_; uint8_t v_isShared_960_; uint8_t v_isSharedCheck_1050_; 
v___x_955_ = lean_box(0);
v___x_956_ = lean_st_ref_get(v_a_951_);
v_resultLayout_x3f_957_ = lean_ctor_get(v___x_956_, 0);
v_isSharedCheck_1050_ = !lean_is_exclusive(v___x_956_);
if (v_isSharedCheck_1050_ == 0)
{
lean_object* v_unused_1051_; lean_object* v_unused_1052_; lean_object* v_unused_1053_; lean_object* v_unused_1054_; 
v_unused_1051_ = lean_ctor_get(v___x_956_, 4);
lean_dec(v_unused_1051_);
v_unused_1052_ = lean_ctor_get(v___x_956_, 3);
lean_dec(v_unused_1052_);
v_unused_1053_ = lean_ctor_get(v___x_956_, 2);
lean_dec(v_unused_1053_);
v_unused_1054_ = lean_ctor_get(v___x_956_, 1);
lean_dec(v_unused_1054_);
v___x_959_ = v___x_956_;
v_isShared_960_ = v_isSharedCheck_1050_;
goto v_resetjp_958_;
}
else
{
lean_inc(v_resultLayout_x3f_957_);
lean_dec(v___x_956_);
v___x_959_ = lean_box(0);
v_isShared_960_ = v_isSharedCheck_1050_;
goto v_resetjp_958_;
}
v_resetjp_958_:
{
if (lean_obj_tag(v_resultLayout_x3f_957_) == 1)
{
lean_object* v_val_961_; lean_object* v___x_963_; uint8_t v_isShared_964_; uint8_t v_isSharedCheck_1047_; 
v_val_961_ = lean_ctor_get(v_resultLayout_x3f_957_, 0);
v_isSharedCheck_1047_ = !lean_is_exclusive(v_resultLayout_x3f_957_);
if (v_isSharedCheck_1047_ == 0)
{
v___x_963_ = v_resultLayout_x3f_957_;
v_isShared_964_ = v_isSharedCheck_1047_;
goto v_resetjp_962_;
}
else
{
lean_inc(v_val_961_);
lean_dec(v_resultLayout_x3f_957_);
v___x_963_ = lean_box(0);
v_isShared_964_ = v_isSharedCheck_1047_;
goto v_resetjp_962_;
}
v_resetjp_962_:
{
lean_object* v___x_965_; size_t v_sz_966_; size_t v___x_967_; lean_object* v___x_968_; 
lean_inc_ref(v_args_949_);
v___x_965_ = lean_array_pop(v_args_949_);
v_sz_966_ = lean_array_size(v___x_965_);
v___x_967_ = ((size_t)0ULL);
v___x_968_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerReturnValues_spec__0___redArg(v_sz_966_, v___x_967_, v___x_965_, v_a_951_);
if (lean_ptr_tag(v___x_968_) == 0)
{
if (lean_obj_tag(v_knownTag_x3f_950_) == 1)
{
lean_object* v_a_969_; lean_object* v_val_970_; lean_object* v___x_972_; uint8_t v_isShared_973_; uint8_t v_isSharedCheck_1005_; 
lean_dec_ref(v_args_949_);
v_a_969_ = lean_ctor_get(v___x_968_, 0);
lean_inc(v_a_969_);
lean_dec_ref_known(v___x_968_, 1);
v_val_970_ = lean_ctor_get(v_knownTag_x3f_950_, 0);
v_isSharedCheck_1005_ = !lean_is_exclusive(v_knownTag_x3f_950_);
if (v_isSharedCheck_1005_ == 0)
{
v___x_972_ = v_knownTag_x3f_950_;
v_isShared_973_ = v_isSharedCheck_1005_;
goto v_resetjp_971_;
}
else
{
lean_inc(v_val_970_);
lean_dec(v_knownTag_x3f_950_);
v___x_972_ = lean_box(0);
v_isShared_973_ = v_isSharedCheck_1005_;
goto v_resetjp_971_;
}
v_resetjp_971_:
{
lean_object* v_ctors_974_; lean_object* v_numObjs_975_; lean_object* v___x_977_; uint8_t v_isShared_978_; uint8_t v_isSharedCheck_1004_; 
v_ctors_974_ = lean_ctor_get(v_val_961_, 0);
v_numObjs_975_ = lean_ctor_get(v_val_961_, 1);
v_isSharedCheck_1004_ = !lean_is_exclusive(v_val_961_);
if (v_isSharedCheck_1004_ == 0)
{
v___x_977_ = v_val_961_;
v_isShared_978_ = v_isSharedCheck_1004_;
goto v_resetjp_976_;
}
else
{
lean_inc(v_numObjs_975_);
lean_inc(v_ctors_974_);
lean_dec(v_val_961_);
v___x_977_ = lean_box(0);
v_isShared_978_ = v_isSharedCheck_1004_;
goto v_resetjp_976_;
}
v_resetjp_976_:
{
lean_object* v___x_979_; lean_object* v___x_980_; lean_object* v___x_982_; 
v___x_979_ = lean_array_get(v___x_955_, v_ctors_974_, v_val_970_);
lean_dec_ref(v_ctors_974_);
v___x_980_ = lean_unsigned_to_nat(0u);
if (v_isShared_960_ == 0)
{
lean_ctor_set(v___x_959_, 4, v___x_980_);
lean_ctor_set(v___x_959_, 3, v___x_980_);
lean_ctor_set(v___x_959_, 2, v_numObjs_975_);
lean_ctor_set(v___x_959_, 1, v_val_970_);
lean_ctor_set(v___x_959_, 0, v___x_979_);
v___x_982_ = v___x_959_;
goto v_reusejp_981_;
}
else
{
lean_object* v_reuseFailAlloc_1003_; 
v_reuseFailAlloc_1003_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1003_, 0, v___x_979_);
lean_ctor_set(v_reuseFailAlloc_1003_, 1, v_val_970_);
lean_ctor_set(v_reuseFailAlloc_1003_, 2, v_numObjs_975_);
lean_ctor_set(v_reuseFailAlloc_1003_, 3, v___x_980_);
lean_ctor_set(v_reuseFailAlloc_1003_, 4, v___x_980_);
v___x_982_ = v_reuseFailAlloc_1003_;
goto v_reusejp_981_;
}
v_reusejp_981_:
{
lean_object* v___x_983_; lean_object* v_a_984_; lean_object* v___x_986_; uint8_t v_isShared_987_; uint8_t v_isSharedCheck_1002_; 
v___x_983_ = l_Lean_IR_ToIR_freshVar___redArg(v_a_951_);
v_a_984_ = lean_ctor_get(v___x_983_, 0);
v_isSharedCheck_1002_ = !lean_is_exclusive(v___x_983_);
if (v_isSharedCheck_1002_ == 0)
{
v___x_986_ = v___x_983_;
v_isShared_987_ = v_isSharedCheck_1002_;
goto v_resetjp_985_;
}
else
{
lean_inc(v_a_984_);
lean_dec(v___x_983_);
v___x_986_ = lean_box(0);
v_isShared_987_ = v_isSharedCheck_1002_;
goto v_resetjp_985_;
}
v_resetjp_985_:
{
lean_object* v___x_988_; lean_object* v___x_990_; 
v___x_988_ = lean_box(7);
if (v_isShared_978_ == 0)
{
lean_ctor_set(v___x_977_, 1, v_a_969_);
lean_ctor_set(v___x_977_, 0, v___x_982_);
v___x_990_ = v___x_977_;
goto v_reusejp_989_;
}
else
{
lean_object* v_reuseFailAlloc_1001_; 
v_reuseFailAlloc_1001_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1001_, 0, v___x_982_);
lean_ctor_set(v_reuseFailAlloc_1001_, 1, v_a_969_);
v___x_990_ = v_reuseFailAlloc_1001_;
goto v_reusejp_989_;
}
v_reusejp_989_:
{
lean_object* v___x_992_; 
lean_inc(v_a_984_);
if (v_isShared_973_ == 0)
{
lean_ctor_set_tag(v___x_972_, 0);
lean_ctor_set(v___x_972_, 0, v_a_984_);
v___x_992_ = v___x_972_;
goto v_reusejp_991_;
}
else
{
lean_object* v_reuseFailAlloc_1000_; 
v_reuseFailAlloc_1000_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1000_, 0, v_a_984_);
v___x_992_ = v_reuseFailAlloc_1000_;
goto v_reusejp_991_;
}
v_reusejp_991_:
{
lean_object* v___x_994_; 
if (v_isShared_964_ == 0)
{
lean_ctor_set_tag(v___x_963_, 10);
lean_ctor_set(v___x_963_, 0, v___x_992_);
v___x_994_ = v___x_963_;
goto v_reusejp_993_;
}
else
{
lean_object* v_reuseFailAlloc_999_; 
v_reuseFailAlloc_999_ = lean_alloc_ctor(10, 1, 0);
lean_ctor_set(v_reuseFailAlloc_999_, 0, v___x_992_);
v___x_994_ = v_reuseFailAlloc_999_;
goto v_reusejp_993_;
}
v_reusejp_993_:
{
lean_object* v___x_995_; lean_object* v___x_997_; 
v___x_995_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_995_, 0, v_a_984_);
lean_ctor_set(v___x_995_, 1, v___x_988_);
lean_ctor_set(v___x_995_, 2, v___x_990_);
lean_ctor_set(v___x_995_, 3, v___x_994_);
if (v_isShared_987_ == 0)
{
lean_ctor_set(v___x_986_, 0, v___x_995_);
v___x_997_ = v___x_986_;
goto v_reusejp_996_;
}
else
{
lean_object* v_reuseFailAlloc_998_; 
v_reuseFailAlloc_998_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_998_, 0, v___x_995_);
v___x_997_ = v_reuseFailAlloc_998_;
goto v_reusejp_996_;
}
v_reusejp_996_:
{
return v___x_997_;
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
lean_object* v_a_1006_; lean_object* v___x_1007_; lean_object* v___x_1008_; lean_object* v___x_1009_; lean_object* v___x_1010_; lean_object* v___x_1011_; lean_object* v___x_1012_; lean_object* v_a_1013_; 
lean_del_object(v___x_963_);
lean_del_object(v___x_959_);
lean_dec(v_knownTag_x3f_950_);
v_a_1006_ = lean_ctor_get(v___x_968_, 0);
lean_inc(v_a_1006_);
lean_dec_ref_known(v___x_968_, 1);
v___x_1007_ = lean_box(0);
v___x_1008_ = lean_array_get_size(v_args_949_);
v___x_1009_ = lean_unsigned_to_nat(1u);
v___x_1010_ = lean_nat_sub(v___x_1008_, v___x_1009_);
v___x_1011_ = lean_array_get(v___x_1007_, v_args_949_, v___x_1010_);
lean_dec(v___x_1010_);
lean_dec_ref(v_args_949_);
v___x_1012_ = l_Lean_IR_ToIR_lowerArg___redArg(v___x_1011_, v_a_951_);
lean_dec(v___x_1011_);
v_a_1013_ = lean_ctor_get(v___x_1012_, 0);
lean_inc(v_a_1013_);
lean_dec_ref(v___x_1012_);
if (lean_obj_tag(v_a_1013_) == 0)
{
lean_object* v_id_1014_; lean_object* v_ctors_1015_; size_t v_sz_1016_; lean_object* v___x_1017_; 
v_id_1014_ = lean_ctor_get(v_a_1013_, 0);
lean_inc(v_id_1014_);
lean_dec_ref_known(v_a_1013_, 1);
v_ctors_1015_ = lean_ctor_get(v_val_961_, 0);
lean_inc_ref_n(v_ctors_1015_, 2);
v_sz_1016_ = lean_array_size(v_ctors_1015_);
v___x_1017_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_IR_ToIR_lowerReturnValues_spec__1(v_val_961_, v_a_1006_, v_ctors_1015_, v_sz_1016_, v___x_967_, v_ctors_1015_, v_a_951_, v_a_952_, v_a_953_);
lean_dec_ref(v_ctors_1015_);
lean_dec(v_val_961_);
if (lean_ptr_tag(v___x_1017_) == 0)
{
lean_object* v_a_1018_; lean_object* v___x_1020_; uint8_t v_isShared_1021_; uint8_t v_isSharedCheck_1028_; 
v_a_1018_ = lean_ctor_get(v___x_1017_, 0);
v_isSharedCheck_1028_ = !lean_is_exclusive(v___x_1017_);
if (v_isSharedCheck_1028_ == 0)
{
v___x_1020_ = v___x_1017_;
v_isShared_1021_ = v_isSharedCheck_1028_;
goto v_resetjp_1019_;
}
else
{
lean_inc(v_a_1018_);
lean_dec(v___x_1017_);
v___x_1020_ = lean_box(0);
v_isShared_1021_ = v_isSharedCheck_1028_;
goto v_resetjp_1019_;
}
v_resetjp_1019_:
{
lean_object* v___x_1022_; lean_object* v___x_1023_; lean_object* v___x_1024_; lean_object* v___x_1026_; 
v___x_1022_ = ((lean_object*)(l_Lean_IR_ToIR_lowerReturnValues___closed__1));
v___x_1023_ = lean_box(1);
v___x_1024_ = lean_alloc_ctor(9, 4, 0);
lean_ctor_set(v___x_1024_, 0, v___x_1022_);
lean_ctor_set(v___x_1024_, 1, v_id_1014_);
lean_ctor_set(v___x_1024_, 2, v___x_1023_);
lean_ctor_set(v___x_1024_, 3, v_a_1018_);
if (v_isShared_1021_ == 0)
{
lean_ctor_set(v___x_1020_, 0, v___x_1024_);
v___x_1026_ = v___x_1020_;
goto v_reusejp_1025_;
}
else
{
lean_object* v_reuseFailAlloc_1027_; 
v_reuseFailAlloc_1027_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1027_, 0, v___x_1024_);
v___x_1026_ = v_reuseFailAlloc_1027_;
goto v_reusejp_1025_;
}
v_reusejp_1025_:
{
return v___x_1026_;
}
}
}
else
{
lean_object* v_a_1029_; lean_object* v___x_1031_; uint8_t v_isShared_1032_; uint8_t v_isSharedCheck_1036_; 
lean_dec(v_id_1014_);
v_a_1029_ = lean_ctor_get(v___x_1017_, 0);
v_isSharedCheck_1036_ = !lean_is_exclusive(v___x_1017_);
if (v_isSharedCheck_1036_ == 0)
{
v___x_1031_ = v___x_1017_;
v_isShared_1032_ = v_isSharedCheck_1036_;
goto v_resetjp_1030_;
}
else
{
lean_inc(v_a_1029_);
lean_dec(v___x_1017_);
v___x_1031_ = lean_box(0);
v_isShared_1032_ = v_isSharedCheck_1036_;
goto v_resetjp_1030_;
}
v_resetjp_1030_:
{
lean_object* v___x_1034_; 
if (v_isShared_1032_ == 0)
{
v___x_1034_ = v___x_1031_;
goto v_reusejp_1033_;
}
else
{
lean_object* v_reuseFailAlloc_1035_; 
v_reuseFailAlloc_1035_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1035_, 0, v_a_1029_);
v___x_1034_ = v_reuseFailAlloc_1035_;
goto v_reusejp_1033_;
}
v_reusejp_1033_:
{
return v___x_1034_;
}
}
}
}
else
{
lean_object* v___x_1037_; lean_object* v___x_1038_; 
lean_dec(v_a_1013_);
lean_dec(v_a_1006_);
lean_dec(v_val_961_);
v___x_1037_ = lean_obj_once(&l_Lean_IR_ToIR_lowerReturnValues___closed__5, &l_Lean_IR_ToIR_lowerReturnValues___closed__5_once, _init_l_Lean_IR_ToIR_lowerReturnValues___closed__5);
v___x_1038_ = l_panic___at___00Lean_IR_ToIR_lowerReturnValues_spec__2(v___x_1037_, v_a_951_, v_a_952_, v_a_953_);
return v___x_1038_;
}
}
}
else
{
lean_object* v_a_1039_; lean_object* v___x_1041_; uint8_t v_isShared_1042_; uint8_t v_isSharedCheck_1046_; 
lean_del_object(v___x_963_);
lean_dec(v_val_961_);
lean_del_object(v___x_959_);
lean_dec(v_knownTag_x3f_950_);
lean_dec_ref(v_args_949_);
v_a_1039_ = lean_ctor_get(v___x_968_, 0);
v_isSharedCheck_1046_ = !lean_is_exclusive(v___x_968_);
if (v_isSharedCheck_1046_ == 0)
{
v___x_1041_ = v___x_968_;
v_isShared_1042_ = v_isSharedCheck_1046_;
goto v_resetjp_1040_;
}
else
{
lean_inc(v_a_1039_);
lean_dec(v___x_968_);
v___x_1041_ = lean_box(0);
v_isShared_1042_ = v_isSharedCheck_1046_;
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
lean_object* v_reuseFailAlloc_1045_; 
v_reuseFailAlloc_1045_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1045_, 0, v_a_1039_);
v___x_1044_ = v_reuseFailAlloc_1045_;
goto v_reusejp_1043_;
}
v_reusejp_1043_:
{
return v___x_1044_;
}
}
}
}
}
else
{
lean_object* v___x_1048_; lean_object* v___x_1049_; 
lean_del_object(v___x_959_);
lean_dec(v_resultLayout_x3f_957_);
lean_dec(v_knownTag_x3f_950_);
lean_dec_ref(v_args_949_);
v___x_1048_ = lean_obj_once(&l_Lean_IR_ToIR_lowerReturnValues___closed__6, &l_Lean_IR_ToIR_lowerReturnValues___closed__6_once, _init_l_Lean_IR_ToIR_lowerReturnValues___closed__6);
v___x_1049_ = l_panic___at___00Lean_IR_ToIR_lowerReturnValues_spec__2(v___x_1048_, v_a_951_, v_a_952_, v_a_953_);
return v___x_1049_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerReturnValues___boxed(lean_object* v_args_1055_, lean_object* v_knownTag_x3f_1056_, lean_object* v_a_1057_, lean_object* v_a_1058_, lean_object* v_a_1059_, lean_object* v_a_1060_){
_start:
{
lean_object* v_res_1061_; 
v_res_1061_ = l_Lean_IR_ToIR_lowerReturnValues(v_args_1055_, v_knownTag_x3f_1056_, v_a_1057_, v_a_1058_, v_a_1059_);
lean_dec(v_a_1059_);
lean_dec_ref(v_a_1058_);
lean_dec(v_a_1057_);
return v_res_1061_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerReturnValues_spec__0(size_t v_sz_1062_, size_t v_i_1063_, lean_object* v_bs_1064_, lean_object* v___y_1065_, lean_object* v___y_1066_, lean_object* v___y_1067_){
_start:
{
lean_object* v___x_1069_; 
v___x_1069_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerReturnValues_spec__0___redArg(v_sz_1062_, v_i_1063_, v_bs_1064_, v___y_1065_);
return v___x_1069_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerReturnValues_spec__0___boxed(lean_object* v_sz_1070_, lean_object* v_i_1071_, lean_object* v_bs_1072_, lean_object* v___y_1073_, lean_object* v___y_1074_, lean_object* v___y_1075_, lean_object* v___y_1076_){
_start:
{
size_t v_sz_boxed_1077_; size_t v_i_boxed_1078_; lean_object* v_res_1079_; 
v_sz_boxed_1077_ = lean_unbox_usize(v_sz_1070_);
lean_dec(v_sz_1070_);
v_i_boxed_1078_ = lean_unbox_usize(v_i_1071_);
lean_dec(v_i_1071_);
v_res_1079_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerReturnValues_spec__0(v_sz_boxed_1077_, v_i_boxed_1078_, v_bs_1072_, v___y_1073_, v___y_1074_, v___y_1075_);
lean_dec(v___y_1075_);
lean_dec_ref(v___y_1074_);
lean_dec(v___y_1073_);
return v_res_1079_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_IR_ToIR_lowerReturnValues_spec__1_spec__1(lean_object* v_val_1080_, lean_object* v_a_1081_, lean_object* v_as_1082_, size_t v_sz_1083_, size_t v_i_1084_, lean_object* v_bs_1085_, lean_object* v___y_1086_, lean_object* v___y_1087_, lean_object* v___y_1088_){
_start:
{
lean_object* v___x_1090_; 
v___x_1090_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_IR_ToIR_lowerReturnValues_spec__1_spec__1___redArg(v_val_1080_, v_a_1081_, v_sz_1083_, v_i_1084_, v_bs_1085_, v___y_1086_);
return v___x_1090_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_IR_ToIR_lowerReturnValues_spec__1_spec__1___boxed(lean_object* v_val_1091_, lean_object* v_a_1092_, lean_object* v_as_1093_, lean_object* v_sz_1094_, lean_object* v_i_1095_, lean_object* v_bs_1096_, lean_object* v___y_1097_, lean_object* v___y_1098_, lean_object* v___y_1099_, lean_object* v___y_1100_){
_start:
{
size_t v_sz_boxed_1101_; size_t v_i_boxed_1102_; lean_object* v_res_1103_; 
v_sz_boxed_1101_ = lean_unbox_usize(v_sz_1094_);
lean_dec(v_sz_1094_);
v_i_boxed_1102_ = lean_unbox_usize(v_i_1095_);
lean_dec(v_i_1095_);
v_res_1103_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_IR_ToIR_lowerReturnValues_spec__1_spec__1(v_val_1091_, v_a_1092_, v_as_1093_, v_sz_boxed_1101_, v_i_boxed_1102_, v_bs_1096_, v___y_1097_, v___y_1098_, v___y_1099_);
lean_dec(v___y_1099_);
lean_dec_ref(v___y_1098_);
lean_dec(v___y_1097_);
lean_dec_ref(v_as_1093_);
lean_dec_ref(v_val_1091_);
return v_res_1103_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__3___redArg(lean_object* v_val_1104_, lean_object* v_a_1105_, size_t v_sz_1106_, size_t v_i_1107_, lean_object* v_bs_1108_, lean_object* v___y_1109_){
_start:
{
uint8_t v___x_1111_; 
v___x_1111_ = lean_usize_dec_lt(v_i_1107_, v_sz_1106_);
if (v___x_1111_ == 0)
{
lean_object* v___x_1112_; 
lean_dec(v_a_1105_);
v___x_1112_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1112_, 0, v_bs_1108_);
return v___x_1112_;
}
else
{
lean_object* v_v_1113_; lean_object* v___x_1114_; lean_object* v_bs_x27_1115_; lean_object* v___x_1116_; lean_object* v___x_1117_; 
v_v_1113_ = lean_array_uget(v_bs_1108_, v_i_1107_);
v___x_1114_ = lean_unsigned_to_nat(0u);
v_bs_x27_1115_ = lean_array_uset(v_bs_1108_, v_i_1107_, v___x_1114_);
v___x_1116_ = lean_usize_to_nat(v_i_1107_);
v___x_1117_ = l_Lean_IR_ToIR_freshVar___redArg(v___y_1109_);
if (lean_ptr_tag(v___x_1117_) == 0)
{
lean_object* v_a_1118_; lean_object* v_numObjs_1119_; lean_object* v___x_1120_; lean_object* v___x_1121_; lean_object* v___x_1122_; lean_object* v___x_1123_; lean_object* v___x_1124_; lean_object* v___x_1125_; lean_object* v___x_1126_; lean_object* v___x_1127_; lean_object* v___x_1128_; lean_object* v___x_1129_; lean_object* v___x_1130_; size_t v___x_1131_; size_t v___x_1132_; lean_object* v___x_1133_; 
v_a_1118_ = lean_ctor_get(v___x_1117_, 0);
lean_inc_n(v_a_1118_, 2);
lean_dec_ref_known(v___x_1117_, 1);
v_numObjs_1119_ = lean_ctor_get(v_val_1104_, 1);
lean_inc(v_numObjs_1119_);
lean_inc(v___x_1116_);
v___x_1120_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1120_, 0, v_v_1113_);
lean_ctor_set(v___x_1120_, 1, v___x_1116_);
lean_ctor_set(v___x_1120_, 2, v_numObjs_1119_);
lean_ctor_set(v___x_1120_, 3, v___x_1114_);
lean_ctor_set(v___x_1120_, 4, v___x_1114_);
v___x_1121_ = lean_box(1);
v___x_1122_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1122_, 0, v___x_1116_);
v___x_1123_ = lean_alloc_ctor(11, 1, 0);
lean_ctor_set(v___x_1123_, 0, v___x_1122_);
v___x_1124_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1124_, 0, v_a_1118_);
v___x_1125_ = lean_unsigned_to_nat(1u);
v___x_1126_ = lean_mk_empty_array_with_capacity(v___x_1125_);
v___x_1127_ = lean_array_push(v___x_1126_, v___x_1124_);
lean_inc(v_a_1105_);
v___x_1128_ = lean_alloc_ctor(11, 2, 0);
lean_ctor_set(v___x_1128_, 0, v_a_1105_);
lean_ctor_set(v___x_1128_, 1, v___x_1127_);
v___x_1129_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1129_, 0, v_a_1118_);
lean_ctor_set(v___x_1129_, 1, v___x_1121_);
lean_ctor_set(v___x_1129_, 2, v___x_1123_);
lean_ctor_set(v___x_1129_, 3, v___x_1128_);
v___x_1130_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1130_, 0, v___x_1120_);
lean_ctor_set(v___x_1130_, 1, v___x_1129_);
v___x_1131_ = ((size_t)1ULL);
v___x_1132_ = lean_usize_add(v_i_1107_, v___x_1131_);
v___x_1133_ = lean_array_uset(v_bs_x27_1115_, v_i_1107_, v___x_1130_);
v_i_1107_ = v___x_1132_;
v_bs_1108_ = v___x_1133_;
goto _start;
}
else
{
lean_object* v_a_1135_; lean_object* v___x_1137_; uint8_t v_isShared_1138_; uint8_t v_isSharedCheck_1142_; 
lean_dec(v___x_1116_);
lean_dec_ref(v_bs_x27_1115_);
lean_dec(v_v_1113_);
lean_dec(v_a_1105_);
v_a_1135_ = lean_ctor_get(v___x_1117_, 0);
v_isSharedCheck_1142_ = !lean_is_exclusive(v___x_1117_);
if (v_isSharedCheck_1142_ == 0)
{
v___x_1137_ = v___x_1117_;
v_isShared_1138_ = v_isSharedCheck_1142_;
goto v_resetjp_1136_;
}
else
{
lean_inc(v_a_1135_);
lean_dec(v___x_1117_);
v___x_1137_ = lean_box(0);
v_isShared_1138_ = v_isSharedCheck_1142_;
goto v_resetjp_1136_;
}
v_resetjp_1136_:
{
lean_object* v___x_1140_; 
if (v_isShared_1138_ == 0)
{
v___x_1140_ = v___x_1137_;
goto v_reusejp_1139_;
}
else
{
lean_object* v_reuseFailAlloc_1141_; 
v_reuseFailAlloc_1141_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1141_, 0, v_a_1135_);
v___x_1140_ = v_reuseFailAlloc_1141_;
goto v_reusejp_1139_;
}
v_reusejp_1139_:
{
return v___x_1140_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__3___redArg___boxed(lean_object* v_val_1143_, lean_object* v_a_1144_, lean_object* v_sz_1145_, lean_object* v_i_1146_, lean_object* v_bs_1147_, lean_object* v___y_1148_, lean_object* v___y_1149_){
_start:
{
size_t v_sz_boxed_1150_; size_t v_i_boxed_1151_; lean_object* v_res_1152_; 
v_sz_boxed_1150_ = lean_unbox_usize(v_sz_1145_);
lean_dec(v_sz_1145_);
v_i_boxed_1151_ = lean_unbox_usize(v_i_1146_);
lean_dec(v_i_1146_);
v_res_1152_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__3___redArg(v_val_1143_, v_a_1144_, v_sz_boxed_1150_, v_i_boxed_1151_, v_bs_1147_, v___y_1148_);
lean_dec(v___y_1148_);
lean_dec_ref(v_val_1143_);
return v_res_1152_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__2(lean_object* v_i_1153_, lean_object* v_continueLet_1154_, lean_object* v_var_1155_, lean_object* v___y_1156_, lean_object* v___y_1157_, lean_object* v___y_1158_){
_start:
{
lean_object* v___x_1160_; lean_object* v___x_1161_; 
v___x_1160_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_1160_, 0, v_i_1153_);
lean_ctor_set(v___x_1160_, 1, v_var_1155_);
lean_inc(v___y_1158_);
lean_inc_ref(v___y_1157_);
lean_inc(v___y_1156_);
v___x_1161_ = lean_apply_5(v_continueLet_1154_, v___x_1160_, v___y_1156_, v___y_1157_, v___y_1158_, lean_box(0));
return v___x_1161_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__2___boxed(lean_object* v_i_1162_, lean_object* v_continueLet_1163_, lean_object* v_var_1164_, lean_object* v___y_1165_, lean_object* v___y_1166_, lean_object* v___y_1167_, lean_object* v___y_1168_){
_start:
{
lean_object* v_res_1169_; 
v_res_1169_ = l_Lean_IR_ToIR_lowerLet___lam__2(v_i_1162_, v_continueLet_1163_, v_var_1164_, v___y_1165_, v___y_1166_, v___y_1167_);
lean_dec(v___y_1167_);
lean_dec_ref(v___y_1166_);
lean_dec(v___y_1165_);
return v_res_1169_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__3(lean_object* v_i_1170_, lean_object* v_continueLet_1171_, lean_object* v_var_1172_, lean_object* v___y_1173_, lean_object* v___y_1174_, lean_object* v___y_1175_){
_start:
{
lean_object* v___x_1177_; lean_object* v___x_1178_; 
v___x_1177_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1177_, 0, v_i_1170_);
lean_ctor_set(v___x_1177_, 1, v_var_1172_);
lean_inc(v___y_1175_);
lean_inc_ref(v___y_1174_);
lean_inc(v___y_1173_);
v___x_1178_ = lean_apply_5(v_continueLet_1171_, v___x_1177_, v___y_1173_, v___y_1174_, v___y_1175_, lean_box(0));
return v___x_1178_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__3___boxed(lean_object* v_i_1179_, lean_object* v_continueLet_1180_, lean_object* v_var_1181_, lean_object* v___y_1182_, lean_object* v___y_1183_, lean_object* v___y_1184_, lean_object* v___y_1185_){
_start:
{
lean_object* v_res_1186_; 
v_res_1186_ = l_Lean_IR_ToIR_lowerLet___lam__3(v_i_1179_, v_continueLet_1180_, v_var_1181_, v___y_1182_, v___y_1183_, v___y_1184_);
lean_dec(v___y_1184_);
lean_dec_ref(v___y_1183_);
lean_dec(v___y_1182_);
return v_res_1186_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__5(lean_object* v_n_1187_, lean_object* v_continueLet_1188_, lean_object* v_var_1189_, lean_object* v___y_1190_, lean_object* v___y_1191_, lean_object* v___y_1192_){
_start:
{
lean_object* v___x_1194_; lean_object* v___x_1195_; 
v___x_1194_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1194_, 0, v_n_1187_);
lean_ctor_set(v___x_1194_, 1, v_var_1189_);
lean_inc(v___y_1192_);
lean_inc_ref(v___y_1191_);
lean_inc(v___y_1190_);
v___x_1195_ = lean_apply_5(v_continueLet_1188_, v___x_1194_, v___y_1190_, v___y_1191_, v___y_1192_, lean_box(0));
return v___x_1195_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__5___boxed(lean_object* v_n_1196_, lean_object* v_continueLet_1197_, lean_object* v_var_1198_, lean_object* v___y_1199_, lean_object* v___y_1200_, lean_object* v___y_1201_, lean_object* v___y_1202_){
_start:
{
lean_object* v_res_1203_; 
v_res_1203_ = l_Lean_IR_ToIR_lowerLet___lam__5(v_n_1196_, v_continueLet_1197_, v_var_1198_, v___y_1199_, v___y_1200_, v___y_1201_);
lean_dec(v___y_1201_);
lean_dec_ref(v___y_1200_);
lean_dec(v___y_1199_);
return v_res_1203_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__4(lean_object* v_n_1204_, lean_object* v_offset_1205_, lean_object* v_continueLet_1206_, lean_object* v_var_1207_, lean_object* v___y_1208_, lean_object* v___y_1209_, lean_object* v___y_1210_){
_start:
{
lean_object* v___x_1212_; lean_object* v___x_1213_; 
v___x_1212_ = lean_alloc_ctor(5, 3, 0);
lean_ctor_set(v___x_1212_, 0, v_n_1204_);
lean_ctor_set(v___x_1212_, 1, v_offset_1205_);
lean_ctor_set(v___x_1212_, 2, v_var_1207_);
lean_inc(v___y_1210_);
lean_inc_ref(v___y_1209_);
lean_inc(v___y_1208_);
v___x_1213_ = lean_apply_5(v_continueLet_1206_, v___x_1212_, v___y_1208_, v___y_1209_, v___y_1210_, lean_box(0));
return v___x_1213_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__4___boxed(lean_object* v_n_1214_, lean_object* v_offset_1215_, lean_object* v_continueLet_1216_, lean_object* v_var_1217_, lean_object* v___y_1218_, lean_object* v___y_1219_, lean_object* v___y_1220_, lean_object* v___y_1221_){
_start:
{
lean_object* v_res_1222_; 
v_res_1222_ = l_Lean_IR_ToIR_lowerLet___lam__4(v_n_1214_, v_offset_1215_, v_continueLet_1216_, v_var_1217_, v___y_1218_, v___y_1219_, v___y_1220_);
lean_dec(v___y_1220_);
lean_dec_ref(v___y_1219_);
lean_dec(v___y_1218_);
return v_res_1222_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__7(lean_object* v_ty_1223_, lean_object* v_continueLet_1224_, lean_object* v_var_1225_, lean_object* v___y_1226_, lean_object* v___y_1227_, lean_object* v___y_1228_){
_start:
{
lean_object* v___x_1230_; lean_object* v___x_1231_; lean_object* v___x_1232_; 
v___x_1230_ = l_Lean_IR_toIRType(v_ty_1223_);
v___x_1231_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_1231_, 0, v___x_1230_);
lean_ctor_set(v___x_1231_, 1, v_var_1225_);
lean_inc(v___y_1228_);
lean_inc_ref(v___y_1227_);
lean_inc(v___y_1226_);
v___x_1232_ = lean_apply_5(v_continueLet_1224_, v___x_1231_, v___y_1226_, v___y_1227_, v___y_1228_, lean_box(0));
return v___x_1232_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__7___boxed(lean_object* v_ty_1233_, lean_object* v_continueLet_1234_, lean_object* v_var_1235_, lean_object* v___y_1236_, lean_object* v___y_1237_, lean_object* v___y_1238_, lean_object* v___y_1239_){
_start:
{
lean_object* v_res_1240_; 
v_res_1240_ = l_Lean_IR_ToIR_lowerLet___lam__7(v_ty_1233_, v_continueLet_1234_, v_var_1235_, v___y_1236_, v___y_1237_, v___y_1238_);
lean_dec(v___y_1238_);
lean_dec_ref(v___y_1237_);
lean_dec(v___y_1236_);
lean_dec_ref(v_ty_1233_);
return v_res_1240_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__6(lean_object* v_args_1241_, lean_object* v_i_1242_, uint8_t v_updateHeader_1243_, lean_object* v_continueLet_1244_, lean_object* v_var_1245_, lean_object* v___y_1246_, lean_object* v___y_1247_, lean_object* v___y_1248_){
_start:
{
size_t v_sz_1250_; size_t v___x_1251_; lean_object* v___x_1252_; 
v_sz_1250_ = lean_array_size(v_args_1241_);
v___x_1251_ = ((size_t)0ULL);
v___x_1252_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerReturnValues_spec__0___redArg(v_sz_1250_, v___x_1251_, v_args_1241_, v___y_1246_);
if (lean_ptr_tag(v___x_1252_) == 0)
{
lean_object* v_a_1253_; lean_object* v_name_1254_; lean_object* v_cidx_1255_; lean_object* v_size_1256_; lean_object* v_usize_1257_; lean_object* v_ssize_1258_; lean_object* v___x_1260_; uint8_t v_isShared_1261_; uint8_t v_isSharedCheck_1267_; 
v_a_1253_ = lean_ctor_get(v___x_1252_, 0);
lean_inc(v_a_1253_);
lean_dec_ref_known(v___x_1252_, 1);
v_name_1254_ = lean_ctor_get(v_i_1242_, 0);
v_cidx_1255_ = lean_ctor_get(v_i_1242_, 1);
v_size_1256_ = lean_ctor_get(v_i_1242_, 2);
v_usize_1257_ = lean_ctor_get(v_i_1242_, 3);
v_ssize_1258_ = lean_ctor_get(v_i_1242_, 4);
v_isSharedCheck_1267_ = !lean_is_exclusive(v_i_1242_);
if (v_isSharedCheck_1267_ == 0)
{
v___x_1260_ = v_i_1242_;
v_isShared_1261_ = v_isSharedCheck_1267_;
goto v_resetjp_1259_;
}
else
{
lean_inc(v_ssize_1258_);
lean_inc(v_usize_1257_);
lean_inc(v_size_1256_);
lean_inc(v_cidx_1255_);
lean_inc(v_name_1254_);
lean_dec(v_i_1242_);
v___x_1260_ = lean_box(0);
v_isShared_1261_ = v_isSharedCheck_1267_;
goto v_resetjp_1259_;
}
v_resetjp_1259_:
{
lean_object* v___x_1263_; 
if (v_isShared_1261_ == 0)
{
v___x_1263_ = v___x_1260_;
goto v_reusejp_1262_;
}
else
{
lean_object* v_reuseFailAlloc_1266_; 
v_reuseFailAlloc_1266_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1266_, 0, v_name_1254_);
lean_ctor_set(v_reuseFailAlloc_1266_, 1, v_cidx_1255_);
lean_ctor_set(v_reuseFailAlloc_1266_, 2, v_size_1256_);
lean_ctor_set(v_reuseFailAlloc_1266_, 3, v_usize_1257_);
lean_ctor_set(v_reuseFailAlloc_1266_, 4, v_ssize_1258_);
v___x_1263_ = v_reuseFailAlloc_1266_;
goto v_reusejp_1262_;
}
v_reusejp_1262_:
{
lean_object* v___x_1264_; lean_object* v___x_1265_; 
v___x_1264_ = lean_alloc_ctor(2, 3, 1);
lean_ctor_set(v___x_1264_, 0, v_var_1245_);
lean_ctor_set(v___x_1264_, 1, v___x_1263_);
lean_ctor_set(v___x_1264_, 2, v_a_1253_);
lean_ctor_set_uint8(v___x_1264_, sizeof(void*)*3, v_updateHeader_1243_);
lean_inc(v___y_1248_);
lean_inc_ref(v___y_1247_);
lean_inc(v___y_1246_);
v___x_1265_ = lean_apply_5(v_continueLet_1244_, v___x_1264_, v___y_1246_, v___y_1247_, v___y_1248_, lean_box(0));
return v___x_1265_;
}
}
}
else
{
lean_object* v_a_1268_; lean_object* v___x_1270_; uint8_t v_isShared_1271_; uint8_t v_isSharedCheck_1275_; 
lean_dec(v_var_1245_);
lean_dec_ref(v_continueLet_1244_);
lean_dec_ref(v_i_1242_);
v_a_1268_ = lean_ctor_get(v___x_1252_, 0);
v_isSharedCheck_1275_ = !lean_is_exclusive(v___x_1252_);
if (v_isSharedCheck_1275_ == 0)
{
v___x_1270_ = v___x_1252_;
v_isShared_1271_ = v_isSharedCheck_1275_;
goto v_resetjp_1269_;
}
else
{
lean_inc(v_a_1268_);
lean_dec(v___x_1252_);
v___x_1270_ = lean_box(0);
v_isShared_1271_ = v_isSharedCheck_1275_;
goto v_resetjp_1269_;
}
v_resetjp_1269_:
{
lean_object* v___x_1273_; 
if (v_isShared_1271_ == 0)
{
v___x_1273_ = v___x_1270_;
goto v_reusejp_1272_;
}
else
{
lean_object* v_reuseFailAlloc_1274_; 
v_reuseFailAlloc_1274_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1274_, 0, v_a_1268_);
v___x_1273_ = v_reuseFailAlloc_1274_;
goto v_reusejp_1272_;
}
v_reusejp_1272_:
{
return v___x_1273_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__6___boxed(lean_object* v_args_1276_, lean_object* v_i_1277_, lean_object* v_updateHeader_1278_, lean_object* v_continueLet_1279_, lean_object* v_var_1280_, lean_object* v___y_1281_, lean_object* v___y_1282_, lean_object* v___y_1283_, lean_object* v___y_1284_){
_start:
{
uint8_t v_updateHeader_13178__boxed_1285_; lean_object* v_res_1286_; 
v_updateHeader_13178__boxed_1285_ = lean_unbox(v_updateHeader_1278_);
v_res_1286_ = l_Lean_IR_ToIR_lowerLet___lam__6(v_args_1276_, v_i_1277_, v_updateHeader_13178__boxed_1285_, v_continueLet_1279_, v_var_1280_, v___y_1281_, v___y_1282_, v___y_1283_);
lean_dec(v___y_1283_);
lean_dec_ref(v___y_1282_);
lean_dec(v___y_1281_);
return v_res_1286_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__9(lean_object* v_continueLet_1287_, lean_object* v_var_1288_, lean_object* v___y_1289_, lean_object* v___y_1290_, lean_object* v___y_1291_){
_start:
{
lean_object* v___x_1293_; lean_object* v___x_1294_; 
v___x_1293_ = lean_alloc_ctor(12, 1, 0);
lean_ctor_set(v___x_1293_, 0, v_var_1288_);
lean_inc(v___y_1291_);
lean_inc_ref(v___y_1290_);
lean_inc(v___y_1289_);
v___x_1294_ = lean_apply_5(v_continueLet_1287_, v___x_1293_, v___y_1289_, v___y_1290_, v___y_1291_, lean_box(0));
return v___x_1294_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__9___boxed(lean_object* v_continueLet_1295_, lean_object* v_var_1296_, lean_object* v___y_1297_, lean_object* v___y_1298_, lean_object* v___y_1299_, lean_object* v___y_1300_){
_start:
{
lean_object* v_res_1301_; 
v_res_1301_ = l_Lean_IR_ToIR_lowerLet___lam__9(v_continueLet_1295_, v_var_1296_, v___y_1297_, v___y_1298_, v___y_1299_);
lean_dec(v___y_1299_);
lean_dec_ref(v___y_1298_);
lean_dec(v___y_1297_);
return v_res_1301_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__8(lean_object* v_continueLet_1302_, lean_object* v_var_1303_, lean_object* v___y_1304_, lean_object* v___y_1305_, lean_object* v___y_1306_){
_start:
{
lean_object* v___x_1308_; lean_object* v___x_1309_; 
v___x_1308_ = lean_alloc_ctor(10, 1, 0);
lean_ctor_set(v___x_1308_, 0, v_var_1303_);
lean_inc(v___y_1306_);
lean_inc_ref(v___y_1305_);
lean_inc(v___y_1304_);
v___x_1309_ = lean_apply_5(v_continueLet_1302_, v___x_1308_, v___y_1304_, v___y_1305_, v___y_1306_, lean_box(0));
return v___x_1309_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__8___boxed(lean_object* v_continueLet_1310_, lean_object* v_var_1311_, lean_object* v___y_1312_, lean_object* v___y_1313_, lean_object* v___y_1314_, lean_object* v___y_1315_){
_start:
{
lean_object* v_res_1316_; 
v_res_1316_ = l_Lean_IR_ToIR_lowerLet___lam__8(v_continueLet_1310_, v_var_1311_, v___y_1312_, v___y_1313_, v___y_1314_);
lean_dec(v___y_1314_);
lean_dec_ref(v___y_1313_);
lean_dec(v___y_1312_);
return v_res_1316_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__1(lean_object* v_args_1317_, lean_object* v_continueLet_1318_, lean_object* v_id_1319_, lean_object* v___y_1320_, lean_object* v___y_1321_, lean_object* v___y_1322_){
_start:
{
size_t v_sz_1324_; size_t v___x_1325_; lean_object* v___x_1326_; 
v_sz_1324_ = lean_array_size(v_args_1317_);
v___x_1325_ = ((size_t)0ULL);
v___x_1326_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerReturnValues_spec__0___redArg(v_sz_1324_, v___x_1325_, v_args_1317_, v___y_1320_);
if (lean_ptr_tag(v___x_1326_) == 0)
{
lean_object* v_a_1327_; lean_object* v___x_1328_; lean_object* v___x_1329_; 
v_a_1327_ = lean_ctor_get(v___x_1326_, 0);
lean_inc(v_a_1327_);
lean_dec_ref_known(v___x_1326_, 1);
v___x_1328_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1328_, 0, v_id_1319_);
lean_ctor_set(v___x_1328_, 1, v_a_1327_);
lean_inc(v___y_1322_);
lean_inc_ref(v___y_1321_);
lean_inc(v___y_1320_);
v___x_1329_ = lean_apply_5(v_continueLet_1318_, v___x_1328_, v___y_1320_, v___y_1321_, v___y_1322_, lean_box(0));
return v___x_1329_;
}
else
{
lean_object* v_a_1330_; lean_object* v___x_1332_; uint8_t v_isShared_1333_; uint8_t v_isSharedCheck_1337_; 
lean_dec(v_id_1319_);
lean_dec_ref(v_continueLet_1318_);
v_a_1330_ = lean_ctor_get(v___x_1326_, 0);
v_isSharedCheck_1337_ = !lean_is_exclusive(v___x_1326_);
if (v_isSharedCheck_1337_ == 0)
{
v___x_1332_ = v___x_1326_;
v_isShared_1333_ = v_isSharedCheck_1337_;
goto v_resetjp_1331_;
}
else
{
lean_inc(v_a_1330_);
lean_dec(v___x_1326_);
v___x_1332_ = lean_box(0);
v_isShared_1333_ = v_isSharedCheck_1337_;
goto v_resetjp_1331_;
}
v_resetjp_1331_:
{
lean_object* v___x_1335_; 
if (v_isShared_1333_ == 0)
{
v___x_1335_ = v___x_1332_;
goto v_reusejp_1334_;
}
else
{
lean_object* v_reuseFailAlloc_1336_; 
v_reuseFailAlloc_1336_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1336_, 0, v_a_1330_);
v___x_1335_ = v_reuseFailAlloc_1336_;
goto v_reusejp_1334_;
}
v_reusejp_1334_:
{
return v___x_1335_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__1___boxed(lean_object* v_args_1338_, lean_object* v_continueLet_1339_, lean_object* v_id_1340_, lean_object* v___y_1341_, lean_object* v___y_1342_, lean_object* v___y_1343_, lean_object* v___y_1344_){
_start:
{
lean_object* v_res_1345_; 
v_res_1345_ = l_Lean_IR_ToIR_lowerLet___lam__1(v_args_1338_, v_continueLet_1339_, v_id_1340_, v___y_1341_, v___y_1342_, v___y_1343_);
lean_dec(v___y_1343_);
lean_dec_ref(v___y_1342_);
lean_dec(v___y_1341_);
return v_res_1345_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_IR_ToIR_lowerCode_spec__4___redArg(lean_object* v_upperBound_1346_, lean_object* v_a_1347_, lean_object* v_a_1348_, uint8_t v___x_1349_, lean_object* v_a_1350_, lean_object* v_b_1351_){
_start:
{
uint8_t v___x_1353_; 
v___x_1353_ = lean_nat_dec_lt(v_a_1350_, v_upperBound_1346_);
if (v___x_1353_ == 0)
{
lean_object* v___x_1354_; 
lean_dec(v_a_1350_);
lean_dec(v_a_1348_);
v___x_1354_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1354_, 0, v_b_1351_);
return v___x_1354_;
}
else
{
lean_object* v___x_1355_; lean_object* v___x_1356_; lean_object* v_x_1357_; lean_object* v___x_1358_; lean_object* v___x_1359_; lean_object* v___x_1360_; lean_object* v___x_1361_; lean_object* v___x_1362_; lean_object* v___x_1363_; 
v___x_1355_ = l_Lean_IR_instInhabitedParam_default;
v___x_1356_ = lean_array_get_borrowed(v___x_1355_, v_a_1347_, v_a_1350_);
v_x_1357_ = lean_ctor_get(v___x_1356_, 0);
v___x_1358_ = lean_unsigned_to_nat(1u);
v___x_1359_ = lean_box(8);
lean_inc(v_a_1348_);
lean_inc(v_a_1350_);
v___x_1360_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_1360_, 0, v_a_1350_);
lean_ctor_set(v___x_1360_, 1, v_a_1348_);
lean_inc_n(v_x_1357_, 2);
v___x_1361_ = lean_alloc_ctor(6, 3, 2);
lean_ctor_set(v___x_1361_, 0, v_x_1357_);
lean_ctor_set(v___x_1361_, 1, v___x_1358_);
lean_ctor_set(v___x_1361_, 2, v_b_1351_);
lean_ctor_set_uint8(v___x_1361_, sizeof(void*)*3, v___x_1353_);
lean_ctor_set_uint8(v___x_1361_, sizeof(void*)*3 + 1, v___x_1349_);
v___x_1362_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1362_, 0, v_x_1357_);
lean_ctor_set(v___x_1362_, 1, v___x_1359_);
lean_ctor_set(v___x_1362_, 2, v___x_1360_);
lean_ctor_set(v___x_1362_, 3, v___x_1361_);
v___x_1363_ = lean_nat_add(v_a_1350_, v___x_1358_);
lean_dec(v_a_1350_);
v_a_1350_ = v___x_1363_;
v_b_1351_ = v___x_1362_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_IR_ToIR_lowerCode_spec__4___redArg___boxed(lean_object* v_upperBound_1365_, lean_object* v_a_1366_, lean_object* v_a_1367_, lean_object* v___x_1368_, lean_object* v_a_1369_, lean_object* v_b_1370_, lean_object* v___y_1371_){
_start:
{
uint8_t v___x_13313__boxed_1372_; lean_object* v_res_1373_; 
v___x_13313__boxed_1372_ = lean_unbox(v___x_1368_);
v_res_1373_ = l_WellFounded_opaqueFix_u2083___at___00Lean_IR_ToIR_lowerCode_spec__4___redArg(v_upperBound_1365_, v_a_1366_, v_a_1367_, v___x_13313__boxed_1372_, v_a_1369_, v_b_1370_);
lean_dec_ref(v_a_1366_);
lean_dec(v_upperBound_1365_);
return v_res_1373_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__1___redArg(size_t v_sz_1374_, size_t v_i_1375_, lean_object* v_bs_1376_, lean_object* v___y_1377_){
_start:
{
uint8_t v___x_1379_; 
v___x_1379_ = lean_usize_dec_lt(v_i_1375_, v_sz_1374_);
if (v___x_1379_ == 0)
{
lean_object* v___x_1380_; 
v___x_1380_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1380_, 0, v_bs_1376_);
return v___x_1380_;
}
else
{
lean_object* v_v_1381_; lean_object* v___x_1382_; lean_object* v_bs_x27_1383_; lean_object* v___x_1384_; 
v_v_1381_ = lean_array_uget(v_bs_1376_, v_i_1375_);
v___x_1382_ = lean_unsigned_to_nat(0u);
v_bs_x27_1383_ = lean_array_uset(v_bs_1376_, v_i_1375_, v___x_1382_);
v___x_1384_ = l_Lean_IR_ToIR_lowerParam___redArg(v_v_1381_, v___y_1377_);
if (lean_ptr_tag(v___x_1384_) == 0)
{
lean_object* v_a_1385_; size_t v___x_1386_; size_t v___x_1387_; lean_object* v___x_1388_; 
v_a_1385_ = lean_ctor_get(v___x_1384_, 0);
lean_inc(v_a_1385_);
lean_dec_ref_known(v___x_1384_, 1);
v___x_1386_ = ((size_t)1ULL);
v___x_1387_ = lean_usize_add(v_i_1375_, v___x_1386_);
v___x_1388_ = lean_array_uset(v_bs_x27_1383_, v_i_1375_, v_a_1385_);
v_i_1375_ = v___x_1387_;
v_bs_1376_ = v___x_1388_;
goto _start;
}
else
{
lean_object* v_a_1390_; lean_object* v___x_1392_; uint8_t v_isShared_1393_; uint8_t v_isSharedCheck_1397_; 
lean_dec_ref(v_bs_x27_1383_);
v_a_1390_ = lean_ctor_get(v___x_1384_, 0);
v_isSharedCheck_1397_ = !lean_is_exclusive(v___x_1384_);
if (v_isSharedCheck_1397_ == 0)
{
v___x_1392_ = v___x_1384_;
v_isShared_1393_ = v_isSharedCheck_1397_;
goto v_resetjp_1391_;
}
else
{
lean_inc(v_a_1390_);
lean_dec(v___x_1384_);
v___x_1392_ = lean_box(0);
v_isShared_1393_ = v_isSharedCheck_1397_;
goto v_resetjp_1391_;
}
v_resetjp_1391_:
{
lean_object* v___x_1395_; 
if (v_isShared_1393_ == 0)
{
v___x_1395_ = v___x_1392_;
goto v_reusejp_1394_;
}
else
{
lean_object* v_reuseFailAlloc_1396_; 
v_reuseFailAlloc_1396_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1396_, 0, v_a_1390_);
v___x_1395_ = v_reuseFailAlloc_1396_;
goto v_reusejp_1394_;
}
v_reusejp_1394_:
{
return v___x_1395_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__1___redArg___boxed(lean_object* v_sz_1398_, lean_object* v_i_1399_, lean_object* v_bs_1400_, lean_object* v___y_1401_, lean_object* v___y_1402_){
_start:
{
size_t v_sz_boxed_1403_; size_t v_i_boxed_1404_; lean_object* v_res_1405_; 
v_sz_boxed_1403_ = lean_unbox_usize(v_sz_1398_);
lean_dec(v_sz_1398_);
v_i_boxed_1404_ = lean_unbox_usize(v_i_1399_);
lean_dec(v_i_1399_);
v_res_1405_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__1___redArg(v_sz_boxed_1403_, v_i_boxed_1404_, v_bs_1400_, v___y_1401_);
lean_dec(v___y_1401_);
return v_res_1405_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__0(lean_object* v_fvarId_1406_, lean_object* v_k_1407_, lean_object* v_type_1408_, lean_object* v_e_1409_, lean_object* v___y_1410_, lean_object* v___y_1411_, lean_object* v___y_1412_){
_start:
{
lean_object* v___x_1414_; 
v___x_1414_ = l_Lean_IR_ToIR_bindVar___redArg(v_fvarId_1406_, v___y_1410_);
if (lean_ptr_tag(v___x_1414_) == 0)
{
lean_object* v_a_1415_; lean_object* v___x_1416_; 
v_a_1415_ = lean_ctor_get(v___x_1414_, 0);
lean_inc(v_a_1415_);
lean_dec_ref_known(v___x_1414_, 1);
v___x_1416_ = l_Lean_IR_ToIR_lowerCode(v_k_1407_, v___y_1410_, v___y_1411_, v___y_1412_);
if (lean_ptr_tag(v___x_1416_) == 0)
{
lean_object* v_a_1417_; lean_object* v___x_1419_; uint8_t v_isShared_1420_; uint8_t v_isSharedCheck_1425_; 
v_a_1417_ = lean_ctor_get(v___x_1416_, 0);
v_isSharedCheck_1425_ = !lean_is_exclusive(v___x_1416_);
if (v_isSharedCheck_1425_ == 0)
{
v___x_1419_ = v___x_1416_;
v_isShared_1420_ = v_isSharedCheck_1425_;
goto v_resetjp_1418_;
}
else
{
lean_inc(v_a_1417_);
lean_dec(v___x_1416_);
v___x_1419_ = lean_box(0);
v_isShared_1420_ = v_isSharedCheck_1425_;
goto v_resetjp_1418_;
}
v_resetjp_1418_:
{
lean_object* v___x_1421_; lean_object* v___x_1423_; 
v___x_1421_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1421_, 0, v_a_1415_);
lean_ctor_set(v___x_1421_, 1, v_type_1408_);
lean_ctor_set(v___x_1421_, 2, v_e_1409_);
lean_ctor_set(v___x_1421_, 3, v_a_1417_);
if (v_isShared_1420_ == 0)
{
lean_ctor_set(v___x_1419_, 0, v___x_1421_);
v___x_1423_ = v___x_1419_;
goto v_reusejp_1422_;
}
else
{
lean_object* v_reuseFailAlloc_1424_; 
v_reuseFailAlloc_1424_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1424_, 0, v___x_1421_);
v___x_1423_ = v_reuseFailAlloc_1424_;
goto v_reusejp_1422_;
}
v_reusejp_1422_:
{
return v___x_1423_;
}
}
}
else
{
lean_dec(v_a_1415_);
lean_dec_ref(v_e_1409_);
lean_dec(v_type_1408_);
return v___x_1416_;
}
}
else
{
lean_object* v_a_1426_; lean_object* v___x_1428_; uint8_t v_isShared_1429_; uint8_t v_isSharedCheck_1433_; 
lean_dec_ref(v_e_1409_);
lean_dec(v_type_1408_);
lean_dec_ref(v_k_1407_);
v_a_1426_ = lean_ctor_get(v___x_1414_, 0);
v_isSharedCheck_1433_ = !lean_is_exclusive(v___x_1414_);
if (v_isSharedCheck_1433_ == 0)
{
v___x_1428_ = v___x_1414_;
v_isShared_1429_ = v_isSharedCheck_1433_;
goto v_resetjp_1427_;
}
else
{
lean_inc(v_a_1426_);
lean_dec(v___x_1414_);
v___x_1428_ = lean_box(0);
v_isShared_1429_ = v_isSharedCheck_1433_;
goto v_resetjp_1427_;
}
v_resetjp_1427_:
{
lean_object* v___x_1431_; 
if (v_isShared_1429_ == 0)
{
v___x_1431_ = v___x_1428_;
goto v_reusejp_1430_;
}
else
{
lean_object* v_reuseFailAlloc_1432_; 
v_reuseFailAlloc_1432_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1432_, 0, v_a_1426_);
v___x_1431_ = v_reuseFailAlloc_1432_;
goto v_reusejp_1430_;
}
v_reusejp_1430_:
{
return v___x_1431_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__0___boxed(lean_object* v_fvarId_1434_, lean_object* v_k_1435_, lean_object* v_type_1436_, lean_object* v_e_1437_, lean_object* v___y_1438_, lean_object* v___y_1439_, lean_object* v___y_1440_, lean_object* v___y_1441_){
_start:
{
lean_object* v_res_1442_; 
v_res_1442_ = l_Lean_IR_ToIR_lowerLet___lam__0(v_fvarId_1434_, v_k_1435_, v_type_1436_, v_e_1437_, v___y_1438_, v___y_1439_, v___y_1440_);
lean_dec(v___y_1440_);
lean_dec_ref(v___y_1439_);
lean_dec(v___y_1438_);
return v_res_1442_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_withGetFVarValue(lean_object* v_decl_1443_, lean_object* v_k_1444_, lean_object* v_fvarId_1445_, lean_object* v_f_1446_, lean_object* v_a_1447_, lean_object* v_a_1448_, lean_object* v_a_1449_){
_start:
{
lean_object* v___x_1451_; 
v___x_1451_ = l_Lean_IR_ToIR_getFVarValue___redArg(v_fvarId_1445_, v_a_1447_);
if (lean_ptr_tag(v___x_1451_) == 0)
{
lean_object* v_a_1452_; 
v_a_1452_ = lean_ctor_get(v___x_1451_, 0);
lean_inc(v_a_1452_);
lean_dec_ref_known(v___x_1451_, 1);
if (!lean_is_scalar(v_a_1452_))
{
lean_object* v_id_1453_; lean_object* v___x_1454_; 
lean_dec_ref(v_k_1444_);
lean_dec_ref(v_decl_1443_);
v_id_1453_ = lean_ctor_get(v_a_1452_, 0);
lean_inc(v_id_1453_);
lean_dec_ref_known(v_a_1452_, 1);
lean_inc(v_a_1449_);
lean_inc_ref(v_a_1448_);
lean_inc(v_a_1447_);
v___x_1454_ = lean_apply_5(v_f_1446_, v_id_1453_, v_a_1447_, v_a_1448_, v_a_1449_, lean_box(0));
return v___x_1454_;
}
else
{
lean_object* v___x_1455_; 
lean_dec_ref(v_f_1446_);
v___x_1455_ = l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_mkErased___redArg(v_decl_1443_, v_k_1444_, v_a_1447_, v_a_1448_, v_a_1449_);
return v___x_1455_;
}
}
else
{
lean_object* v_a_1456_; lean_object* v___x_1458_; uint8_t v_isShared_1459_; uint8_t v_isSharedCheck_1463_; 
lean_dec_ref(v_f_1446_);
lean_dec_ref(v_k_1444_);
lean_dec_ref(v_decl_1443_);
v_a_1456_ = lean_ctor_get(v___x_1451_, 0);
v_isSharedCheck_1463_ = !lean_is_exclusive(v___x_1451_);
if (v_isSharedCheck_1463_ == 0)
{
v___x_1458_ = v___x_1451_;
v_isShared_1459_ = v_isSharedCheck_1463_;
goto v_resetjp_1457_;
}
else
{
lean_inc(v_a_1456_);
lean_dec(v___x_1451_);
v___x_1458_ = lean_box(0);
v_isShared_1459_ = v_isSharedCheck_1463_;
goto v_resetjp_1457_;
}
v_resetjp_1457_:
{
lean_object* v___x_1461_; 
if (v_isShared_1459_ == 0)
{
v___x_1461_ = v___x_1458_;
goto v_reusejp_1460_;
}
else
{
lean_object* v_reuseFailAlloc_1462_; 
v_reuseFailAlloc_1462_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1462_, 0, v_a_1456_);
v___x_1461_ = v_reuseFailAlloc_1462_;
goto v_reusejp_1460_;
}
v_reusejp_1460_:
{
return v___x_1461_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet(lean_object* v_decl_1464_, lean_object* v_k_1465_, lean_object* v_a_1466_, lean_object* v_a_1467_, lean_object* v_a_1468_){
_start:
{
lean_object* v_fvarId_1470_; lean_object* v_type_1471_; lean_object* v_value_1472_; lean_object* v_type_1473_; lean_object* v_continueLet_1474_; 
v_fvarId_1470_ = lean_ctor_get(v_decl_1464_, 0);
v_type_1471_ = lean_ctor_get(v_decl_1464_, 2);
v_value_1472_ = lean_ctor_get(v_decl_1464_, 3);
lean_inc(v_value_1472_);
v_type_1473_ = l_Lean_IR_toIRType(v_type_1471_);
lean_inc(v_type_1473_);
lean_inc_ref(v_k_1465_);
lean_inc(v_fvarId_1470_);
v_continueLet_1474_ = lean_alloc_closure((void*)(l_Lean_IR_ToIR_lowerLet___lam__0___boxed), 8, 3);
lean_closure_set(v_continueLet_1474_, 0, v_fvarId_1470_);
lean_closure_set(v_continueLet_1474_, 1, v_k_1465_);
lean_closure_set(v_continueLet_1474_, 2, v_type_1473_);
switch(lean_obj_tag(v_value_1472_))
{
case 0:
{
lean_object* v_value_1475_; lean_object* v___x_1477_; uint8_t v_isShared_1478_; uint8_t v_isSharedCheck_1485_; 
lean_inc(v_fvarId_1470_);
lean_dec_ref(v_continueLet_1474_);
lean_dec_ref(v_decl_1464_);
v_value_1475_ = lean_ctor_get(v_value_1472_, 0);
v_isSharedCheck_1485_ = !lean_is_exclusive(v_value_1472_);
if (v_isSharedCheck_1485_ == 0)
{
v___x_1477_ = v_value_1472_;
v_isShared_1478_ = v_isSharedCheck_1485_;
goto v_resetjp_1476_;
}
else
{
lean_inc(v_value_1475_);
lean_dec(v_value_1472_);
v___x_1477_ = lean_box(0);
v_isShared_1478_ = v_isSharedCheck_1485_;
goto v_resetjp_1476_;
}
v_resetjp_1476_:
{
lean_object* v___x_1479_; lean_object* v_fst_1480_; lean_object* v___x_1482_; 
v___x_1479_ = l_Lean_IR_ToIR_lowerLitValue(v_value_1475_);
v_fst_1480_ = lean_ctor_get(v___x_1479_, 0);
lean_inc(v_fst_1480_);
lean_dec_ref(v___x_1479_);
if (v_isShared_1478_ == 0)
{
lean_ctor_set_tag(v___x_1477_, 11);
lean_ctor_set(v___x_1477_, 0, v_fst_1480_);
v___x_1482_ = v___x_1477_;
goto v_reusejp_1481_;
}
else
{
lean_object* v_reuseFailAlloc_1484_; 
v_reuseFailAlloc_1484_ = lean_alloc_ctor(11, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1484_, 0, v_fst_1480_);
v___x_1482_ = v_reuseFailAlloc_1484_;
goto v_reusejp_1481_;
}
v_reusejp_1481_:
{
lean_object* v___x_1483_; 
v___x_1483_ = l_Lean_IR_ToIR_lowerLet___lam__0(v_fvarId_1470_, v_k_1465_, v_type_1473_, v___x_1482_, v_a_1466_, v_a_1467_, v_a_1468_);
return v___x_1483_;
}
}
}
case 1:
{
lean_object* v___x_1486_; 
lean_dec_ref(v_continueLet_1474_);
lean_dec(v_type_1473_);
v___x_1486_ = l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_mkErased___redArg(v_decl_1464_, v_k_1465_, v_a_1466_, v_a_1467_, v_a_1468_);
return v___x_1486_;
}
case 4:
{
lean_object* v_fvarId_1487_; lean_object* v_args_1488_; lean_object* v___f_1489_; lean_object* v___x_1490_; 
lean_dec(v_type_1473_);
v_fvarId_1487_ = lean_ctor_get(v_value_1472_, 0);
lean_inc(v_fvarId_1487_);
v_args_1488_ = lean_ctor_get(v_value_1472_, 1);
lean_inc_ref(v_args_1488_);
lean_dec_ref_known(v_value_1472_, 2);
v___f_1489_ = lean_alloc_closure((void*)(l_Lean_IR_ToIR_lowerLet___lam__1___boxed), 7, 2);
lean_closure_set(v___f_1489_, 0, v_args_1488_);
lean_closure_set(v___f_1489_, 1, v_continueLet_1474_);
v___x_1490_ = l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_withGetFVarValue(v_decl_1464_, v_k_1465_, v_fvarId_1487_, v___f_1489_, v_a_1466_, v_a_1467_, v_a_1468_);
lean_dec(v_fvarId_1487_);
return v___x_1490_;
}
case 5:
{
lean_object* v_i_1491_; lean_object* v_args_1492_; lean_object* v___x_1494_; uint8_t v_isShared_1495_; uint8_t v_isSharedCheck_1524_; 
lean_inc(v_fvarId_1470_);
lean_dec_ref(v_continueLet_1474_);
lean_dec_ref(v_decl_1464_);
v_i_1491_ = lean_ctor_get(v_value_1472_, 0);
v_args_1492_ = lean_ctor_get(v_value_1472_, 1);
v_isSharedCheck_1524_ = !lean_is_exclusive(v_value_1472_);
if (v_isSharedCheck_1524_ == 0)
{
v___x_1494_ = v_value_1472_;
v_isShared_1495_ = v_isSharedCheck_1524_;
goto v_resetjp_1493_;
}
else
{
lean_inc(v_args_1492_);
lean_inc(v_i_1491_);
lean_dec(v_value_1472_);
v___x_1494_ = lean_box(0);
v_isShared_1495_ = v_isSharedCheck_1524_;
goto v_resetjp_1493_;
}
v_resetjp_1493_:
{
size_t v_sz_1496_; size_t v___x_1497_; lean_object* v___x_1498_; 
v_sz_1496_ = lean_array_size(v_args_1492_);
v___x_1497_ = ((size_t)0ULL);
v___x_1498_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerReturnValues_spec__0___redArg(v_sz_1496_, v___x_1497_, v_args_1492_, v_a_1466_);
if (lean_ptr_tag(v___x_1498_) == 0)
{
lean_object* v_a_1499_; lean_object* v_name_1500_; lean_object* v_cidx_1501_; lean_object* v_size_1502_; lean_object* v_usize_1503_; lean_object* v_ssize_1504_; lean_object* v___x_1506_; uint8_t v_isShared_1507_; uint8_t v_isSharedCheck_1515_; 
v_a_1499_ = lean_ctor_get(v___x_1498_, 0);
lean_inc(v_a_1499_);
lean_dec_ref_known(v___x_1498_, 1);
v_name_1500_ = lean_ctor_get(v_i_1491_, 0);
v_cidx_1501_ = lean_ctor_get(v_i_1491_, 1);
v_size_1502_ = lean_ctor_get(v_i_1491_, 2);
v_usize_1503_ = lean_ctor_get(v_i_1491_, 3);
v_ssize_1504_ = lean_ctor_get(v_i_1491_, 4);
v_isSharedCheck_1515_ = !lean_is_exclusive(v_i_1491_);
if (v_isSharedCheck_1515_ == 0)
{
v___x_1506_ = v_i_1491_;
v_isShared_1507_ = v_isSharedCheck_1515_;
goto v_resetjp_1505_;
}
else
{
lean_inc(v_ssize_1504_);
lean_inc(v_usize_1503_);
lean_inc(v_size_1502_);
lean_inc(v_cidx_1501_);
lean_inc(v_name_1500_);
lean_dec(v_i_1491_);
v___x_1506_ = lean_box(0);
v_isShared_1507_ = v_isSharedCheck_1515_;
goto v_resetjp_1505_;
}
v_resetjp_1505_:
{
lean_object* v___x_1509_; 
if (v_isShared_1507_ == 0)
{
v___x_1509_ = v___x_1506_;
goto v_reusejp_1508_;
}
else
{
lean_object* v_reuseFailAlloc_1514_; 
v_reuseFailAlloc_1514_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1514_, 0, v_name_1500_);
lean_ctor_set(v_reuseFailAlloc_1514_, 1, v_cidx_1501_);
lean_ctor_set(v_reuseFailAlloc_1514_, 2, v_size_1502_);
lean_ctor_set(v_reuseFailAlloc_1514_, 3, v_usize_1503_);
lean_ctor_set(v_reuseFailAlloc_1514_, 4, v_ssize_1504_);
v___x_1509_ = v_reuseFailAlloc_1514_;
goto v_reusejp_1508_;
}
v_reusejp_1508_:
{
lean_object* v___x_1511_; 
if (v_isShared_1495_ == 0)
{
lean_ctor_set_tag(v___x_1494_, 0);
lean_ctor_set(v___x_1494_, 1, v_a_1499_);
lean_ctor_set(v___x_1494_, 0, v___x_1509_);
v___x_1511_ = v___x_1494_;
goto v_reusejp_1510_;
}
else
{
lean_object* v_reuseFailAlloc_1513_; 
v_reuseFailAlloc_1513_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1513_, 0, v___x_1509_);
lean_ctor_set(v_reuseFailAlloc_1513_, 1, v_a_1499_);
v___x_1511_ = v_reuseFailAlloc_1513_;
goto v_reusejp_1510_;
}
v_reusejp_1510_:
{
lean_object* v___x_1512_; 
v___x_1512_ = l_Lean_IR_ToIR_lowerLet___lam__0(v_fvarId_1470_, v_k_1465_, v_type_1473_, v___x_1511_, v_a_1466_, v_a_1467_, v_a_1468_);
return v___x_1512_;
}
}
}
}
else
{
lean_object* v_a_1516_; lean_object* v___x_1518_; uint8_t v_isShared_1519_; uint8_t v_isSharedCheck_1523_; 
lean_del_object(v___x_1494_);
lean_dec_ref(v_i_1491_);
lean_dec(v_type_1473_);
lean_dec(v_fvarId_1470_);
lean_dec_ref(v_k_1465_);
v_a_1516_ = lean_ctor_get(v___x_1498_, 0);
v_isSharedCheck_1523_ = !lean_is_exclusive(v___x_1498_);
if (v_isSharedCheck_1523_ == 0)
{
v___x_1518_ = v___x_1498_;
v_isShared_1519_ = v_isSharedCheck_1523_;
goto v_resetjp_1517_;
}
else
{
lean_inc(v_a_1516_);
lean_dec(v___x_1498_);
v___x_1518_ = lean_box(0);
v_isShared_1519_ = v_isSharedCheck_1523_;
goto v_resetjp_1517_;
}
v_resetjp_1517_:
{
lean_object* v___x_1521_; 
if (v_isShared_1519_ == 0)
{
v___x_1521_ = v___x_1518_;
goto v_reusejp_1520_;
}
else
{
lean_object* v_reuseFailAlloc_1522_; 
v_reuseFailAlloc_1522_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1522_, 0, v_a_1516_);
v___x_1521_ = v_reuseFailAlloc_1522_;
goto v_reusejp_1520_;
}
v_reusejp_1520_:
{
return v___x_1521_;
}
}
}
}
}
case 6:
{
lean_object* v_i_1525_; lean_object* v_var_1526_; lean_object* v___f_1527_; lean_object* v___x_1528_; 
lean_dec(v_type_1473_);
v_i_1525_ = lean_ctor_get(v_value_1472_, 0);
lean_inc(v_i_1525_);
v_var_1526_ = lean_ctor_get(v_value_1472_, 1);
lean_inc(v_var_1526_);
lean_dec_ref_known(v_value_1472_, 2);
v___f_1527_ = lean_alloc_closure((void*)(l_Lean_IR_ToIR_lowerLet___lam__2___boxed), 7, 2);
lean_closure_set(v___f_1527_, 0, v_i_1525_);
lean_closure_set(v___f_1527_, 1, v_continueLet_1474_);
v___x_1528_ = l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_withGetFVarValue(v_decl_1464_, v_k_1465_, v_var_1526_, v___f_1527_, v_a_1466_, v_a_1467_, v_a_1468_);
lean_dec(v_var_1526_);
return v___x_1528_;
}
case 7:
{
lean_object* v_i_1529_; lean_object* v_var_1530_; lean_object* v___f_1531_; lean_object* v___x_1532_; 
lean_dec(v_type_1473_);
v_i_1529_ = lean_ctor_get(v_value_1472_, 0);
lean_inc(v_i_1529_);
v_var_1530_ = lean_ctor_get(v_value_1472_, 1);
lean_inc(v_var_1530_);
lean_dec_ref_known(v_value_1472_, 2);
v___f_1531_ = lean_alloc_closure((void*)(l_Lean_IR_ToIR_lowerLet___lam__3___boxed), 7, 2);
lean_closure_set(v___f_1531_, 0, v_i_1529_);
lean_closure_set(v___f_1531_, 1, v_continueLet_1474_);
v___x_1532_ = l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_withGetFVarValue(v_decl_1464_, v_k_1465_, v_var_1530_, v___f_1531_, v_a_1466_, v_a_1467_, v_a_1468_);
lean_dec(v_var_1530_);
return v___x_1532_;
}
case 8:
{
lean_object* v_n_1533_; lean_object* v_offset_1534_; lean_object* v_var_1535_; lean_object* v___f_1536_; lean_object* v___x_1537_; 
lean_dec(v_type_1473_);
v_n_1533_ = lean_ctor_get(v_value_1472_, 0);
lean_inc(v_n_1533_);
v_offset_1534_ = lean_ctor_get(v_value_1472_, 1);
lean_inc(v_offset_1534_);
v_var_1535_ = lean_ctor_get(v_value_1472_, 2);
lean_inc(v_var_1535_);
lean_dec_ref_known(v_value_1472_, 3);
v___f_1536_ = lean_alloc_closure((void*)(l_Lean_IR_ToIR_lowerLet___lam__4___boxed), 8, 3);
lean_closure_set(v___f_1536_, 0, v_n_1533_);
lean_closure_set(v___f_1536_, 1, v_offset_1534_);
lean_closure_set(v___f_1536_, 2, v_continueLet_1474_);
v___x_1537_ = l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_withGetFVarValue(v_decl_1464_, v_k_1465_, v_var_1535_, v___f_1536_, v_a_1466_, v_a_1467_, v_a_1468_);
lean_dec(v_var_1535_);
return v___x_1537_;
}
case 9:
{
lean_object* v_fn_1538_; lean_object* v_args_1539_; size_t v_sz_1540_; size_t v___x_1541_; lean_object* v___x_1542_; 
lean_inc(v_fvarId_1470_);
lean_dec_ref(v_continueLet_1474_);
lean_dec_ref(v_decl_1464_);
v_fn_1538_ = lean_ctor_get(v_value_1472_, 0);
lean_inc(v_fn_1538_);
v_args_1539_ = lean_ctor_get(v_value_1472_, 1);
lean_inc_ref(v_args_1539_);
lean_dec_ref_known(v_value_1472_, 2);
v_sz_1540_ = lean_array_size(v_args_1539_);
v___x_1541_ = ((size_t)0ULL);
v___x_1542_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerReturnValues_spec__0___redArg(v_sz_1540_, v___x_1541_, v_args_1539_, v_a_1466_);
if (lean_ptr_tag(v___x_1542_) == 0)
{
lean_object* v_a_1543_; lean_object* v___x_1544_; 
v_a_1543_ = lean_ctor_get(v___x_1542_, 0);
lean_inc(v_a_1543_);
lean_dec_ref_known(v___x_1542_, 1);
v___x_1544_ = l_Lean_IR_ToIR_getDeclModule___redArg(v_fn_1538_, v_a_1468_);
if (lean_ptr_tag(v___x_1544_) == 0)
{
lean_object* v_a_1545_; lean_object* v___x_1546_; lean_object* v___x_1547_; 
v_a_1545_ = lean_ctor_get(v___x_1544_, 0);
lean_inc(v_a_1545_);
lean_dec_ref_known(v___x_1544_, 1);
v___x_1546_ = lean_alloc_ctor(6, 3, 0);
lean_ctor_set(v___x_1546_, 0, v_fn_1538_);
lean_ctor_set(v___x_1546_, 1, v_a_1543_);
lean_ctor_set(v___x_1546_, 2, v_a_1545_);
v___x_1547_ = l_Lean_IR_ToIR_lowerLet___lam__0(v_fvarId_1470_, v_k_1465_, v_type_1473_, v___x_1546_, v_a_1466_, v_a_1467_, v_a_1468_);
return v___x_1547_;
}
else
{
lean_object* v_a_1548_; lean_object* v___x_1550_; uint8_t v_isShared_1551_; uint8_t v_isSharedCheck_1555_; 
lean_dec(v_a_1543_);
lean_dec(v_fn_1538_);
lean_dec(v_type_1473_);
lean_dec(v_fvarId_1470_);
lean_dec_ref(v_k_1465_);
v_a_1548_ = lean_ctor_get(v___x_1544_, 0);
v_isSharedCheck_1555_ = !lean_is_exclusive(v___x_1544_);
if (v_isSharedCheck_1555_ == 0)
{
v___x_1550_ = v___x_1544_;
v_isShared_1551_ = v_isSharedCheck_1555_;
goto v_resetjp_1549_;
}
else
{
lean_inc(v_a_1548_);
lean_dec(v___x_1544_);
v___x_1550_ = lean_box(0);
v_isShared_1551_ = v_isSharedCheck_1555_;
goto v_resetjp_1549_;
}
v_resetjp_1549_:
{
lean_object* v___x_1553_; 
if (v_isShared_1551_ == 0)
{
v___x_1553_ = v___x_1550_;
goto v_reusejp_1552_;
}
else
{
lean_object* v_reuseFailAlloc_1554_; 
v_reuseFailAlloc_1554_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1554_, 0, v_a_1548_);
v___x_1553_ = v_reuseFailAlloc_1554_;
goto v_reusejp_1552_;
}
v_reusejp_1552_:
{
return v___x_1553_;
}
}
}
}
else
{
lean_object* v_a_1556_; lean_object* v___x_1558_; uint8_t v_isShared_1559_; uint8_t v_isSharedCheck_1563_; 
lean_dec(v_fn_1538_);
lean_dec(v_type_1473_);
lean_dec(v_fvarId_1470_);
lean_dec_ref(v_k_1465_);
v_a_1556_ = lean_ctor_get(v___x_1542_, 0);
v_isSharedCheck_1563_ = !lean_is_exclusive(v___x_1542_);
if (v_isSharedCheck_1563_ == 0)
{
v___x_1558_ = v___x_1542_;
v_isShared_1559_ = v_isSharedCheck_1563_;
goto v_resetjp_1557_;
}
else
{
lean_inc(v_a_1556_);
lean_dec(v___x_1542_);
v___x_1558_ = lean_box(0);
v_isShared_1559_ = v_isSharedCheck_1563_;
goto v_resetjp_1557_;
}
v_resetjp_1557_:
{
lean_object* v___x_1561_; 
if (v_isShared_1559_ == 0)
{
v___x_1561_ = v___x_1558_;
goto v_reusejp_1560_;
}
else
{
lean_object* v_reuseFailAlloc_1562_; 
v_reuseFailAlloc_1562_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1562_, 0, v_a_1556_);
v___x_1561_ = v_reuseFailAlloc_1562_;
goto v_reusejp_1560_;
}
v_reusejp_1560_:
{
return v___x_1561_;
}
}
}
}
case 10:
{
lean_object* v_fn_1564_; lean_object* v_args_1565_; size_t v_sz_1566_; size_t v___x_1567_; lean_object* v___x_1568_; 
lean_inc(v_fvarId_1470_);
lean_dec_ref(v_continueLet_1474_);
lean_dec_ref(v_decl_1464_);
v_fn_1564_ = lean_ctor_get(v_value_1472_, 0);
lean_inc(v_fn_1564_);
v_args_1565_ = lean_ctor_get(v_value_1472_, 1);
lean_inc_ref(v_args_1565_);
lean_dec_ref_known(v_value_1472_, 2);
v_sz_1566_ = lean_array_size(v_args_1565_);
v___x_1567_ = ((size_t)0ULL);
v___x_1568_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerReturnValues_spec__0___redArg(v_sz_1566_, v___x_1567_, v_args_1565_, v_a_1466_);
if (lean_ptr_tag(v___x_1568_) == 0)
{
lean_object* v_a_1569_; lean_object* v___x_1570_; 
v_a_1569_ = lean_ctor_get(v___x_1568_, 0);
lean_inc(v_a_1569_);
lean_dec_ref_known(v___x_1568_, 1);
v___x_1570_ = l_Lean_IR_ToIR_getDeclModule___redArg(v_fn_1564_, v_a_1468_);
if (lean_ptr_tag(v___x_1570_) == 0)
{
lean_object* v_a_1571_; lean_object* v___x_1572_; lean_object* v___x_1573_; 
v_a_1571_ = lean_ctor_get(v___x_1570_, 0);
lean_inc(v_a_1571_);
lean_dec_ref_known(v___x_1570_, 1);
v___x_1572_ = lean_alloc_ctor(7, 3, 0);
lean_ctor_set(v___x_1572_, 0, v_fn_1564_);
lean_ctor_set(v___x_1572_, 1, v_a_1569_);
lean_ctor_set(v___x_1572_, 2, v_a_1571_);
v___x_1573_ = l_Lean_IR_ToIR_lowerLet___lam__0(v_fvarId_1470_, v_k_1465_, v_type_1473_, v___x_1572_, v_a_1466_, v_a_1467_, v_a_1468_);
return v___x_1573_;
}
else
{
lean_object* v_a_1574_; lean_object* v___x_1576_; uint8_t v_isShared_1577_; uint8_t v_isSharedCheck_1581_; 
lean_dec(v_a_1569_);
lean_dec(v_fn_1564_);
lean_dec(v_type_1473_);
lean_dec(v_fvarId_1470_);
lean_dec_ref(v_k_1465_);
v_a_1574_ = lean_ctor_get(v___x_1570_, 0);
v_isSharedCheck_1581_ = !lean_is_exclusive(v___x_1570_);
if (v_isSharedCheck_1581_ == 0)
{
v___x_1576_ = v___x_1570_;
v_isShared_1577_ = v_isSharedCheck_1581_;
goto v_resetjp_1575_;
}
else
{
lean_inc(v_a_1574_);
lean_dec(v___x_1570_);
v___x_1576_ = lean_box(0);
v_isShared_1577_ = v_isSharedCheck_1581_;
goto v_resetjp_1575_;
}
v_resetjp_1575_:
{
lean_object* v___x_1579_; 
if (v_isShared_1577_ == 0)
{
v___x_1579_ = v___x_1576_;
goto v_reusejp_1578_;
}
else
{
lean_object* v_reuseFailAlloc_1580_; 
v_reuseFailAlloc_1580_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1580_, 0, v_a_1574_);
v___x_1579_ = v_reuseFailAlloc_1580_;
goto v_reusejp_1578_;
}
v_reusejp_1578_:
{
return v___x_1579_;
}
}
}
}
else
{
lean_object* v_a_1582_; lean_object* v___x_1584_; uint8_t v_isShared_1585_; uint8_t v_isSharedCheck_1589_; 
lean_dec(v_fn_1564_);
lean_dec(v_type_1473_);
lean_dec(v_fvarId_1470_);
lean_dec_ref(v_k_1465_);
v_a_1582_ = lean_ctor_get(v___x_1568_, 0);
v_isSharedCheck_1589_ = !lean_is_exclusive(v___x_1568_);
if (v_isSharedCheck_1589_ == 0)
{
v___x_1584_ = v___x_1568_;
v_isShared_1585_ = v_isSharedCheck_1589_;
goto v_resetjp_1583_;
}
else
{
lean_inc(v_a_1582_);
lean_dec(v___x_1568_);
v___x_1584_ = lean_box(0);
v_isShared_1585_ = v_isSharedCheck_1589_;
goto v_resetjp_1583_;
}
v_resetjp_1583_:
{
lean_object* v___x_1587_; 
if (v_isShared_1585_ == 0)
{
v___x_1587_ = v___x_1584_;
goto v_reusejp_1586_;
}
else
{
lean_object* v_reuseFailAlloc_1588_; 
v_reuseFailAlloc_1588_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1588_, 0, v_a_1582_);
v___x_1587_ = v_reuseFailAlloc_1588_;
goto v_reusejp_1586_;
}
v_reusejp_1586_:
{
return v___x_1587_;
}
}
}
}
case 11:
{
lean_object* v_n_1590_; lean_object* v_var_1591_; lean_object* v___f_1592_; lean_object* v___x_1593_; 
lean_dec(v_type_1473_);
v_n_1590_ = lean_ctor_get(v_value_1472_, 0);
lean_inc(v_n_1590_);
v_var_1591_ = lean_ctor_get(v_value_1472_, 1);
lean_inc(v_var_1591_);
lean_dec_ref_known(v_value_1472_, 2);
v___f_1592_ = lean_alloc_closure((void*)(l_Lean_IR_ToIR_lowerLet___lam__5___boxed), 7, 2);
lean_closure_set(v___f_1592_, 0, v_n_1590_);
lean_closure_set(v___f_1592_, 1, v_continueLet_1474_);
v___x_1593_ = l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_withGetFVarValue(v_decl_1464_, v_k_1465_, v_var_1591_, v___f_1592_, v_a_1466_, v_a_1467_, v_a_1468_);
lean_dec(v_var_1591_);
return v___x_1593_;
}
case 12:
{
lean_object* v_var_1594_; lean_object* v_i_1595_; uint8_t v_updateHeader_1596_; lean_object* v_args_1597_; lean_object* v___x_1598_; lean_object* v___f_1599_; lean_object* v___x_1600_; 
lean_dec(v_type_1473_);
v_var_1594_ = lean_ctor_get(v_value_1472_, 0);
lean_inc(v_var_1594_);
v_i_1595_ = lean_ctor_get(v_value_1472_, 1);
lean_inc_ref(v_i_1595_);
v_updateHeader_1596_ = lean_ctor_get_uint8(v_value_1472_, sizeof(void*)*3);
v_args_1597_ = lean_ctor_get(v_value_1472_, 2);
lean_inc_ref(v_args_1597_);
lean_dec_ref_known(v_value_1472_, 3);
v___x_1598_ = lean_box(v_updateHeader_1596_);
v___f_1599_ = lean_alloc_closure((void*)(l_Lean_IR_ToIR_lowerLet___lam__6___boxed), 9, 4);
lean_closure_set(v___f_1599_, 0, v_args_1597_);
lean_closure_set(v___f_1599_, 1, v_i_1595_);
lean_closure_set(v___f_1599_, 2, v___x_1598_);
lean_closure_set(v___f_1599_, 3, v_continueLet_1474_);
v___x_1600_ = l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_withGetFVarValue(v_decl_1464_, v_k_1465_, v_var_1594_, v___f_1599_, v_a_1466_, v_a_1467_, v_a_1468_);
lean_dec(v_var_1594_);
return v___x_1600_;
}
case 13:
{
lean_object* v_ty_1601_; lean_object* v_fvarId_1602_; lean_object* v___f_1603_; lean_object* v___x_1604_; 
lean_dec(v_type_1473_);
v_ty_1601_ = lean_ctor_get(v_value_1472_, 0);
lean_inc_ref(v_ty_1601_);
v_fvarId_1602_ = lean_ctor_get(v_value_1472_, 1);
lean_inc(v_fvarId_1602_);
lean_dec_ref_known(v_value_1472_, 2);
v___f_1603_ = lean_alloc_closure((void*)(l_Lean_IR_ToIR_lowerLet___lam__7___boxed), 7, 2);
lean_closure_set(v___f_1603_, 0, v_ty_1601_);
lean_closure_set(v___f_1603_, 1, v_continueLet_1474_);
v___x_1604_ = l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_withGetFVarValue(v_decl_1464_, v_k_1465_, v_fvarId_1602_, v___f_1603_, v_a_1466_, v_a_1467_, v_a_1468_);
lean_dec(v_fvarId_1602_);
return v___x_1604_;
}
case 14:
{
lean_object* v_fvarId_1605_; lean_object* v___f_1606_; lean_object* v___x_1607_; 
lean_dec(v_type_1473_);
v_fvarId_1605_ = lean_ctor_get(v_value_1472_, 0);
lean_inc(v_fvarId_1605_);
lean_dec_ref_known(v_value_1472_, 1);
v___f_1606_ = lean_alloc_closure((void*)(l_Lean_IR_ToIR_lowerLet___lam__8___boxed), 6, 1);
lean_closure_set(v___f_1606_, 0, v_continueLet_1474_);
v___x_1607_ = l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_withGetFVarValue(v_decl_1464_, v_k_1465_, v_fvarId_1605_, v___f_1606_, v_a_1466_, v_a_1467_, v_a_1468_);
lean_dec(v_fvarId_1605_);
return v___x_1607_;
}
case 15:
{
lean_object* v_fvarId_1608_; lean_object* v___f_1609_; lean_object* v___x_1610_; 
lean_dec(v_type_1473_);
v_fvarId_1608_ = lean_ctor_get(v_value_1472_, 0);
lean_inc(v_fvarId_1608_);
lean_dec_ref_known(v_value_1472_, 1);
v___f_1609_ = lean_alloc_closure((void*)(l_Lean_IR_ToIR_lowerLet___lam__9___boxed), 6, 1);
lean_closure_set(v___f_1609_, 0, v_continueLet_1474_);
v___x_1610_ = l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_withGetFVarValue(v_decl_1464_, v_k_1465_, v_fvarId_1608_, v___f_1609_, v_a_1466_, v_a_1467_, v_a_1468_);
lean_dec(v_fvarId_1608_);
return v___x_1610_;
}
default: LEAN_UNREACHABLE();
}
}
}
static lean_object* _init_l_Lean_IR_ToIR_lowerCode___closed__2(void){
_start:
{
lean_object* v___x_1613_; lean_object* v___x_1614_; lean_object* v___x_1615_; lean_object* v___x_1616_; lean_object* v___x_1617_; lean_object* v___x_1618_; 
v___x_1613_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__1));
v___x_1614_ = lean_unsigned_to_nat(15u);
v___x_1615_ = lean_unsigned_to_nat(186u);
v___x_1616_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__0));
v___x_1617_ = ((lean_object*)(l_Lean_IR_ToIR_lowerReturnValues___closed__2));
v___x_1618_ = l_mkPanicMessageWithDecl(v___x_1617_, v___x_1616_, v___x_1615_, v___x_1614_, v___x_1613_);
return v___x_1618_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerAlt(lean_object* v_a_1619_, lean_object* v_a_1620_, lean_object* v_a_1621_, lean_object* v_a_1622_){
_start:
{
if (lean_ptr_tag(v_a_1619_) == 1)
{
lean_object* v_info_1624_; lean_object* v_code_1625_; lean_object* v___x_1627_; uint8_t v_isShared_1628_; uint8_t v_isSharedCheck_1661_; 
v_info_1624_ = lean_ctor_get(v_a_1619_, 0);
v_code_1625_ = lean_ctor_get(v_a_1619_, 1);
v_isSharedCheck_1661_ = !lean_is_exclusive(v_a_1619_);
if (v_isSharedCheck_1661_ == 0)
{
v___x_1627_ = v_a_1619_;
v_isShared_1628_ = v_isSharedCheck_1661_;
goto v_resetjp_1626_;
}
else
{
lean_inc(v_code_1625_);
lean_inc(v_info_1624_);
lean_dec(v_a_1619_);
v___x_1627_ = lean_box(0);
v_isShared_1628_ = v_isSharedCheck_1661_;
goto v_resetjp_1626_;
}
v_resetjp_1626_:
{
lean_object* v___x_1629_; 
v___x_1629_ = l_Lean_IR_ToIR_lowerCode(v_code_1625_, v_a_1620_, v_a_1621_, v_a_1622_);
if (lean_ptr_tag(v___x_1629_) == 0)
{
lean_object* v_a_1630_; lean_object* v___x_1632_; uint8_t v_isShared_1633_; uint8_t v_isSharedCheck_1652_; 
v_a_1630_ = lean_ctor_get(v___x_1629_, 0);
v_isSharedCheck_1652_ = !lean_is_exclusive(v___x_1629_);
if (v_isSharedCheck_1652_ == 0)
{
v___x_1632_ = v___x_1629_;
v_isShared_1633_ = v_isSharedCheck_1652_;
goto v_resetjp_1631_;
}
else
{
lean_inc(v_a_1630_);
lean_dec(v___x_1629_);
v___x_1632_ = lean_box(0);
v_isShared_1633_ = v_isSharedCheck_1652_;
goto v_resetjp_1631_;
}
v_resetjp_1631_:
{
lean_object* v_name_1634_; lean_object* v_cidx_1635_; lean_object* v_size_1636_; lean_object* v_usize_1637_; lean_object* v_ssize_1638_; lean_object* v___x_1640_; uint8_t v_isShared_1641_; uint8_t v_isSharedCheck_1651_; 
v_name_1634_ = lean_ctor_get(v_info_1624_, 0);
v_cidx_1635_ = lean_ctor_get(v_info_1624_, 1);
v_size_1636_ = lean_ctor_get(v_info_1624_, 2);
v_usize_1637_ = lean_ctor_get(v_info_1624_, 3);
v_ssize_1638_ = lean_ctor_get(v_info_1624_, 4);
v_isSharedCheck_1651_ = !lean_is_exclusive(v_info_1624_);
if (v_isSharedCheck_1651_ == 0)
{
v___x_1640_ = v_info_1624_;
v_isShared_1641_ = v_isSharedCheck_1651_;
goto v_resetjp_1639_;
}
else
{
lean_inc(v_ssize_1638_);
lean_inc(v_usize_1637_);
lean_inc(v_size_1636_);
lean_inc(v_cidx_1635_);
lean_inc(v_name_1634_);
lean_dec(v_info_1624_);
v___x_1640_ = lean_box(0);
v_isShared_1641_ = v_isSharedCheck_1651_;
goto v_resetjp_1639_;
}
v_resetjp_1639_:
{
lean_object* v___x_1643_; 
if (v_isShared_1641_ == 0)
{
v___x_1643_ = v___x_1640_;
goto v_reusejp_1642_;
}
else
{
lean_object* v_reuseFailAlloc_1650_; 
v_reuseFailAlloc_1650_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1650_, 0, v_name_1634_);
lean_ctor_set(v_reuseFailAlloc_1650_, 1, v_cidx_1635_);
lean_ctor_set(v_reuseFailAlloc_1650_, 2, v_size_1636_);
lean_ctor_set(v_reuseFailAlloc_1650_, 3, v_usize_1637_);
lean_ctor_set(v_reuseFailAlloc_1650_, 4, v_ssize_1638_);
v___x_1643_ = v_reuseFailAlloc_1650_;
goto v_reusejp_1642_;
}
v_reusejp_1642_:
{
lean_object* v___x_1645_; 
if (v_isShared_1628_ == 0)
{
lean_ctor_set_tag(v___x_1627_, 0);
lean_ctor_set(v___x_1627_, 1, v_a_1630_);
lean_ctor_set(v___x_1627_, 0, v___x_1643_);
v___x_1645_ = v___x_1627_;
goto v_reusejp_1644_;
}
else
{
lean_object* v_reuseFailAlloc_1649_; 
v_reuseFailAlloc_1649_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1649_, 0, v___x_1643_);
lean_ctor_set(v_reuseFailAlloc_1649_, 1, v_a_1630_);
v___x_1645_ = v_reuseFailAlloc_1649_;
goto v_reusejp_1644_;
}
v_reusejp_1644_:
{
lean_object* v___x_1647_; 
if (v_isShared_1633_ == 0)
{
lean_ctor_set(v___x_1632_, 0, v___x_1645_);
v___x_1647_ = v___x_1632_;
goto v_reusejp_1646_;
}
else
{
lean_object* v_reuseFailAlloc_1648_; 
v_reuseFailAlloc_1648_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1648_, 0, v___x_1645_);
v___x_1647_ = v_reuseFailAlloc_1648_;
goto v_reusejp_1646_;
}
v_reusejp_1646_:
{
return v___x_1647_;
}
}
}
}
}
}
else
{
lean_object* v_a_1653_; lean_object* v___x_1655_; uint8_t v_isShared_1656_; uint8_t v_isSharedCheck_1660_; 
lean_del_object(v___x_1627_);
lean_dec_ref(v_info_1624_);
v_a_1653_ = lean_ctor_get(v___x_1629_, 0);
v_isSharedCheck_1660_ = !lean_is_exclusive(v___x_1629_);
if (v_isSharedCheck_1660_ == 0)
{
v___x_1655_ = v___x_1629_;
v_isShared_1656_ = v_isSharedCheck_1660_;
goto v_resetjp_1654_;
}
else
{
lean_inc(v_a_1653_);
lean_dec(v___x_1629_);
v___x_1655_ = lean_box(0);
v_isShared_1656_ = v_isSharedCheck_1660_;
goto v_resetjp_1654_;
}
v_resetjp_1654_:
{
lean_object* v___x_1658_; 
if (v_isShared_1656_ == 0)
{
v___x_1658_ = v___x_1655_;
goto v_reusejp_1657_;
}
else
{
lean_object* v_reuseFailAlloc_1659_; 
v_reuseFailAlloc_1659_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1659_, 0, v_a_1653_);
v___x_1658_ = v_reuseFailAlloc_1659_;
goto v_reusejp_1657_;
}
v_reusejp_1657_:
{
return v___x_1658_;
}
}
}
}
}
else
{
lean_object* v_code_1662_; lean_object* v___x_1664_; uint8_t v_isShared_1665_; uint8_t v_isSharedCheck_1686_; 
v_code_1662_ = lean_ctor_get(v_a_1619_, 0);
v_isSharedCheck_1686_ = !lean_is_exclusive(v_a_1619_);
if (v_isSharedCheck_1686_ == 0)
{
v___x_1664_ = v_a_1619_;
v_isShared_1665_ = v_isSharedCheck_1686_;
goto v_resetjp_1663_;
}
else
{
lean_inc(v_code_1662_);
lean_dec(v_a_1619_);
v___x_1664_ = lean_box(0);
v_isShared_1665_ = v_isSharedCheck_1686_;
goto v_resetjp_1663_;
}
v_resetjp_1663_:
{
lean_object* v___x_1666_; 
v___x_1666_ = l_Lean_IR_ToIR_lowerCode(v_code_1662_, v_a_1620_, v_a_1621_, v_a_1622_);
if (lean_ptr_tag(v___x_1666_) == 0)
{
lean_object* v_a_1667_; lean_object* v___x_1669_; uint8_t v_isShared_1670_; uint8_t v_isSharedCheck_1677_; 
v_a_1667_ = lean_ctor_get(v___x_1666_, 0);
v_isSharedCheck_1677_ = !lean_is_exclusive(v___x_1666_);
if (v_isSharedCheck_1677_ == 0)
{
v___x_1669_ = v___x_1666_;
v_isShared_1670_ = v_isSharedCheck_1677_;
goto v_resetjp_1668_;
}
else
{
lean_inc(v_a_1667_);
lean_dec(v___x_1666_);
v___x_1669_ = lean_box(0);
v_isShared_1670_ = v_isSharedCheck_1677_;
goto v_resetjp_1668_;
}
v_resetjp_1668_:
{
lean_object* v___x_1672_; 
if (v_isShared_1665_ == 0)
{
lean_ctor_set_tag(v___x_1664_, 1);
lean_ctor_set(v___x_1664_, 0, v_a_1667_);
v___x_1672_ = v___x_1664_;
goto v_reusejp_1671_;
}
else
{
lean_object* v_reuseFailAlloc_1676_; 
v_reuseFailAlloc_1676_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1676_, 0, v_a_1667_);
v___x_1672_ = v_reuseFailAlloc_1676_;
goto v_reusejp_1671_;
}
v_reusejp_1671_:
{
lean_object* v___x_1674_; 
if (v_isShared_1670_ == 0)
{
lean_ctor_set(v___x_1669_, 0, v___x_1672_);
v___x_1674_ = v___x_1669_;
goto v_reusejp_1673_;
}
else
{
lean_object* v_reuseFailAlloc_1675_; 
v_reuseFailAlloc_1675_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1675_, 0, v___x_1672_);
v___x_1674_ = v_reuseFailAlloc_1675_;
goto v_reusejp_1673_;
}
v_reusejp_1673_:
{
return v___x_1674_;
}
}
}
}
else
{
lean_object* v_a_1678_; lean_object* v___x_1680_; uint8_t v_isShared_1681_; uint8_t v_isSharedCheck_1685_; 
lean_del_object(v___x_1664_);
v_a_1678_ = lean_ctor_get(v___x_1666_, 0);
v_isSharedCheck_1685_ = !lean_is_exclusive(v___x_1666_);
if (v_isSharedCheck_1685_ == 0)
{
v___x_1680_ = v___x_1666_;
v_isShared_1681_ = v_isSharedCheck_1685_;
goto v_resetjp_1679_;
}
else
{
lean_inc(v_a_1678_);
lean_dec(v___x_1666_);
v___x_1680_ = lean_box(0);
v_isShared_1681_ = v_isSharedCheck_1685_;
goto v_resetjp_1679_;
}
v_resetjp_1679_:
{
lean_object* v___x_1683_; 
if (v_isShared_1681_ == 0)
{
v___x_1683_ = v___x_1680_;
goto v_reusejp_1682_;
}
else
{
lean_object* v_reuseFailAlloc_1684_; 
v_reuseFailAlloc_1684_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1684_, 0, v_a_1678_);
v___x_1683_ = v_reuseFailAlloc_1684_;
goto v_reusejp_1682_;
}
v_reusejp_1682_:
{
return v___x_1683_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__2(size_t v_sz_1687_, size_t v_i_1688_, lean_object* v_bs_1689_, lean_object* v___y_1690_, lean_object* v___y_1691_, lean_object* v___y_1692_){
_start:
{
uint8_t v___x_1694_; 
v___x_1694_ = lean_usize_dec_lt(v_i_1688_, v_sz_1687_);
if (v___x_1694_ == 0)
{
lean_object* v___x_1695_; 
v___x_1695_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1695_, 0, v_bs_1689_);
return v___x_1695_;
}
else
{
lean_object* v_v_1696_; lean_object* v___x_1697_; lean_object* v_bs_x27_1698_; lean_object* v___x_1699_; 
v_v_1696_ = lean_array_uget(v_bs_1689_, v_i_1688_);
v___x_1697_ = lean_unsigned_to_nat(0u);
v_bs_x27_1698_ = lean_array_uset(v_bs_1689_, v_i_1688_, v___x_1697_);
v___x_1699_ = l_Lean_IR_ToIR_lowerAlt(v_v_1696_, v___y_1690_, v___y_1691_, v___y_1692_);
if (lean_ptr_tag(v___x_1699_) == 0)
{
lean_object* v_a_1700_; size_t v___x_1701_; size_t v___x_1702_; lean_object* v___x_1703_; 
v_a_1700_ = lean_ctor_get(v___x_1699_, 0);
lean_inc(v_a_1700_);
lean_dec_ref_known(v___x_1699_, 1);
v___x_1701_ = ((size_t)1ULL);
v___x_1702_ = lean_usize_add(v_i_1688_, v___x_1701_);
v___x_1703_ = lean_array_uset(v_bs_x27_1698_, v_i_1688_, v_a_1700_);
v_i_1688_ = v___x_1702_;
v_bs_1689_ = v___x_1703_;
goto _start;
}
else
{
lean_object* v_a_1705_; lean_object* v___x_1707_; uint8_t v_isShared_1708_; uint8_t v_isSharedCheck_1712_; 
lean_dec_ref(v_bs_x27_1698_);
v_a_1705_ = lean_ctor_get(v___x_1699_, 0);
v_isSharedCheck_1712_ = !lean_is_exclusive(v___x_1699_);
if (v_isSharedCheck_1712_ == 0)
{
v___x_1707_ = v___x_1699_;
v_isShared_1708_ = v_isSharedCheck_1712_;
goto v_resetjp_1706_;
}
else
{
lean_inc(v_a_1705_);
lean_dec(v___x_1699_);
v___x_1707_ = lean_box(0);
v_isShared_1708_ = v_isSharedCheck_1712_;
goto v_resetjp_1706_;
}
v_resetjp_1706_:
{
lean_object* v___x_1710_; 
if (v_isShared_1708_ == 0)
{
v___x_1710_ = v___x_1707_;
goto v_reusejp_1709_;
}
else
{
lean_object* v_reuseFailAlloc_1711_; 
v_reuseFailAlloc_1711_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1711_, 0, v_a_1705_);
v___x_1710_ = v_reuseFailAlloc_1711_;
goto v_reusejp_1709_;
}
v_reusejp_1709_:
{
return v___x_1710_;
}
}
}
}
}
}
static lean_object* _init_l_Lean_IR_ToIR_lowerCode___closed__3(void){
_start:
{
lean_object* v___x_1713_; lean_object* v___x_1714_; lean_object* v___x_1715_; lean_object* v___x_1716_; lean_object* v___x_1717_; lean_object* v___x_1718_; 
v___x_1713_ = ((lean_object*)(l_Lean_IR_ToIR_lowerReturnValues___closed__4));
v___x_1714_ = lean_unsigned_to_nat(53u);
v___x_1715_ = lean_unsigned_to_nat(153u);
v___x_1716_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__0));
v___x_1717_ = ((lean_object*)(l_Lean_IR_ToIR_lowerReturnValues___closed__2));
v___x_1718_ = l_mkPanicMessageWithDecl(v___x_1717_, v___x_1716_, v___x_1715_, v___x_1714_, v___x_1713_);
return v___x_1718_;
}
}
static lean_object* _init_l_Lean_IR_ToIR_lowerCode___closed__4(void){
_start:
{
lean_object* v___x_1719_; lean_object* v___x_1720_; lean_object* v___x_1721_; lean_object* v___x_1722_; lean_object* v___x_1723_; lean_object* v___x_1724_; 
v___x_1719_ = ((lean_object*)(l_Lean_IR_ToIR_lowerReturnValues___closed__4));
v___x_1720_ = lean_unsigned_to_nat(44u);
v___x_1721_ = lean_unsigned_to_nat(164u);
v___x_1722_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__0));
v___x_1723_ = ((lean_object*)(l_Lean_IR_ToIR_lowerReturnValues___closed__2));
v___x_1724_ = l_mkPanicMessageWithDecl(v___x_1723_, v___x_1722_, v___x_1721_, v___x_1720_, v___x_1719_);
return v___x_1724_;
}
}
static lean_object* _init_l_Lean_IR_ToIR_lowerCode___closed__5(void){
_start:
{
lean_object* v___x_1725_; lean_object* v___x_1726_; lean_object* v___x_1727_; lean_object* v___x_1728_; lean_object* v___x_1729_; lean_object* v___x_1730_; 
v___x_1725_ = ((lean_object*)(l_Lean_IR_ToIR_lowerReturnValues___closed__4));
v___x_1726_ = lean_unsigned_to_nat(44u);
v___x_1727_ = lean_unsigned_to_nat(172u);
v___x_1728_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__0));
v___x_1729_ = ((lean_object*)(l_Lean_IR_ToIR_lowerReturnValues___closed__2));
v___x_1730_ = l_mkPanicMessageWithDecl(v___x_1729_, v___x_1728_, v___x_1727_, v___x_1726_, v___x_1725_);
return v___x_1730_;
}
}
static lean_object* _init_l_Lean_IR_ToIR_lowerCode___closed__6(void){
_start:
{
lean_object* v___x_1731_; lean_object* v___x_1732_; lean_object* v___x_1733_; lean_object* v___x_1734_; lean_object* v___x_1735_; lean_object* v___x_1736_; 
v___x_1731_ = ((lean_object*)(l_Lean_IR_ToIR_lowerReturnValues___closed__4));
v___x_1732_ = lean_unsigned_to_nat(34u);
v___x_1733_ = lean_unsigned_to_nat(171u);
v___x_1734_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__0));
v___x_1735_ = ((lean_object*)(l_Lean_IR_ToIR_lowerReturnValues___closed__2));
v___x_1736_ = l_mkPanicMessageWithDecl(v___x_1735_, v___x_1734_, v___x_1733_, v___x_1732_, v___x_1731_);
return v___x_1736_;
}
}
static lean_object* _init_l_Lean_IR_ToIR_lowerCode___closed__7(void){
_start:
{
lean_object* v___x_1737_; lean_object* v___x_1738_; lean_object* v___x_1739_; lean_object* v___x_1740_; lean_object* v___x_1741_; lean_object* v___x_1742_; 
v___x_1737_ = ((lean_object*)(l_Lean_IR_ToIR_lowerReturnValues___closed__4));
v___x_1738_ = lean_unsigned_to_nat(44u);
v___x_1739_ = lean_unsigned_to_nat(168u);
v___x_1740_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__0));
v___x_1741_ = ((lean_object*)(l_Lean_IR_ToIR_lowerReturnValues___closed__2));
v___x_1742_ = l_mkPanicMessageWithDecl(v___x_1741_, v___x_1740_, v___x_1739_, v___x_1738_, v___x_1737_);
return v___x_1742_;
}
}
static lean_object* _init_l_Lean_IR_ToIR_lowerCode___closed__8(void){
_start:
{
lean_object* v___x_1743_; lean_object* v___x_1744_; lean_object* v___x_1745_; lean_object* v___x_1746_; lean_object* v___x_1747_; lean_object* v___x_1748_; 
v___x_1743_ = ((lean_object*)(l_Lean_IR_ToIR_lowerReturnValues___closed__4));
v___x_1744_ = lean_unsigned_to_nat(34u);
v___x_1745_ = lean_unsigned_to_nat(167u);
v___x_1746_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__0));
v___x_1747_ = ((lean_object*)(l_Lean_IR_ToIR_lowerReturnValues___closed__2));
v___x_1748_ = l_mkPanicMessageWithDecl(v___x_1747_, v___x_1746_, v___x_1745_, v___x_1744_, v___x_1743_);
return v___x_1748_;
}
}
static lean_object* _init_l_Lean_IR_ToIR_lowerCode___closed__9(void){
_start:
{
lean_object* v___x_1749_; lean_object* v___x_1750_; lean_object* v___x_1751_; lean_object* v___x_1752_; lean_object* v___x_1753_; lean_object* v___x_1754_; 
v___x_1749_ = ((lean_object*)(l_Lean_IR_ToIR_lowerReturnValues___closed__4));
v___x_1750_ = lean_unsigned_to_nat(41u);
v___x_1751_ = lean_unsigned_to_nat(175u);
v___x_1752_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__0));
v___x_1753_ = ((lean_object*)(l_Lean_IR_ToIR_lowerReturnValues___closed__2));
v___x_1754_ = l_mkPanicMessageWithDecl(v___x_1753_, v___x_1752_, v___x_1751_, v___x_1750_, v___x_1749_);
return v___x_1754_;
}
}
static lean_object* _init_l_Lean_IR_ToIR_lowerCode___closed__10(void){
_start:
{
lean_object* v___x_1755_; lean_object* v___x_1756_; lean_object* v___x_1757_; lean_object* v___x_1758_; lean_object* v___x_1759_; lean_object* v___x_1760_; 
v___x_1755_ = ((lean_object*)(l_Lean_IR_ToIR_lowerReturnValues___closed__4));
v___x_1756_ = lean_unsigned_to_nat(41u);
v___x_1757_ = lean_unsigned_to_nat(178u);
v___x_1758_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__0));
v___x_1759_ = ((lean_object*)(l_Lean_IR_ToIR_lowerReturnValues___closed__2));
v___x_1760_ = l_mkPanicMessageWithDecl(v___x_1759_, v___x_1758_, v___x_1757_, v___x_1756_, v___x_1755_);
return v___x_1760_;
}
}
static lean_object* _init_l_Lean_IR_ToIR_lowerCode___closed__11(void){
_start:
{
lean_object* v___x_1761_; lean_object* v___x_1762_; lean_object* v___x_1763_; lean_object* v___x_1764_; lean_object* v___x_1765_; lean_object* v___x_1766_; 
v___x_1761_ = ((lean_object*)(l_Lean_IR_ToIR_lowerReturnValues___closed__4));
v___x_1762_ = lean_unsigned_to_nat(41u);
v___x_1763_ = lean_unsigned_to_nat(181u);
v___x_1764_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__0));
v___x_1765_ = ((lean_object*)(l_Lean_IR_ToIR_lowerReturnValues___closed__2));
v___x_1766_ = l_mkPanicMessageWithDecl(v___x_1765_, v___x_1764_, v___x_1763_, v___x_1762_, v___x_1761_);
return v___x_1766_;
}
}
static lean_object* _init_l_Lean_IR_ToIR_lowerCode___closed__12(void){
_start:
{
lean_object* v___x_1767_; lean_object* v___x_1768_; lean_object* v___x_1769_; lean_object* v___x_1770_; lean_object* v___x_1771_; lean_object* v___x_1772_; 
v___x_1767_ = ((lean_object*)(l_Lean_IR_ToIR_lowerReturnValues___closed__4));
v___x_1768_ = lean_unsigned_to_nat(41u);
v___x_1769_ = lean_unsigned_to_nat(184u);
v___x_1770_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__0));
v___x_1771_ = ((lean_object*)(l_Lean_IR_ToIR_lowerReturnValues___closed__2));
v___x_1772_ = l_mkPanicMessageWithDecl(v___x_1771_, v___x_1770_, v___x_1769_, v___x_1768_, v___x_1767_);
return v___x_1772_;
}
}
static lean_object* _init_l_Lean_IR_ToIR_lowerCode___closed__15(void){
_start:
{
lean_object* v___x_1776_; lean_object* v___x_1777_; lean_object* v___x_1778_; lean_object* v___x_1779_; lean_object* v___x_1780_; lean_object* v___x_1781_; 
v___x_1776_ = ((lean_object*)(l_Lean_IR_ToIR_lowerReturnValues___closed__4));
v___x_1777_ = lean_unsigned_to_nat(58u);
v___x_1778_ = lean_unsigned_to_nat(131u);
v___x_1779_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__0));
v___x_1780_ = ((lean_object*)(l_Lean_IR_ToIR_lowerReturnValues___closed__2));
v___x_1781_ = l_mkPanicMessageWithDecl(v___x_1780_, v___x_1779_, v___x_1778_, v___x_1777_, v___x_1776_);
return v___x_1781_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerCode(lean_object* v_c_1782_, lean_object* v_a_1783_, lean_object* v_a_1784_, lean_object* v_a_1785_){
_start:
{
switch(lean_ptr_tag(v_c_1782_))
{
case 0:
{
lean_object* v_k_1787_; 
v_k_1787_ = lean_ctor_get(v_c_1782_, 1);
lean_inc_ref(v_k_1787_);
if (lean_ptr_tag(v_k_1787_) == 15)
{
lean_object* v_decl_1788_; lean_object* v_value_1789_; 
v_decl_1788_ = lean_ctor_get(v_c_1782_, 0);
lean_inc_ref(v_decl_1788_);
lean_dec_ref_known(v_c_1782_, 2);
v_value_1789_ = lean_ctor_get(v_decl_1788_, 3);
lean_inc(v_value_1789_);
if (lean_obj_tag(v_value_1789_) == 0)
{
lean_object* v_value_1790_; lean_object* v___x_1792_; uint8_t v_isShared_1793_; uint8_t v_isSharedCheck_1818_; 
v_value_1790_ = lean_ctor_get(v_value_1789_, 0);
v_isSharedCheck_1818_ = !lean_is_exclusive(v_value_1789_);
if (v_isSharedCheck_1818_ == 0)
{
v___x_1792_ = v_value_1789_;
v_isShared_1793_ = v_isSharedCheck_1818_;
goto v_resetjp_1791_;
}
else
{
lean_inc(v_value_1790_);
lean_dec(v_value_1789_);
v___x_1792_ = lean_box(0);
v_isShared_1793_ = v_isSharedCheck_1818_;
goto v_resetjp_1791_;
}
v_resetjp_1791_:
{
if (lean_ptr_tag(v_value_1790_) == 2)
{
lean_object* v_args_1794_; lean_object* v_fvarId_1795_; uint8_t v_val_1796_; lean_object* v___x_1797_; lean_object* v___x_1798_; lean_object* v___x_1799_; lean_object* v___x_1800_; lean_object* v___x_1801_; lean_object* v___x_1803_; 
v_args_1794_ = lean_ctor_get(v_k_1787_, 0);
v_fvarId_1795_ = lean_ctor_get(v_decl_1788_, 0);
v_val_1796_ = lean_ctor_get_uint8(v_value_1790_, 0);
lean_dec_ref_known(v_value_1790_, 0);
v___x_1797_ = lean_box(0);
v___x_1798_ = lean_array_get_size(v_args_1794_);
v___x_1799_ = lean_unsigned_to_nat(1u);
v___x_1800_ = lean_nat_sub(v___x_1798_, v___x_1799_);
v___x_1801_ = lean_array_get_borrowed(v___x_1797_, v_args_1794_, v___x_1800_);
lean_dec(v___x_1800_);
lean_inc(v_fvarId_1795_);
if (v_isShared_1793_ == 0)
{
lean_ctor_set_tag(v___x_1792_, 1);
lean_ctor_set(v___x_1792_, 0, v_fvarId_1795_);
v___x_1803_ = v___x_1792_;
goto v_reusejp_1802_;
}
else
{
lean_object* v_reuseFailAlloc_1816_; 
v_reuseFailAlloc_1816_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1816_, 0, v_fvarId_1795_);
v___x_1803_ = v_reuseFailAlloc_1816_;
goto v_reusejp_1802_;
}
v_reusejp_1802_:
{
uint8_t v___x_1804_; 
v___x_1804_ = l_Lean_Compiler_LCNF_instBEqArg_beq___redArg(v___x_1801_, v___x_1803_);
lean_dec_ref(v___x_1803_);
if (v___x_1804_ == 0)
{
lean_object* v___x_1805_; 
v___x_1805_ = l_Lean_IR_ToIR_lowerLet(v_decl_1788_, v_k_1787_, v_a_1783_, v_a_1784_, v_a_1785_);
return v___x_1805_;
}
else
{
lean_object* v___x_1807_; uint8_t v_isShared_1808_; uint8_t v_isSharedCheck_1814_; 
lean_inc_ref(v_args_1794_);
lean_dec_ref(v_decl_1788_);
v_isSharedCheck_1814_ = !lean_is_exclusive(v_k_1787_);
if (v_isSharedCheck_1814_ == 0)
{
lean_object* v_unused_1815_; 
v_unused_1815_ = lean_ctor_get(v_k_1787_, 0);
lean_dec(v_unused_1815_);
v___x_1807_ = v_k_1787_;
v_isShared_1808_ = v_isSharedCheck_1814_;
goto v_resetjp_1806_;
}
else
{
lean_dec(v_k_1787_);
v___x_1807_ = lean_box(0);
v_isShared_1808_ = v_isSharedCheck_1814_;
goto v_resetjp_1806_;
}
v_resetjp_1806_:
{
lean_object* v___x_1809_; lean_object* v___x_1811_; 
v___x_1809_ = lean_uint8_to_nat(v_val_1796_);
if (v_isShared_1808_ == 0)
{
lean_ctor_set_tag(v___x_1807_, 1);
lean_ctor_set(v___x_1807_, 0, v___x_1809_);
v___x_1811_ = v___x_1807_;
goto v_reusejp_1810_;
}
else
{
lean_object* v_reuseFailAlloc_1813_; 
v_reuseFailAlloc_1813_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1813_, 0, v___x_1809_);
v___x_1811_ = v_reuseFailAlloc_1813_;
goto v_reusejp_1810_;
}
v_reusejp_1810_:
{
lean_object* v___x_1812_; 
v___x_1812_ = l_Lean_IR_ToIR_lowerReturnValues(v_args_1794_, v___x_1811_, v_a_1783_, v_a_1784_, v_a_1785_);
return v___x_1812_;
}
}
}
}
}
else
{
lean_object* v___x_1817_; 
lean_del_object(v___x_1792_);
lean_dec_ref(v_value_1790_);
v___x_1817_ = l_Lean_IR_ToIR_lowerLet(v_decl_1788_, v_k_1787_, v_a_1783_, v_a_1784_, v_a_1785_);
return v___x_1817_;
}
}
}
else
{
lean_object* v___x_1819_; 
lean_dec(v_value_1789_);
v___x_1819_ = l_Lean_IR_ToIR_lowerLet(v_decl_1788_, v_k_1787_, v_a_1783_, v_a_1784_, v_a_1785_);
return v___x_1819_;
}
}
else
{
lean_object* v_decl_1820_; lean_object* v___x_1821_; 
v_decl_1820_ = lean_ctor_get(v_c_1782_, 0);
lean_inc_ref(v_decl_1820_);
lean_dec_ref_known(v_c_1782_, 2);
v___x_1821_ = l_Lean_IR_ToIR_lowerLet(v_decl_1820_, v_k_1787_, v_a_1783_, v_a_1784_, v_a_1785_);
return v___x_1821_;
}
}
case 1:
{
lean_object* v___x_1822_; lean_object* v___x_1823_; 
lean_dec_ref_known(v_c_1782_, 2);
v___x_1822_ = lean_obj_once(&l_Lean_IR_ToIR_lowerCode___closed__2, &l_Lean_IR_ToIR_lowerCode___closed__2_once, _init_l_Lean_IR_ToIR_lowerCode___closed__2);
v___x_1823_ = l_panic___at___00Lean_IR_ToIR_lowerReturnValues_spec__2(v___x_1822_, v_a_1783_, v_a_1784_, v_a_1785_);
return v___x_1823_;
}
case 2:
{
lean_object* v_decl_1824_; lean_object* v_k_1825_; lean_object* v_fvarId_1826_; lean_object* v_params_1827_; lean_object* v_value_1828_; lean_object* v___x_1829_; 
v_decl_1824_ = lean_ctor_get(v_c_1782_, 0);
lean_inc_ref(v_decl_1824_);
v_k_1825_ = lean_ctor_get(v_c_1782_, 1);
lean_inc_ref(v_k_1825_);
lean_dec_ref_known(v_c_1782_, 2);
v_fvarId_1826_ = lean_ctor_get(v_decl_1824_, 0);
lean_inc(v_fvarId_1826_);
v_params_1827_ = lean_ctor_get(v_decl_1824_, 2);
lean_inc_ref(v_params_1827_);
v_value_1828_ = lean_ctor_get(v_decl_1824_, 4);
lean_inc_ref(v_value_1828_);
lean_dec_ref(v_decl_1824_);
v___x_1829_ = l_Lean_IR_ToIR_bindJoinPoint___redArg(v_fvarId_1826_, v_a_1783_);
if (lean_ptr_tag(v___x_1829_) == 0)
{
lean_object* v_a_1830_; size_t v_sz_1831_; size_t v___x_1832_; lean_object* v___x_1833_; 
v_a_1830_ = lean_ctor_get(v___x_1829_, 0);
lean_inc(v_a_1830_);
lean_dec_ref_known(v___x_1829_, 1);
v_sz_1831_ = lean_array_size(v_params_1827_);
v___x_1832_ = ((size_t)0ULL);
v___x_1833_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__1___redArg(v_sz_1831_, v___x_1832_, v_params_1827_, v_a_1783_);
if (lean_ptr_tag(v___x_1833_) == 0)
{
lean_object* v_a_1834_; lean_object* v___x_1835_; 
v_a_1834_ = lean_ctor_get(v___x_1833_, 0);
lean_inc(v_a_1834_);
lean_dec_ref_known(v___x_1833_, 1);
v___x_1835_ = l_Lean_IR_ToIR_lowerCode(v_value_1828_, v_a_1783_, v_a_1784_, v_a_1785_);
if (lean_ptr_tag(v___x_1835_) == 0)
{
lean_object* v_a_1836_; lean_object* v___x_1837_; 
v_a_1836_ = lean_ctor_get(v___x_1835_, 0);
lean_inc(v_a_1836_);
lean_dec_ref_known(v___x_1835_, 1);
v___x_1837_ = l_Lean_IR_ToIR_lowerCode(v_k_1825_, v_a_1783_, v_a_1784_, v_a_1785_);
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
v___x_1842_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_1842_, 0, v_a_1830_);
lean_ctor_set(v___x_1842_, 1, v_a_1834_);
lean_ctor_set(v___x_1842_, 2, v_a_1836_);
lean_ctor_set(v___x_1842_, 3, v_a_1838_);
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
lean_dec(v_a_1836_);
lean_dec(v_a_1834_);
lean_dec(v_a_1830_);
return v___x_1837_;
}
}
else
{
lean_dec(v_a_1834_);
lean_dec(v_a_1830_);
lean_dec_ref(v_k_1825_);
return v___x_1835_;
}
}
else
{
lean_object* v_a_1847_; lean_object* v___x_1849_; uint8_t v_isShared_1850_; uint8_t v_isSharedCheck_1854_; 
lean_dec(v_a_1830_);
lean_dec_ref(v_value_1828_);
lean_dec_ref(v_k_1825_);
v_a_1847_ = lean_ctor_get(v___x_1833_, 0);
v_isSharedCheck_1854_ = !lean_is_exclusive(v___x_1833_);
if (v_isSharedCheck_1854_ == 0)
{
v___x_1849_ = v___x_1833_;
v_isShared_1850_ = v_isSharedCheck_1854_;
goto v_resetjp_1848_;
}
else
{
lean_inc(v_a_1847_);
lean_dec(v___x_1833_);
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
lean_dec_ref(v_value_1828_);
lean_dec_ref(v_params_1827_);
lean_dec_ref(v_k_1825_);
v_a_1855_ = lean_ctor_get(v___x_1829_, 0);
v_isSharedCheck_1862_ = !lean_is_exclusive(v___x_1829_);
if (v_isSharedCheck_1862_ == 0)
{
v___x_1857_ = v___x_1829_;
v_isShared_1858_ = v_isSharedCheck_1862_;
goto v_resetjp_1856_;
}
else
{
lean_inc(v_a_1855_);
lean_dec(v___x_1829_);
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
case 3:
{
lean_object* v_fvarId_1863_; lean_object* v_args_1864_; lean_object* v___x_1866_; uint8_t v_isShared_1867_; uint8_t v_isSharedCheck_1900_; 
v_fvarId_1863_ = lean_ctor_get(v_c_1782_, 0);
v_args_1864_ = lean_ctor_get(v_c_1782_, 1);
v_isSharedCheck_1900_ = !lean_is_exclusive(v_c_1782_);
if (v_isSharedCheck_1900_ == 0)
{
v___x_1866_ = v_c_1782_;
v_isShared_1867_ = v_isSharedCheck_1900_;
goto v_resetjp_1865_;
}
else
{
lean_inc(v_args_1864_);
lean_inc(v_fvarId_1863_);
lean_dec(v_c_1782_);
v___x_1866_ = lean_box(0);
v_isShared_1867_ = v_isSharedCheck_1900_;
goto v_resetjp_1865_;
}
v_resetjp_1865_:
{
lean_object* v___x_1868_; 
v___x_1868_ = l_Lean_IR_ToIR_getJoinPointValue___redArg(v_fvarId_1863_, v_a_1783_);
lean_dec(v_fvarId_1863_);
if (lean_ptr_tag(v___x_1868_) == 0)
{
lean_object* v_a_1869_; size_t v_sz_1870_; size_t v___x_1871_; lean_object* v___x_1872_; 
v_a_1869_ = lean_ctor_get(v___x_1868_, 0);
lean_inc(v_a_1869_);
lean_dec_ref_known(v___x_1868_, 1);
v_sz_1870_ = lean_array_size(v_args_1864_);
v___x_1871_ = ((size_t)0ULL);
v___x_1872_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerReturnValues_spec__0___redArg(v_sz_1870_, v___x_1871_, v_args_1864_, v_a_1783_);
if (lean_ptr_tag(v___x_1872_) == 0)
{
lean_object* v_a_1873_; lean_object* v___x_1875_; uint8_t v_isShared_1876_; uint8_t v_isSharedCheck_1883_; 
v_a_1873_ = lean_ctor_get(v___x_1872_, 0);
v_isSharedCheck_1883_ = !lean_is_exclusive(v___x_1872_);
if (v_isSharedCheck_1883_ == 0)
{
v___x_1875_ = v___x_1872_;
v_isShared_1876_ = v_isSharedCheck_1883_;
goto v_resetjp_1874_;
}
else
{
lean_inc(v_a_1873_);
lean_dec(v___x_1872_);
v___x_1875_ = lean_box(0);
v_isShared_1876_ = v_isSharedCheck_1883_;
goto v_resetjp_1874_;
}
v_resetjp_1874_:
{
lean_object* v___x_1878_; 
if (v_isShared_1867_ == 0)
{
lean_ctor_set_tag(v___x_1866_, 11);
lean_ctor_set(v___x_1866_, 1, v_a_1873_);
lean_ctor_set(v___x_1866_, 0, v_a_1869_);
v___x_1878_ = v___x_1866_;
goto v_reusejp_1877_;
}
else
{
lean_object* v_reuseFailAlloc_1882_; 
v_reuseFailAlloc_1882_ = lean_alloc_ctor(11, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1882_, 0, v_a_1869_);
lean_ctor_set(v_reuseFailAlloc_1882_, 1, v_a_1873_);
v___x_1878_ = v_reuseFailAlloc_1882_;
goto v_reusejp_1877_;
}
v_reusejp_1877_:
{
lean_object* v___x_1880_; 
if (v_isShared_1876_ == 0)
{
lean_ctor_set(v___x_1875_, 0, v___x_1878_);
v___x_1880_ = v___x_1875_;
goto v_reusejp_1879_;
}
else
{
lean_object* v_reuseFailAlloc_1881_; 
v_reuseFailAlloc_1881_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1881_, 0, v___x_1878_);
v___x_1880_ = v_reuseFailAlloc_1881_;
goto v_reusejp_1879_;
}
v_reusejp_1879_:
{
return v___x_1880_;
}
}
}
}
else
{
lean_object* v_a_1884_; lean_object* v___x_1886_; uint8_t v_isShared_1887_; uint8_t v_isSharedCheck_1891_; 
lean_dec(v_a_1869_);
lean_del_object(v___x_1866_);
v_a_1884_ = lean_ctor_get(v___x_1872_, 0);
v_isSharedCheck_1891_ = !lean_is_exclusive(v___x_1872_);
if (v_isSharedCheck_1891_ == 0)
{
v___x_1886_ = v___x_1872_;
v_isShared_1887_ = v_isSharedCheck_1891_;
goto v_resetjp_1885_;
}
else
{
lean_inc(v_a_1884_);
lean_dec(v___x_1872_);
v___x_1886_ = lean_box(0);
v_isShared_1887_ = v_isSharedCheck_1891_;
goto v_resetjp_1885_;
}
v_resetjp_1885_:
{
lean_object* v___x_1889_; 
if (v_isShared_1887_ == 0)
{
v___x_1889_ = v___x_1886_;
goto v_reusejp_1888_;
}
else
{
lean_object* v_reuseFailAlloc_1890_; 
v_reuseFailAlloc_1890_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1890_, 0, v_a_1884_);
v___x_1889_ = v_reuseFailAlloc_1890_;
goto v_reusejp_1888_;
}
v_reusejp_1888_:
{
return v___x_1889_;
}
}
}
}
else
{
lean_object* v_a_1892_; lean_object* v___x_1894_; uint8_t v_isShared_1895_; uint8_t v_isSharedCheck_1899_; 
lean_del_object(v___x_1866_);
lean_dec_ref(v_args_1864_);
v_a_1892_ = lean_ctor_get(v___x_1868_, 0);
v_isSharedCheck_1899_ = !lean_is_exclusive(v___x_1868_);
if (v_isSharedCheck_1899_ == 0)
{
v___x_1894_ = v___x_1868_;
v_isShared_1895_ = v_isSharedCheck_1899_;
goto v_resetjp_1893_;
}
else
{
lean_inc(v_a_1892_);
lean_dec(v___x_1868_);
v___x_1894_ = lean_box(0);
v_isShared_1895_ = v_isSharedCheck_1899_;
goto v_resetjp_1893_;
}
v_resetjp_1893_:
{
lean_object* v___x_1897_; 
if (v_isShared_1895_ == 0)
{
v___x_1897_ = v___x_1894_;
goto v_reusejp_1896_;
}
else
{
lean_object* v_reuseFailAlloc_1898_; 
v_reuseFailAlloc_1898_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1898_, 0, v_a_1892_);
v___x_1897_ = v_reuseFailAlloc_1898_;
goto v_reusejp_1896_;
}
v_reusejp_1896_:
{
return v___x_1897_;
}
}
}
}
}
case 4:
{
lean_object* v_cases_1901_; lean_object* v_typeName_1902_; lean_object* v_discr_1903_; lean_object* v_alts_1904_; lean_object* v___x_1906_; uint8_t v_isShared_1907_; uint8_t v_isSharedCheck_1944_; 
v_cases_1901_ = lean_ctor_get(v_c_1782_, 0);
lean_inc_ref(v_cases_1901_);
lean_dec_ref_known(v_c_1782_, 1);
v_typeName_1902_ = lean_ctor_get(v_cases_1901_, 0);
v_discr_1903_ = lean_ctor_get(v_cases_1901_, 2);
v_alts_1904_ = lean_ctor_get(v_cases_1901_, 3);
v_isSharedCheck_1944_ = !lean_is_exclusive(v_cases_1901_);
if (v_isSharedCheck_1944_ == 0)
{
lean_object* v_unused_1945_; 
v_unused_1945_ = lean_ctor_get(v_cases_1901_, 1);
lean_dec(v_unused_1945_);
v___x_1906_ = v_cases_1901_;
v_isShared_1907_ = v_isSharedCheck_1944_;
goto v_resetjp_1905_;
}
else
{
lean_inc(v_alts_1904_);
lean_inc(v_discr_1903_);
lean_inc(v_typeName_1902_);
lean_dec(v_cases_1901_);
v___x_1906_ = lean_box(0);
v_isShared_1907_ = v_isSharedCheck_1944_;
goto v_resetjp_1905_;
}
v_resetjp_1905_:
{
lean_object* v___x_1908_; 
v___x_1908_ = l_Lean_IR_ToIR_getFVarValue___redArg(v_discr_1903_, v_a_1783_);
lean_dec(v_discr_1903_);
if (lean_ptr_tag(v___x_1908_) == 0)
{
lean_object* v_a_1909_; 
v_a_1909_ = lean_ctor_get(v___x_1908_, 0);
lean_inc(v_a_1909_);
lean_dec_ref_known(v___x_1908_, 1);
if (lean_obj_tag(v_a_1909_) == 0)
{
lean_object* v_id_1910_; size_t v_sz_1911_; size_t v___x_1912_; lean_object* v___x_1913_; 
v_id_1910_ = lean_ctor_get(v_a_1909_, 0);
lean_inc(v_id_1910_);
lean_dec_ref_known(v_a_1909_, 1);
v_sz_1911_ = lean_array_size(v_alts_1904_);
v___x_1912_ = ((size_t)0ULL);
v___x_1913_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__2(v_sz_1911_, v___x_1912_, v_alts_1904_, v_a_1783_, v_a_1784_, v_a_1785_);
if (lean_ptr_tag(v___x_1913_) == 0)
{
lean_object* v_a_1914_; lean_object* v___x_1916_; uint8_t v_isShared_1917_; uint8_t v_isSharedCheck_1925_; 
v_a_1914_ = lean_ctor_get(v___x_1913_, 0);
v_isSharedCheck_1925_ = !lean_is_exclusive(v___x_1913_);
if (v_isSharedCheck_1925_ == 0)
{
v___x_1916_ = v___x_1913_;
v_isShared_1917_ = v_isSharedCheck_1925_;
goto v_resetjp_1915_;
}
else
{
lean_inc(v_a_1914_);
lean_dec(v___x_1913_);
v___x_1916_ = lean_box(0);
v_isShared_1917_ = v_isSharedCheck_1925_;
goto v_resetjp_1915_;
}
v_resetjp_1915_:
{
lean_object* v___x_1918_; lean_object* v___x_1920_; 
v___x_1918_ = l_Lean_IR_nameToIRType(v_typeName_1902_);
if (v_isShared_1907_ == 0)
{
lean_ctor_set_tag(v___x_1906_, 9);
lean_ctor_set(v___x_1906_, 3, v_a_1914_);
lean_ctor_set(v___x_1906_, 2, v___x_1918_);
lean_ctor_set(v___x_1906_, 1, v_id_1910_);
v___x_1920_ = v___x_1906_;
goto v_reusejp_1919_;
}
else
{
lean_object* v_reuseFailAlloc_1924_; 
v_reuseFailAlloc_1924_ = lean_alloc_ctor(9, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1924_, 0, v_typeName_1902_);
lean_ctor_set(v_reuseFailAlloc_1924_, 1, v_id_1910_);
lean_ctor_set(v_reuseFailAlloc_1924_, 2, v___x_1918_);
lean_ctor_set(v_reuseFailAlloc_1924_, 3, v_a_1914_);
v___x_1920_ = v_reuseFailAlloc_1924_;
goto v_reusejp_1919_;
}
v_reusejp_1919_:
{
lean_object* v___x_1922_; 
if (v_isShared_1917_ == 0)
{
lean_ctor_set(v___x_1916_, 0, v___x_1920_);
v___x_1922_ = v___x_1916_;
goto v_reusejp_1921_;
}
else
{
lean_object* v_reuseFailAlloc_1923_; 
v_reuseFailAlloc_1923_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1923_, 0, v___x_1920_);
v___x_1922_ = v_reuseFailAlloc_1923_;
goto v_reusejp_1921_;
}
v_reusejp_1921_:
{
return v___x_1922_;
}
}
}
}
else
{
lean_object* v_a_1926_; lean_object* v___x_1928_; uint8_t v_isShared_1929_; uint8_t v_isSharedCheck_1933_; 
lean_dec(v_id_1910_);
lean_del_object(v___x_1906_);
lean_dec(v_typeName_1902_);
v_a_1926_ = lean_ctor_get(v___x_1913_, 0);
v_isSharedCheck_1933_ = !lean_is_exclusive(v___x_1913_);
if (v_isSharedCheck_1933_ == 0)
{
v___x_1928_ = v___x_1913_;
v_isShared_1929_ = v_isSharedCheck_1933_;
goto v_resetjp_1927_;
}
else
{
lean_inc(v_a_1926_);
lean_dec(v___x_1913_);
v___x_1928_ = lean_box(0);
v_isShared_1929_ = v_isSharedCheck_1933_;
goto v_resetjp_1927_;
}
v_resetjp_1927_:
{
lean_object* v___x_1931_; 
if (v_isShared_1929_ == 0)
{
v___x_1931_ = v___x_1928_;
goto v_reusejp_1930_;
}
else
{
lean_object* v_reuseFailAlloc_1932_; 
v_reuseFailAlloc_1932_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1932_, 0, v_a_1926_);
v___x_1931_ = v_reuseFailAlloc_1932_;
goto v_reusejp_1930_;
}
v_reusejp_1930_:
{
return v___x_1931_;
}
}
}
}
else
{
lean_object* v___x_1934_; lean_object* v___x_1935_; 
lean_dec(v_a_1909_);
lean_del_object(v___x_1906_);
lean_dec_ref(v_alts_1904_);
lean_dec(v_typeName_1902_);
v___x_1934_ = lean_obj_once(&l_Lean_IR_ToIR_lowerCode___closed__3, &l_Lean_IR_ToIR_lowerCode___closed__3_once, _init_l_Lean_IR_ToIR_lowerCode___closed__3);
v___x_1935_ = l_panic___at___00Lean_IR_ToIR_lowerReturnValues_spec__2(v___x_1934_, v_a_1783_, v_a_1784_, v_a_1785_);
return v___x_1935_;
}
}
else
{
lean_object* v_a_1936_; lean_object* v___x_1938_; uint8_t v_isShared_1939_; uint8_t v_isSharedCheck_1943_; 
lean_del_object(v___x_1906_);
lean_dec_ref(v_alts_1904_);
lean_dec(v_typeName_1902_);
v_a_1936_ = lean_ctor_get(v___x_1908_, 0);
v_isSharedCheck_1943_ = !lean_is_exclusive(v___x_1908_);
if (v_isSharedCheck_1943_ == 0)
{
v___x_1938_ = v___x_1908_;
v_isShared_1939_ = v_isSharedCheck_1943_;
goto v_resetjp_1937_;
}
else
{
lean_inc(v_a_1936_);
lean_dec(v___x_1908_);
v___x_1938_ = lean_box(0);
v_isShared_1939_ = v_isSharedCheck_1943_;
goto v_resetjp_1937_;
}
v_resetjp_1937_:
{
lean_object* v___x_1941_; 
if (v_isShared_1939_ == 0)
{
v___x_1941_ = v___x_1938_;
goto v_reusejp_1940_;
}
else
{
lean_object* v_reuseFailAlloc_1942_; 
v_reuseFailAlloc_1942_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1942_, 0, v_a_1936_);
v___x_1941_ = v_reuseFailAlloc_1942_;
goto v_reusejp_1940_;
}
v_reusejp_1940_:
{
return v___x_1941_;
}
}
}
}
}
case 5:
{
lean_object* v_fvarId_1946_; lean_object* v___x_1948_; uint8_t v_isShared_1949_; uint8_t v_isSharedCheck_1970_; 
v_fvarId_1946_ = lean_ctor_get(v_c_1782_, 0);
v_isSharedCheck_1970_ = !lean_is_exclusive(v_c_1782_);
if (v_isSharedCheck_1970_ == 0)
{
v___x_1948_ = v_c_1782_;
v_isShared_1949_ = v_isSharedCheck_1970_;
goto v_resetjp_1947_;
}
else
{
lean_inc(v_fvarId_1946_);
lean_dec(v_c_1782_);
v___x_1948_ = lean_box(0);
v_isShared_1949_ = v_isSharedCheck_1970_;
goto v_resetjp_1947_;
}
v_resetjp_1947_:
{
lean_object* v___x_1950_; 
v___x_1950_ = l_Lean_IR_ToIR_getFVarValue___redArg(v_fvarId_1946_, v_a_1783_);
lean_dec(v_fvarId_1946_);
if (lean_ptr_tag(v___x_1950_) == 0)
{
lean_object* v_a_1951_; lean_object* v___x_1953_; uint8_t v_isShared_1954_; uint8_t v_isSharedCheck_1961_; 
v_a_1951_ = lean_ctor_get(v___x_1950_, 0);
v_isSharedCheck_1961_ = !lean_is_exclusive(v___x_1950_);
if (v_isSharedCheck_1961_ == 0)
{
v___x_1953_ = v___x_1950_;
v_isShared_1954_ = v_isSharedCheck_1961_;
goto v_resetjp_1952_;
}
else
{
lean_inc(v_a_1951_);
lean_dec(v___x_1950_);
v___x_1953_ = lean_box(0);
v_isShared_1954_ = v_isSharedCheck_1961_;
goto v_resetjp_1952_;
}
v_resetjp_1952_:
{
lean_object* v___x_1956_; 
if (v_isShared_1949_ == 0)
{
lean_ctor_set_tag(v___x_1948_, 10);
lean_ctor_set(v___x_1948_, 0, v_a_1951_);
v___x_1956_ = v___x_1948_;
goto v_reusejp_1955_;
}
else
{
lean_object* v_reuseFailAlloc_1960_; 
v_reuseFailAlloc_1960_ = lean_alloc_ctor(10, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1960_, 0, v_a_1951_);
v___x_1956_ = v_reuseFailAlloc_1960_;
goto v_reusejp_1955_;
}
v_reusejp_1955_:
{
lean_object* v___x_1958_; 
if (v_isShared_1954_ == 0)
{
lean_ctor_set(v___x_1953_, 0, v___x_1956_);
v___x_1958_ = v___x_1953_;
goto v_reusejp_1957_;
}
else
{
lean_object* v_reuseFailAlloc_1959_; 
v_reuseFailAlloc_1959_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1959_, 0, v___x_1956_);
v___x_1958_ = v_reuseFailAlloc_1959_;
goto v_reusejp_1957_;
}
v_reusejp_1957_:
{
return v___x_1958_;
}
}
}
}
else
{
lean_object* v_a_1962_; lean_object* v___x_1964_; uint8_t v_isShared_1965_; uint8_t v_isSharedCheck_1969_; 
lean_del_object(v___x_1948_);
v_a_1962_ = lean_ctor_get(v___x_1950_, 0);
v_isSharedCheck_1969_ = !lean_is_exclusive(v___x_1950_);
if (v_isSharedCheck_1969_ == 0)
{
v___x_1964_ = v___x_1950_;
v_isShared_1965_ = v_isSharedCheck_1969_;
goto v_resetjp_1963_;
}
else
{
lean_inc(v_a_1962_);
lean_dec(v___x_1950_);
v___x_1964_ = lean_box(0);
v_isShared_1965_ = v_isSharedCheck_1969_;
goto v_resetjp_1963_;
}
v_resetjp_1963_:
{
lean_object* v___x_1967_; 
if (v_isShared_1965_ == 0)
{
v___x_1967_ = v___x_1964_;
goto v_reusejp_1966_;
}
else
{
lean_object* v_reuseFailAlloc_1968_; 
v_reuseFailAlloc_1968_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1968_, 0, v_a_1962_);
v___x_1967_ = v_reuseFailAlloc_1968_;
goto v_reusejp_1966_;
}
v_reusejp_1966_:
{
return v___x_1967_;
}
}
}
}
}
case 6:
{
lean_object* v___x_1972_; uint8_t v_isShared_1973_; uint8_t v_isSharedCheck_1978_; 
v_isSharedCheck_1978_ = !lean_is_exclusive(v_c_1782_);
if (v_isSharedCheck_1978_ == 0)
{
lean_object* v_unused_1979_; 
v_unused_1979_ = lean_ctor_get(v_c_1782_, 0);
lean_dec(v_unused_1979_);
v___x_1972_ = v_c_1782_;
v_isShared_1973_ = v_isSharedCheck_1978_;
goto v_resetjp_1971_;
}
else
{
lean_dec(v_c_1782_);
v___x_1972_ = lean_box(0);
v_isShared_1973_ = v_isSharedCheck_1978_;
goto v_resetjp_1971_;
}
v_resetjp_1971_:
{
lean_object* v___x_1974_; lean_object* v___x_1976_; 
v___x_1974_ = lean_box(12);
if (v_isShared_1973_ == 0)
{
lean_ctor_set_tag(v___x_1972_, 0);
lean_ctor_set(v___x_1972_, 0, v___x_1974_);
v___x_1976_ = v___x_1972_;
goto v_reusejp_1975_;
}
else
{
lean_object* v_reuseFailAlloc_1977_; 
v_reuseFailAlloc_1977_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1977_, 0, v___x_1974_);
v___x_1976_ = v_reuseFailAlloc_1977_;
goto v_reusejp_1975_;
}
v_reusejp_1975_:
{
return v___x_1976_;
}
}
}
case 7:
{
lean_object* v_fvarId_1980_; lean_object* v_i_1981_; lean_object* v_y_1982_; lean_object* v_k_1983_; lean_object* v___x_1985_; uint8_t v_isShared_1986_; uint8_t v_isSharedCheck_2022_; 
v_fvarId_1980_ = lean_ctor_get(v_c_1782_, 0);
v_i_1981_ = lean_ctor_get(v_c_1782_, 1);
v_y_1982_ = lean_ctor_get(v_c_1782_, 2);
v_k_1983_ = lean_ctor_get(v_c_1782_, 3);
v_isSharedCheck_2022_ = !lean_is_exclusive(v_c_1782_);
if (v_isSharedCheck_2022_ == 0)
{
v___x_1985_ = v_c_1782_;
v_isShared_1986_ = v_isSharedCheck_2022_;
goto v_resetjp_1984_;
}
else
{
lean_inc(v_k_1983_);
lean_inc(v_y_1982_);
lean_inc(v_i_1981_);
lean_inc(v_fvarId_1980_);
lean_dec(v_c_1782_);
v___x_1985_ = lean_box(0);
v_isShared_1986_ = v_isSharedCheck_2022_;
goto v_resetjp_1984_;
}
v_resetjp_1984_:
{
lean_object* v___x_1987_; 
v___x_1987_ = l_Lean_IR_ToIR_lowerArg___redArg(v_y_1982_, v_a_1783_);
lean_dec(v_y_1982_);
if (lean_ptr_tag(v___x_1987_) == 0)
{
lean_object* v_a_1988_; lean_object* v___x_1989_; 
v_a_1988_ = lean_ctor_get(v___x_1987_, 0);
lean_inc(v_a_1988_);
lean_dec_ref_known(v___x_1987_, 1);
v___x_1989_ = l_Lean_IR_ToIR_getFVarValue___redArg(v_fvarId_1980_, v_a_1783_);
lean_dec(v_fvarId_1980_);
if (lean_ptr_tag(v___x_1989_) == 0)
{
lean_object* v_a_1990_; 
v_a_1990_ = lean_ctor_get(v___x_1989_, 0);
lean_inc(v_a_1990_);
lean_dec_ref_known(v___x_1989_, 1);
if (lean_obj_tag(v_a_1990_) == 0)
{
lean_object* v_id_1991_; lean_object* v___x_1992_; 
v_id_1991_ = lean_ctor_get(v_a_1990_, 0);
lean_inc(v_id_1991_);
lean_dec_ref_known(v_a_1990_, 1);
v___x_1992_ = l_Lean_IR_ToIR_lowerCode(v_k_1983_, v_a_1783_, v_a_1784_, v_a_1785_);
if (lean_ptr_tag(v___x_1992_) == 0)
{
lean_object* v_a_1993_; lean_object* v___x_1995_; uint8_t v_isShared_1996_; uint8_t v_isSharedCheck_2003_; 
v_a_1993_ = lean_ctor_get(v___x_1992_, 0);
v_isSharedCheck_2003_ = !lean_is_exclusive(v___x_1992_);
if (v_isSharedCheck_2003_ == 0)
{
v___x_1995_ = v___x_1992_;
v_isShared_1996_ = v_isSharedCheck_2003_;
goto v_resetjp_1994_;
}
else
{
lean_inc(v_a_1993_);
lean_dec(v___x_1992_);
v___x_1995_ = lean_box(0);
v_isShared_1996_ = v_isSharedCheck_2003_;
goto v_resetjp_1994_;
}
v_resetjp_1994_:
{
lean_object* v___x_1998_; 
if (v_isShared_1986_ == 0)
{
lean_ctor_set_tag(v___x_1985_, 2);
lean_ctor_set(v___x_1985_, 3, v_a_1993_);
lean_ctor_set(v___x_1985_, 2, v_a_1988_);
lean_ctor_set(v___x_1985_, 0, v_id_1991_);
v___x_1998_ = v___x_1985_;
goto v_reusejp_1997_;
}
else
{
lean_object* v_reuseFailAlloc_2002_; 
v_reuseFailAlloc_2002_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2002_, 0, v_id_1991_);
lean_ctor_set(v_reuseFailAlloc_2002_, 1, v_i_1981_);
lean_ctor_set(v_reuseFailAlloc_2002_, 2, v_a_1988_);
lean_ctor_set(v_reuseFailAlloc_2002_, 3, v_a_1993_);
v___x_1998_ = v_reuseFailAlloc_2002_;
goto v_reusejp_1997_;
}
v_reusejp_1997_:
{
lean_object* v___x_2000_; 
if (v_isShared_1996_ == 0)
{
lean_ctor_set(v___x_1995_, 0, v___x_1998_);
v___x_2000_ = v___x_1995_;
goto v_reusejp_1999_;
}
else
{
lean_object* v_reuseFailAlloc_2001_; 
v_reuseFailAlloc_2001_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2001_, 0, v___x_1998_);
v___x_2000_ = v_reuseFailAlloc_2001_;
goto v_reusejp_1999_;
}
v_reusejp_1999_:
{
return v___x_2000_;
}
}
}
}
else
{
lean_dec(v_id_1991_);
lean_dec(v_a_1988_);
lean_del_object(v___x_1985_);
lean_dec(v_i_1981_);
return v___x_1992_;
}
}
else
{
lean_object* v___x_2004_; lean_object* v___x_2005_; 
lean_dec(v_a_1990_);
lean_dec(v_a_1988_);
lean_del_object(v___x_1985_);
lean_dec_ref(v_k_1983_);
lean_dec(v_i_1981_);
v___x_2004_ = lean_obj_once(&l_Lean_IR_ToIR_lowerCode___closed__4, &l_Lean_IR_ToIR_lowerCode___closed__4_once, _init_l_Lean_IR_ToIR_lowerCode___closed__4);
v___x_2005_ = l_panic___at___00Lean_IR_ToIR_lowerReturnValues_spec__2(v___x_2004_, v_a_1783_, v_a_1784_, v_a_1785_);
return v___x_2005_;
}
}
else
{
lean_object* v_a_2006_; lean_object* v___x_2008_; uint8_t v_isShared_2009_; uint8_t v_isSharedCheck_2013_; 
lean_dec(v_a_1988_);
lean_del_object(v___x_1985_);
lean_dec_ref(v_k_1983_);
lean_dec(v_i_1981_);
v_a_2006_ = lean_ctor_get(v___x_1989_, 0);
v_isSharedCheck_2013_ = !lean_is_exclusive(v___x_1989_);
if (v_isSharedCheck_2013_ == 0)
{
v___x_2008_ = v___x_1989_;
v_isShared_2009_ = v_isSharedCheck_2013_;
goto v_resetjp_2007_;
}
else
{
lean_inc(v_a_2006_);
lean_dec(v___x_1989_);
v___x_2008_ = lean_box(0);
v_isShared_2009_ = v_isSharedCheck_2013_;
goto v_resetjp_2007_;
}
v_resetjp_2007_:
{
lean_object* v___x_2011_; 
if (v_isShared_2009_ == 0)
{
v___x_2011_ = v___x_2008_;
goto v_reusejp_2010_;
}
else
{
lean_object* v_reuseFailAlloc_2012_; 
v_reuseFailAlloc_2012_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2012_, 0, v_a_2006_);
v___x_2011_ = v_reuseFailAlloc_2012_;
goto v_reusejp_2010_;
}
v_reusejp_2010_:
{
return v___x_2011_;
}
}
}
}
else
{
lean_object* v_a_2014_; lean_object* v___x_2016_; uint8_t v_isShared_2017_; uint8_t v_isSharedCheck_2021_; 
lean_del_object(v___x_1985_);
lean_dec_ref(v_k_1983_);
lean_dec(v_i_1981_);
lean_dec(v_fvarId_1980_);
v_a_2014_ = lean_ctor_get(v___x_1987_, 0);
v_isSharedCheck_2021_ = !lean_is_exclusive(v___x_1987_);
if (v_isSharedCheck_2021_ == 0)
{
v___x_2016_ = v___x_1987_;
v_isShared_2017_ = v_isSharedCheck_2021_;
goto v_resetjp_2015_;
}
else
{
lean_inc(v_a_2014_);
lean_dec(v___x_1987_);
v___x_2016_ = lean_box(0);
v_isShared_2017_ = v_isSharedCheck_2021_;
goto v_resetjp_2015_;
}
v_resetjp_2015_:
{
lean_object* v___x_2019_; 
if (v_isShared_2017_ == 0)
{
v___x_2019_ = v___x_2016_;
goto v_reusejp_2018_;
}
else
{
lean_object* v_reuseFailAlloc_2020_; 
v_reuseFailAlloc_2020_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2020_, 0, v_a_2014_);
v___x_2019_ = v_reuseFailAlloc_2020_;
goto v_reusejp_2018_;
}
v_reusejp_2018_:
{
return v___x_2019_;
}
}
}
}
}
case 8:
{
lean_object* v_fvarId_2023_; lean_object* v_i_2024_; lean_object* v_y_2025_; lean_object* v_k_2026_; lean_object* v___x_2028_; uint8_t v_isShared_2029_; uint8_t v_isSharedCheck_2068_; 
v_fvarId_2023_ = lean_ctor_get(v_c_1782_, 0);
v_i_2024_ = lean_ctor_get(v_c_1782_, 1);
v_y_2025_ = lean_ctor_get(v_c_1782_, 2);
v_k_2026_ = lean_ctor_get(v_c_1782_, 3);
v_isSharedCheck_2068_ = !lean_is_exclusive(v_c_1782_);
if (v_isSharedCheck_2068_ == 0)
{
v___x_2028_ = v_c_1782_;
v_isShared_2029_ = v_isSharedCheck_2068_;
goto v_resetjp_2027_;
}
else
{
lean_inc(v_k_2026_);
lean_inc(v_y_2025_);
lean_inc(v_i_2024_);
lean_inc(v_fvarId_2023_);
lean_dec(v_c_1782_);
v___x_2028_ = lean_box(0);
v_isShared_2029_ = v_isSharedCheck_2068_;
goto v_resetjp_2027_;
}
v_resetjp_2027_:
{
lean_object* v___x_2030_; 
v___x_2030_ = l_Lean_IR_ToIR_getFVarValue___redArg(v_y_2025_, v_a_1783_);
lean_dec(v_y_2025_);
if (lean_ptr_tag(v___x_2030_) == 0)
{
lean_object* v_a_2031_; 
v_a_2031_ = lean_ctor_get(v___x_2030_, 0);
lean_inc(v_a_2031_);
lean_dec_ref_known(v___x_2030_, 1);
if (lean_obj_tag(v_a_2031_) == 0)
{
lean_object* v_id_2032_; lean_object* v___x_2033_; 
v_id_2032_ = lean_ctor_get(v_a_2031_, 0);
lean_inc(v_id_2032_);
lean_dec_ref_known(v_a_2031_, 1);
v___x_2033_ = l_Lean_IR_ToIR_getFVarValue___redArg(v_fvarId_2023_, v_a_1783_);
lean_dec(v_fvarId_2023_);
if (lean_ptr_tag(v___x_2033_) == 0)
{
lean_object* v_a_2034_; 
v_a_2034_ = lean_ctor_get(v___x_2033_, 0);
lean_inc(v_a_2034_);
lean_dec_ref_known(v___x_2033_, 1);
if (lean_obj_tag(v_a_2034_) == 0)
{
lean_object* v_id_2035_; lean_object* v___x_2036_; 
v_id_2035_ = lean_ctor_get(v_a_2034_, 0);
lean_inc(v_id_2035_);
lean_dec_ref_known(v_a_2034_, 1);
v___x_2036_ = l_Lean_IR_ToIR_lowerCode(v_k_2026_, v_a_1783_, v_a_1784_, v_a_1785_);
if (lean_ptr_tag(v___x_2036_) == 0)
{
lean_object* v_a_2037_; lean_object* v___x_2039_; uint8_t v_isShared_2040_; uint8_t v_isSharedCheck_2047_; 
v_a_2037_ = lean_ctor_get(v___x_2036_, 0);
v_isSharedCheck_2047_ = !lean_is_exclusive(v___x_2036_);
if (v_isSharedCheck_2047_ == 0)
{
v___x_2039_ = v___x_2036_;
v_isShared_2040_ = v_isSharedCheck_2047_;
goto v_resetjp_2038_;
}
else
{
lean_inc(v_a_2037_);
lean_dec(v___x_2036_);
v___x_2039_ = lean_box(0);
v_isShared_2040_ = v_isSharedCheck_2047_;
goto v_resetjp_2038_;
}
v_resetjp_2038_:
{
lean_object* v___x_2042_; 
if (v_isShared_2029_ == 0)
{
lean_ctor_set_tag(v___x_2028_, 4);
lean_ctor_set(v___x_2028_, 3, v_a_2037_);
lean_ctor_set(v___x_2028_, 2, v_id_2032_);
lean_ctor_set(v___x_2028_, 0, v_id_2035_);
v___x_2042_ = v___x_2028_;
goto v_reusejp_2041_;
}
else
{
lean_object* v_reuseFailAlloc_2046_; 
v_reuseFailAlloc_2046_ = lean_alloc_ctor(4, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2046_, 0, v_id_2035_);
lean_ctor_set(v_reuseFailAlloc_2046_, 1, v_i_2024_);
lean_ctor_set(v_reuseFailAlloc_2046_, 2, v_id_2032_);
lean_ctor_set(v_reuseFailAlloc_2046_, 3, v_a_2037_);
v___x_2042_ = v_reuseFailAlloc_2046_;
goto v_reusejp_2041_;
}
v_reusejp_2041_:
{
lean_object* v___x_2044_; 
if (v_isShared_2040_ == 0)
{
lean_ctor_set(v___x_2039_, 0, v___x_2042_);
v___x_2044_ = v___x_2039_;
goto v_reusejp_2043_;
}
else
{
lean_object* v_reuseFailAlloc_2045_; 
v_reuseFailAlloc_2045_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2045_, 0, v___x_2042_);
v___x_2044_ = v_reuseFailAlloc_2045_;
goto v_reusejp_2043_;
}
v_reusejp_2043_:
{
return v___x_2044_;
}
}
}
}
else
{
lean_dec(v_id_2035_);
lean_dec(v_id_2032_);
lean_del_object(v___x_2028_);
lean_dec(v_i_2024_);
return v___x_2036_;
}
}
else
{
lean_object* v___x_2048_; lean_object* v___x_2049_; 
lean_dec(v_a_2034_);
lean_dec(v_id_2032_);
lean_del_object(v___x_2028_);
lean_dec_ref(v_k_2026_);
lean_dec(v_i_2024_);
v___x_2048_ = lean_obj_once(&l_Lean_IR_ToIR_lowerCode___closed__5, &l_Lean_IR_ToIR_lowerCode___closed__5_once, _init_l_Lean_IR_ToIR_lowerCode___closed__5);
v___x_2049_ = l_panic___at___00Lean_IR_ToIR_lowerReturnValues_spec__2(v___x_2048_, v_a_1783_, v_a_1784_, v_a_1785_);
return v___x_2049_;
}
}
else
{
lean_object* v_a_2050_; lean_object* v___x_2052_; uint8_t v_isShared_2053_; uint8_t v_isSharedCheck_2057_; 
lean_dec(v_id_2032_);
lean_del_object(v___x_2028_);
lean_dec_ref(v_k_2026_);
lean_dec(v_i_2024_);
v_a_2050_ = lean_ctor_get(v___x_2033_, 0);
v_isSharedCheck_2057_ = !lean_is_exclusive(v___x_2033_);
if (v_isSharedCheck_2057_ == 0)
{
v___x_2052_ = v___x_2033_;
v_isShared_2053_ = v_isSharedCheck_2057_;
goto v_resetjp_2051_;
}
else
{
lean_inc(v_a_2050_);
lean_dec(v___x_2033_);
v___x_2052_ = lean_box(0);
v_isShared_2053_ = v_isSharedCheck_2057_;
goto v_resetjp_2051_;
}
v_resetjp_2051_:
{
lean_object* v___x_2055_; 
if (v_isShared_2053_ == 0)
{
v___x_2055_ = v___x_2052_;
goto v_reusejp_2054_;
}
else
{
lean_object* v_reuseFailAlloc_2056_; 
v_reuseFailAlloc_2056_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2056_, 0, v_a_2050_);
v___x_2055_ = v_reuseFailAlloc_2056_;
goto v_reusejp_2054_;
}
v_reusejp_2054_:
{
return v___x_2055_;
}
}
}
}
else
{
lean_object* v___x_2058_; lean_object* v___x_2059_; 
lean_dec(v_a_2031_);
lean_del_object(v___x_2028_);
lean_dec_ref(v_k_2026_);
lean_dec(v_i_2024_);
lean_dec(v_fvarId_2023_);
v___x_2058_ = lean_obj_once(&l_Lean_IR_ToIR_lowerCode___closed__6, &l_Lean_IR_ToIR_lowerCode___closed__6_once, _init_l_Lean_IR_ToIR_lowerCode___closed__6);
v___x_2059_ = l_panic___at___00Lean_IR_ToIR_lowerReturnValues_spec__2(v___x_2058_, v_a_1783_, v_a_1784_, v_a_1785_);
return v___x_2059_;
}
}
else
{
lean_object* v_a_2060_; lean_object* v___x_2062_; uint8_t v_isShared_2063_; uint8_t v_isSharedCheck_2067_; 
lean_del_object(v___x_2028_);
lean_dec_ref(v_k_2026_);
lean_dec(v_i_2024_);
lean_dec(v_fvarId_2023_);
v_a_2060_ = lean_ctor_get(v___x_2030_, 0);
v_isSharedCheck_2067_ = !lean_is_exclusive(v___x_2030_);
if (v_isSharedCheck_2067_ == 0)
{
v___x_2062_ = v___x_2030_;
v_isShared_2063_ = v_isSharedCheck_2067_;
goto v_resetjp_2061_;
}
else
{
lean_inc(v_a_2060_);
lean_dec(v___x_2030_);
v___x_2062_ = lean_box(0);
v_isShared_2063_ = v_isSharedCheck_2067_;
goto v_resetjp_2061_;
}
v_resetjp_2061_:
{
lean_object* v___x_2065_; 
if (v_isShared_2063_ == 0)
{
v___x_2065_ = v___x_2062_;
goto v_reusejp_2064_;
}
else
{
lean_object* v_reuseFailAlloc_2066_; 
v_reuseFailAlloc_2066_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2066_, 0, v_a_2060_);
v___x_2065_ = v_reuseFailAlloc_2066_;
goto v_reusejp_2064_;
}
v_reusejp_2064_:
{
return v___x_2065_;
}
}
}
}
}
case 9:
{
lean_object* v_fvarId_2069_; lean_object* v_i_2070_; lean_object* v_offset_2071_; lean_object* v_y_2072_; lean_object* v_ty_2073_; lean_object* v_k_2074_; lean_object* v___x_2076_; uint8_t v_isShared_2077_; uint8_t v_isSharedCheck_2117_; 
v_fvarId_2069_ = lean_ctor_get(v_c_1782_, 0);
v_i_2070_ = lean_ctor_get(v_c_1782_, 1);
v_offset_2071_ = lean_ctor_get(v_c_1782_, 2);
v_y_2072_ = lean_ctor_get(v_c_1782_, 3);
v_ty_2073_ = lean_ctor_get(v_c_1782_, 4);
v_k_2074_ = lean_ctor_get(v_c_1782_, 5);
v_isSharedCheck_2117_ = !lean_is_exclusive(v_c_1782_);
if (v_isSharedCheck_2117_ == 0)
{
v___x_2076_ = v_c_1782_;
v_isShared_2077_ = v_isSharedCheck_2117_;
goto v_resetjp_2075_;
}
else
{
lean_inc(v_k_2074_);
lean_inc(v_ty_2073_);
lean_inc(v_y_2072_);
lean_inc(v_offset_2071_);
lean_inc(v_i_2070_);
lean_inc(v_fvarId_2069_);
lean_dec(v_c_1782_);
v___x_2076_ = lean_box(0);
v_isShared_2077_ = v_isSharedCheck_2117_;
goto v_resetjp_2075_;
}
v_resetjp_2075_:
{
lean_object* v___x_2078_; 
v___x_2078_ = l_Lean_IR_ToIR_getFVarValue___redArg(v_y_2072_, v_a_1783_);
lean_dec(v_y_2072_);
if (lean_ptr_tag(v___x_2078_) == 0)
{
lean_object* v_a_2079_; 
v_a_2079_ = lean_ctor_get(v___x_2078_, 0);
lean_inc(v_a_2079_);
lean_dec_ref_known(v___x_2078_, 1);
if (lean_obj_tag(v_a_2079_) == 0)
{
lean_object* v_id_2080_; lean_object* v___x_2081_; 
v_id_2080_ = lean_ctor_get(v_a_2079_, 0);
lean_inc(v_id_2080_);
lean_dec_ref_known(v_a_2079_, 1);
v___x_2081_ = l_Lean_IR_ToIR_getFVarValue___redArg(v_fvarId_2069_, v_a_1783_);
lean_dec(v_fvarId_2069_);
if (lean_ptr_tag(v___x_2081_) == 0)
{
lean_object* v_a_2082_; 
v_a_2082_ = lean_ctor_get(v___x_2081_, 0);
lean_inc(v_a_2082_);
lean_dec_ref_known(v___x_2081_, 1);
if (lean_obj_tag(v_a_2082_) == 0)
{
lean_object* v_id_2083_; lean_object* v___x_2084_; 
v_id_2083_ = lean_ctor_get(v_a_2082_, 0);
lean_inc(v_id_2083_);
lean_dec_ref_known(v_a_2082_, 1);
v___x_2084_ = l_Lean_IR_ToIR_lowerCode(v_k_2074_, v_a_1783_, v_a_1784_, v_a_1785_);
if (lean_ptr_tag(v___x_2084_) == 0)
{
lean_object* v_a_2085_; lean_object* v___x_2087_; uint8_t v_isShared_2088_; uint8_t v_isSharedCheck_2096_; 
v_a_2085_ = lean_ctor_get(v___x_2084_, 0);
v_isSharedCheck_2096_ = !lean_is_exclusive(v___x_2084_);
if (v_isSharedCheck_2096_ == 0)
{
v___x_2087_ = v___x_2084_;
v_isShared_2088_ = v_isSharedCheck_2096_;
goto v_resetjp_2086_;
}
else
{
lean_inc(v_a_2085_);
lean_dec(v___x_2084_);
v___x_2087_ = lean_box(0);
v_isShared_2088_ = v_isSharedCheck_2096_;
goto v_resetjp_2086_;
}
v_resetjp_2086_:
{
lean_object* v___x_2089_; lean_object* v___x_2091_; 
v___x_2089_ = l_Lean_IR_toIRType(v_ty_2073_);
lean_dec_ref(v_ty_2073_);
if (v_isShared_2077_ == 0)
{
lean_ctor_set_tag(v___x_2076_, 5);
lean_ctor_set(v___x_2076_, 5, v_a_2085_);
lean_ctor_set(v___x_2076_, 4, v___x_2089_);
lean_ctor_set(v___x_2076_, 3, v_id_2080_);
lean_ctor_set(v___x_2076_, 0, v_id_2083_);
v___x_2091_ = v___x_2076_;
goto v_reusejp_2090_;
}
else
{
lean_object* v_reuseFailAlloc_2095_; 
v_reuseFailAlloc_2095_ = lean_alloc_ctor(5, 6, 0);
lean_ctor_set(v_reuseFailAlloc_2095_, 0, v_id_2083_);
lean_ctor_set(v_reuseFailAlloc_2095_, 1, v_i_2070_);
lean_ctor_set(v_reuseFailAlloc_2095_, 2, v_offset_2071_);
lean_ctor_set(v_reuseFailAlloc_2095_, 3, v_id_2080_);
lean_ctor_set(v_reuseFailAlloc_2095_, 4, v___x_2089_);
lean_ctor_set(v_reuseFailAlloc_2095_, 5, v_a_2085_);
v___x_2091_ = v_reuseFailAlloc_2095_;
goto v_reusejp_2090_;
}
v_reusejp_2090_:
{
lean_object* v___x_2093_; 
if (v_isShared_2088_ == 0)
{
lean_ctor_set(v___x_2087_, 0, v___x_2091_);
v___x_2093_ = v___x_2087_;
goto v_reusejp_2092_;
}
else
{
lean_object* v_reuseFailAlloc_2094_; 
v_reuseFailAlloc_2094_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2094_, 0, v___x_2091_);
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
lean_dec(v_id_2083_);
lean_dec(v_id_2080_);
lean_del_object(v___x_2076_);
lean_dec_ref(v_ty_2073_);
lean_dec(v_offset_2071_);
lean_dec(v_i_2070_);
return v___x_2084_;
}
}
else
{
lean_object* v___x_2097_; lean_object* v___x_2098_; 
lean_dec(v_a_2082_);
lean_dec(v_id_2080_);
lean_del_object(v___x_2076_);
lean_dec_ref(v_k_2074_);
lean_dec_ref(v_ty_2073_);
lean_dec(v_offset_2071_);
lean_dec(v_i_2070_);
v___x_2097_ = lean_obj_once(&l_Lean_IR_ToIR_lowerCode___closed__7, &l_Lean_IR_ToIR_lowerCode___closed__7_once, _init_l_Lean_IR_ToIR_lowerCode___closed__7);
v___x_2098_ = l_panic___at___00Lean_IR_ToIR_lowerReturnValues_spec__2(v___x_2097_, v_a_1783_, v_a_1784_, v_a_1785_);
return v___x_2098_;
}
}
else
{
lean_object* v_a_2099_; lean_object* v___x_2101_; uint8_t v_isShared_2102_; uint8_t v_isSharedCheck_2106_; 
lean_dec(v_id_2080_);
lean_del_object(v___x_2076_);
lean_dec_ref(v_k_2074_);
lean_dec_ref(v_ty_2073_);
lean_dec(v_offset_2071_);
lean_dec(v_i_2070_);
v_a_2099_ = lean_ctor_get(v___x_2081_, 0);
v_isSharedCheck_2106_ = !lean_is_exclusive(v___x_2081_);
if (v_isSharedCheck_2106_ == 0)
{
v___x_2101_ = v___x_2081_;
v_isShared_2102_ = v_isSharedCheck_2106_;
goto v_resetjp_2100_;
}
else
{
lean_inc(v_a_2099_);
lean_dec(v___x_2081_);
v___x_2101_ = lean_box(0);
v_isShared_2102_ = v_isSharedCheck_2106_;
goto v_resetjp_2100_;
}
v_resetjp_2100_:
{
lean_object* v___x_2104_; 
if (v_isShared_2102_ == 0)
{
v___x_2104_ = v___x_2101_;
goto v_reusejp_2103_;
}
else
{
lean_object* v_reuseFailAlloc_2105_; 
v_reuseFailAlloc_2105_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2105_, 0, v_a_2099_);
v___x_2104_ = v_reuseFailAlloc_2105_;
goto v_reusejp_2103_;
}
v_reusejp_2103_:
{
return v___x_2104_;
}
}
}
}
else
{
lean_object* v___x_2107_; lean_object* v___x_2108_; 
lean_dec(v_a_2079_);
lean_del_object(v___x_2076_);
lean_dec_ref(v_k_2074_);
lean_dec_ref(v_ty_2073_);
lean_dec(v_offset_2071_);
lean_dec(v_i_2070_);
lean_dec(v_fvarId_2069_);
v___x_2107_ = lean_obj_once(&l_Lean_IR_ToIR_lowerCode___closed__8, &l_Lean_IR_ToIR_lowerCode___closed__8_once, _init_l_Lean_IR_ToIR_lowerCode___closed__8);
v___x_2108_ = l_panic___at___00Lean_IR_ToIR_lowerReturnValues_spec__2(v___x_2107_, v_a_1783_, v_a_1784_, v_a_1785_);
return v___x_2108_;
}
}
else
{
lean_object* v_a_2109_; lean_object* v___x_2111_; uint8_t v_isShared_2112_; uint8_t v_isSharedCheck_2116_; 
lean_del_object(v___x_2076_);
lean_dec_ref(v_k_2074_);
lean_dec_ref(v_ty_2073_);
lean_dec(v_offset_2071_);
lean_dec(v_i_2070_);
lean_dec(v_fvarId_2069_);
v_a_2109_ = lean_ctor_get(v___x_2078_, 0);
v_isSharedCheck_2116_ = !lean_is_exclusive(v___x_2078_);
if (v_isSharedCheck_2116_ == 0)
{
v___x_2111_ = v___x_2078_;
v_isShared_2112_ = v_isSharedCheck_2116_;
goto v_resetjp_2110_;
}
else
{
lean_inc(v_a_2109_);
lean_dec(v___x_2078_);
v___x_2111_ = lean_box(0);
v_isShared_2112_ = v_isSharedCheck_2116_;
goto v_resetjp_2110_;
}
v_resetjp_2110_:
{
lean_object* v___x_2114_; 
if (v_isShared_2112_ == 0)
{
v___x_2114_ = v___x_2111_;
goto v_reusejp_2113_;
}
else
{
lean_object* v_reuseFailAlloc_2115_; 
v_reuseFailAlloc_2115_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2115_, 0, v_a_2109_);
v___x_2114_ = v_reuseFailAlloc_2115_;
goto v_reusejp_2113_;
}
v_reusejp_2113_:
{
return v___x_2114_;
}
}
}
}
}
case 10:
{
lean_object* v_fvarId_2118_; lean_object* v_cidx_2119_; lean_object* v_k_2120_; lean_object* v___x_2122_; uint8_t v_isShared_2123_; uint8_t v_isSharedCheck_2149_; 
v_fvarId_2118_ = lean_ctor_get(v_c_1782_, 0);
v_cidx_2119_ = lean_ctor_get(v_c_1782_, 1);
v_k_2120_ = lean_ctor_get(v_c_1782_, 2);
v_isSharedCheck_2149_ = !lean_is_exclusive(v_c_1782_);
if (v_isSharedCheck_2149_ == 0)
{
v___x_2122_ = v_c_1782_;
v_isShared_2123_ = v_isSharedCheck_2149_;
goto v_resetjp_2121_;
}
else
{
lean_inc(v_k_2120_);
lean_inc(v_cidx_2119_);
lean_inc(v_fvarId_2118_);
lean_dec(v_c_1782_);
v___x_2122_ = lean_box(0);
v_isShared_2123_ = v_isSharedCheck_2149_;
goto v_resetjp_2121_;
}
v_resetjp_2121_:
{
lean_object* v___x_2124_; 
v___x_2124_ = l_Lean_IR_ToIR_getFVarValue___redArg(v_fvarId_2118_, v_a_1783_);
lean_dec(v_fvarId_2118_);
if (lean_ptr_tag(v___x_2124_) == 0)
{
lean_object* v_a_2125_; 
v_a_2125_ = lean_ctor_get(v___x_2124_, 0);
lean_inc(v_a_2125_);
lean_dec_ref_known(v___x_2124_, 1);
if (lean_obj_tag(v_a_2125_) == 0)
{
lean_object* v_id_2126_; lean_object* v___x_2127_; 
v_id_2126_ = lean_ctor_get(v_a_2125_, 0);
lean_inc(v_id_2126_);
lean_dec_ref_known(v_a_2125_, 1);
v___x_2127_ = l_Lean_IR_ToIR_lowerCode(v_k_2120_, v_a_1783_, v_a_1784_, v_a_1785_);
if (lean_ptr_tag(v___x_2127_) == 0)
{
lean_object* v_a_2128_; lean_object* v___x_2130_; uint8_t v_isShared_2131_; uint8_t v_isSharedCheck_2138_; 
v_a_2128_ = lean_ctor_get(v___x_2127_, 0);
v_isSharedCheck_2138_ = !lean_is_exclusive(v___x_2127_);
if (v_isSharedCheck_2138_ == 0)
{
v___x_2130_ = v___x_2127_;
v_isShared_2131_ = v_isSharedCheck_2138_;
goto v_resetjp_2129_;
}
else
{
lean_inc(v_a_2128_);
lean_dec(v___x_2127_);
v___x_2130_ = lean_box(0);
v_isShared_2131_ = v_isSharedCheck_2138_;
goto v_resetjp_2129_;
}
v_resetjp_2129_:
{
lean_object* v___x_2133_; 
if (v_isShared_2123_ == 0)
{
lean_ctor_set_tag(v___x_2122_, 3);
lean_ctor_set(v___x_2122_, 2, v_a_2128_);
lean_ctor_set(v___x_2122_, 0, v_id_2126_);
v___x_2133_ = v___x_2122_;
goto v_reusejp_2132_;
}
else
{
lean_object* v_reuseFailAlloc_2137_; 
v_reuseFailAlloc_2137_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2137_, 0, v_id_2126_);
lean_ctor_set(v_reuseFailAlloc_2137_, 1, v_cidx_2119_);
lean_ctor_set(v_reuseFailAlloc_2137_, 2, v_a_2128_);
v___x_2133_ = v_reuseFailAlloc_2137_;
goto v_reusejp_2132_;
}
v_reusejp_2132_:
{
lean_object* v___x_2135_; 
if (v_isShared_2131_ == 0)
{
lean_ctor_set(v___x_2130_, 0, v___x_2133_);
v___x_2135_ = v___x_2130_;
goto v_reusejp_2134_;
}
else
{
lean_object* v_reuseFailAlloc_2136_; 
v_reuseFailAlloc_2136_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2136_, 0, v___x_2133_);
v___x_2135_ = v_reuseFailAlloc_2136_;
goto v_reusejp_2134_;
}
v_reusejp_2134_:
{
return v___x_2135_;
}
}
}
}
else
{
lean_dec(v_id_2126_);
lean_del_object(v___x_2122_);
lean_dec(v_cidx_2119_);
return v___x_2127_;
}
}
else
{
lean_object* v___x_2139_; lean_object* v___x_2140_; 
lean_dec(v_a_2125_);
lean_del_object(v___x_2122_);
lean_dec_ref(v_k_2120_);
lean_dec(v_cidx_2119_);
v___x_2139_ = lean_obj_once(&l_Lean_IR_ToIR_lowerCode___closed__9, &l_Lean_IR_ToIR_lowerCode___closed__9_once, _init_l_Lean_IR_ToIR_lowerCode___closed__9);
v___x_2140_ = l_panic___at___00Lean_IR_ToIR_lowerReturnValues_spec__2(v___x_2139_, v_a_1783_, v_a_1784_, v_a_1785_);
return v___x_2140_;
}
}
else
{
lean_object* v_a_2141_; lean_object* v___x_2143_; uint8_t v_isShared_2144_; uint8_t v_isSharedCheck_2148_; 
lean_del_object(v___x_2122_);
lean_dec_ref(v_k_2120_);
lean_dec(v_cidx_2119_);
v_a_2141_ = lean_ctor_get(v___x_2124_, 0);
v_isSharedCheck_2148_ = !lean_is_exclusive(v___x_2124_);
if (v_isSharedCheck_2148_ == 0)
{
v___x_2143_ = v___x_2124_;
v_isShared_2144_ = v_isSharedCheck_2148_;
goto v_resetjp_2142_;
}
else
{
lean_inc(v_a_2141_);
lean_dec(v___x_2124_);
v___x_2143_ = lean_box(0);
v_isShared_2144_ = v_isSharedCheck_2148_;
goto v_resetjp_2142_;
}
v_resetjp_2142_:
{
lean_object* v___x_2146_; 
if (v_isShared_2144_ == 0)
{
v___x_2146_ = v___x_2143_;
goto v_reusejp_2145_;
}
else
{
lean_object* v_reuseFailAlloc_2147_; 
v_reuseFailAlloc_2147_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2147_, 0, v_a_2141_);
v___x_2146_ = v_reuseFailAlloc_2147_;
goto v_reusejp_2145_;
}
v_reusejp_2145_:
{
return v___x_2146_;
}
}
}
}
}
case 11:
{
lean_object* v_fvarId_2150_; lean_object* v_n_2151_; uint8_t v_check_2152_; uint8_t v_persistent_2153_; lean_object* v_k_2154_; lean_object* v___x_2156_; uint8_t v_isShared_2157_; uint8_t v_isSharedCheck_2183_; 
v_fvarId_2150_ = lean_ctor_get(v_c_1782_, 0);
v_n_2151_ = lean_ctor_get(v_c_1782_, 1);
v_check_2152_ = lean_ctor_get_uint8(v_c_1782_, sizeof(void*)*3);
v_persistent_2153_ = lean_ctor_get_uint8(v_c_1782_, sizeof(void*)*3 + 1);
v_k_2154_ = lean_ctor_get(v_c_1782_, 2);
v_isSharedCheck_2183_ = !lean_is_exclusive(v_c_1782_);
if (v_isSharedCheck_2183_ == 0)
{
v___x_2156_ = v_c_1782_;
v_isShared_2157_ = v_isSharedCheck_2183_;
goto v_resetjp_2155_;
}
else
{
lean_inc(v_k_2154_);
lean_inc(v_n_2151_);
lean_inc(v_fvarId_2150_);
lean_dec(v_c_1782_);
v___x_2156_ = lean_box(0);
v_isShared_2157_ = v_isSharedCheck_2183_;
goto v_resetjp_2155_;
}
v_resetjp_2155_:
{
lean_object* v___x_2158_; 
v___x_2158_ = l_Lean_IR_ToIR_getFVarValue___redArg(v_fvarId_2150_, v_a_1783_);
lean_dec(v_fvarId_2150_);
if (lean_ptr_tag(v___x_2158_) == 0)
{
lean_object* v_a_2159_; 
v_a_2159_ = lean_ctor_get(v___x_2158_, 0);
lean_inc(v_a_2159_);
lean_dec_ref_known(v___x_2158_, 1);
if (lean_obj_tag(v_a_2159_) == 0)
{
lean_object* v_id_2160_; lean_object* v___x_2161_; 
v_id_2160_ = lean_ctor_get(v_a_2159_, 0);
lean_inc(v_id_2160_);
lean_dec_ref_known(v_a_2159_, 1);
v___x_2161_ = l_Lean_IR_ToIR_lowerCode(v_k_2154_, v_a_1783_, v_a_1784_, v_a_1785_);
if (lean_ptr_tag(v___x_2161_) == 0)
{
lean_object* v_a_2162_; lean_object* v___x_2164_; uint8_t v_isShared_2165_; uint8_t v_isSharedCheck_2172_; 
v_a_2162_ = lean_ctor_get(v___x_2161_, 0);
v_isSharedCheck_2172_ = !lean_is_exclusive(v___x_2161_);
if (v_isSharedCheck_2172_ == 0)
{
v___x_2164_ = v___x_2161_;
v_isShared_2165_ = v_isSharedCheck_2172_;
goto v_resetjp_2163_;
}
else
{
lean_inc(v_a_2162_);
lean_dec(v___x_2161_);
v___x_2164_ = lean_box(0);
v_isShared_2165_ = v_isSharedCheck_2172_;
goto v_resetjp_2163_;
}
v_resetjp_2163_:
{
lean_object* v___x_2167_; 
if (v_isShared_2157_ == 0)
{
lean_ctor_set_tag(v___x_2156_, 6);
lean_ctor_set(v___x_2156_, 2, v_a_2162_);
lean_ctor_set(v___x_2156_, 0, v_id_2160_);
v___x_2167_ = v___x_2156_;
goto v_reusejp_2166_;
}
else
{
lean_object* v_reuseFailAlloc_2171_; 
v_reuseFailAlloc_2171_ = lean_alloc_ctor(6, 3, 2);
lean_ctor_set(v_reuseFailAlloc_2171_, 0, v_id_2160_);
lean_ctor_set(v_reuseFailAlloc_2171_, 1, v_n_2151_);
lean_ctor_set(v_reuseFailAlloc_2171_, 2, v_a_2162_);
lean_ctor_set_uint8(v_reuseFailAlloc_2171_, sizeof(void*)*3, v_check_2152_);
lean_ctor_set_uint8(v_reuseFailAlloc_2171_, sizeof(void*)*3 + 1, v_persistent_2153_);
v___x_2167_ = v_reuseFailAlloc_2171_;
goto v_reusejp_2166_;
}
v_reusejp_2166_:
{
lean_object* v___x_2169_; 
if (v_isShared_2165_ == 0)
{
lean_ctor_set(v___x_2164_, 0, v___x_2167_);
v___x_2169_ = v___x_2164_;
goto v_reusejp_2168_;
}
else
{
lean_object* v_reuseFailAlloc_2170_; 
v_reuseFailAlloc_2170_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2170_, 0, v___x_2167_);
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
else
{
lean_dec(v_id_2160_);
lean_del_object(v___x_2156_);
lean_dec(v_n_2151_);
return v___x_2161_;
}
}
else
{
lean_object* v___x_2173_; lean_object* v___x_2174_; 
lean_dec(v_a_2159_);
lean_del_object(v___x_2156_);
lean_dec_ref(v_k_2154_);
lean_dec(v_n_2151_);
v___x_2173_ = lean_obj_once(&l_Lean_IR_ToIR_lowerCode___closed__10, &l_Lean_IR_ToIR_lowerCode___closed__10_once, _init_l_Lean_IR_ToIR_lowerCode___closed__10);
v___x_2174_ = l_panic___at___00Lean_IR_ToIR_lowerReturnValues_spec__2(v___x_2173_, v_a_1783_, v_a_1784_, v_a_1785_);
return v___x_2174_;
}
}
else
{
lean_object* v_a_2175_; lean_object* v___x_2177_; uint8_t v_isShared_2178_; uint8_t v_isSharedCheck_2182_; 
lean_del_object(v___x_2156_);
lean_dec_ref(v_k_2154_);
lean_dec(v_n_2151_);
v_a_2175_ = lean_ctor_get(v___x_2158_, 0);
v_isSharedCheck_2182_ = !lean_is_exclusive(v___x_2158_);
if (v_isSharedCheck_2182_ == 0)
{
v___x_2177_ = v___x_2158_;
v_isShared_2178_ = v_isSharedCheck_2182_;
goto v_resetjp_2176_;
}
else
{
lean_inc(v_a_2175_);
lean_dec(v___x_2158_);
v___x_2177_ = lean_box(0);
v_isShared_2178_ = v_isSharedCheck_2182_;
goto v_resetjp_2176_;
}
v_resetjp_2176_:
{
lean_object* v___x_2180_; 
if (v_isShared_2178_ == 0)
{
v___x_2180_ = v___x_2177_;
goto v_reusejp_2179_;
}
else
{
lean_object* v_reuseFailAlloc_2181_; 
v_reuseFailAlloc_2181_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2181_, 0, v_a_2175_);
v___x_2180_ = v_reuseFailAlloc_2181_;
goto v_reusejp_2179_;
}
v_reusejp_2179_:
{
return v___x_2180_;
}
}
}
}
}
case 12:
{
lean_object* v_fvarId_2184_; lean_object* v_n_2185_; uint8_t v_check_2186_; uint8_t v_persistent_2187_; lean_object* v_k_2188_; lean_object* v___x_2189_; 
v_fvarId_2184_ = lean_ctor_get(v_c_1782_, 0);
lean_inc(v_fvarId_2184_);
v_n_2185_ = lean_ctor_get(v_c_1782_, 1);
lean_inc(v_n_2185_);
v_check_2186_ = lean_ctor_get_uint8(v_c_1782_, sizeof(void*)*4);
v_persistent_2187_ = lean_ctor_get_uint8(v_c_1782_, sizeof(void*)*4 + 1);
v_k_2188_ = lean_ctor_get(v_c_1782_, 3);
lean_inc_ref(v_k_2188_);
lean_dec_ref_known(v_c_1782_, 4);
v___x_2189_ = l_Lean_IR_ToIR_getFVarValue___redArg(v_fvarId_2184_, v_a_1783_);
lean_dec(v_fvarId_2184_);
if (lean_ptr_tag(v___x_2189_) == 0)
{
lean_object* v_a_2190_; 
v_a_2190_ = lean_ctor_get(v___x_2189_, 0);
lean_inc(v_a_2190_);
lean_dec_ref_known(v___x_2189_, 1);
if (lean_obj_tag(v_a_2190_) == 0)
{
lean_object* v_id_2191_; lean_object* v___x_2192_; 
v_id_2191_ = lean_ctor_get(v_a_2190_, 0);
lean_inc(v_id_2191_);
lean_dec_ref_known(v_a_2190_, 1);
v___x_2192_ = l_Lean_IR_ToIR_lowerCode(v_k_2188_, v_a_1783_, v_a_1784_, v_a_1785_);
if (lean_ptr_tag(v___x_2192_) == 0)
{
lean_object* v_a_2193_; lean_object* v___x_2195_; uint8_t v_isShared_2196_; uint8_t v_isSharedCheck_2201_; 
v_a_2193_ = lean_ctor_get(v___x_2192_, 0);
v_isSharedCheck_2201_ = !lean_is_exclusive(v___x_2192_);
if (v_isSharedCheck_2201_ == 0)
{
v___x_2195_ = v___x_2192_;
v_isShared_2196_ = v_isSharedCheck_2201_;
goto v_resetjp_2194_;
}
else
{
lean_inc(v_a_2193_);
lean_dec(v___x_2192_);
v___x_2195_ = lean_box(0);
v_isShared_2196_ = v_isSharedCheck_2201_;
goto v_resetjp_2194_;
}
v_resetjp_2194_:
{
lean_object* v___x_2197_; lean_object* v___x_2199_; 
v___x_2197_ = lean_alloc_ctor(7, 3, 2);
lean_ctor_set(v___x_2197_, 0, v_id_2191_);
lean_ctor_set(v___x_2197_, 1, v_n_2185_);
lean_ctor_set(v___x_2197_, 2, v_a_2193_);
lean_ctor_set_uint8(v___x_2197_, sizeof(void*)*3, v_check_2186_);
lean_ctor_set_uint8(v___x_2197_, sizeof(void*)*3 + 1, v_persistent_2187_);
if (v_isShared_2196_ == 0)
{
lean_ctor_set(v___x_2195_, 0, v___x_2197_);
v___x_2199_ = v___x_2195_;
goto v_reusejp_2198_;
}
else
{
lean_object* v_reuseFailAlloc_2200_; 
v_reuseFailAlloc_2200_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2200_, 0, v___x_2197_);
v___x_2199_ = v_reuseFailAlloc_2200_;
goto v_reusejp_2198_;
}
v_reusejp_2198_:
{
return v___x_2199_;
}
}
}
else
{
lean_dec(v_id_2191_);
lean_dec(v_n_2185_);
return v___x_2192_;
}
}
else
{
lean_object* v___x_2202_; lean_object* v___x_2203_; 
lean_dec(v_a_2190_);
lean_dec_ref(v_k_2188_);
lean_dec(v_n_2185_);
v___x_2202_ = lean_obj_once(&l_Lean_IR_ToIR_lowerCode___closed__11, &l_Lean_IR_ToIR_lowerCode___closed__11_once, _init_l_Lean_IR_ToIR_lowerCode___closed__11);
v___x_2203_ = l_panic___at___00Lean_IR_ToIR_lowerReturnValues_spec__2(v___x_2202_, v_a_1783_, v_a_1784_, v_a_1785_);
return v___x_2203_;
}
}
else
{
lean_object* v_a_2204_; lean_object* v___x_2206_; uint8_t v_isShared_2207_; uint8_t v_isSharedCheck_2211_; 
lean_dec_ref(v_k_2188_);
lean_dec(v_n_2185_);
v_a_2204_ = lean_ctor_get(v___x_2189_, 0);
v_isSharedCheck_2211_ = !lean_is_exclusive(v___x_2189_);
if (v_isSharedCheck_2211_ == 0)
{
v___x_2206_ = v___x_2189_;
v_isShared_2207_ = v_isSharedCheck_2211_;
goto v_resetjp_2205_;
}
else
{
lean_inc(v_a_2204_);
lean_dec(v___x_2189_);
v___x_2206_ = lean_box(0);
v_isShared_2207_ = v_isSharedCheck_2211_;
goto v_resetjp_2205_;
}
v_resetjp_2205_:
{
lean_object* v___x_2209_; 
if (v_isShared_2207_ == 0)
{
v___x_2209_ = v___x_2206_;
goto v_reusejp_2208_;
}
else
{
lean_object* v_reuseFailAlloc_2210_; 
v_reuseFailAlloc_2210_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2210_, 0, v_a_2204_);
v___x_2209_ = v_reuseFailAlloc_2210_;
goto v_reusejp_2208_;
}
v_reusejp_2208_:
{
return v___x_2209_;
}
}
}
}
case 13:
{
lean_object* v_fvarId_2212_; lean_object* v_k_2213_; lean_object* v___x_2215_; uint8_t v_isShared_2216_; uint8_t v_isSharedCheck_2242_; 
v_fvarId_2212_ = lean_ctor_get(v_c_1782_, 0);
v_k_2213_ = lean_ctor_get(v_c_1782_, 1);
v_isSharedCheck_2242_ = !lean_is_exclusive(v_c_1782_);
if (v_isSharedCheck_2242_ == 0)
{
v___x_2215_ = v_c_1782_;
v_isShared_2216_ = v_isSharedCheck_2242_;
goto v_resetjp_2214_;
}
else
{
lean_inc(v_k_2213_);
lean_inc(v_fvarId_2212_);
lean_dec(v_c_1782_);
v___x_2215_ = lean_box(0);
v_isShared_2216_ = v_isSharedCheck_2242_;
goto v_resetjp_2214_;
}
v_resetjp_2214_:
{
lean_object* v___x_2217_; 
v___x_2217_ = l_Lean_IR_ToIR_getFVarValue___redArg(v_fvarId_2212_, v_a_1783_);
lean_dec(v_fvarId_2212_);
if (lean_ptr_tag(v___x_2217_) == 0)
{
lean_object* v_a_2218_; 
v_a_2218_ = lean_ctor_get(v___x_2217_, 0);
lean_inc(v_a_2218_);
lean_dec_ref_known(v___x_2217_, 1);
if (lean_obj_tag(v_a_2218_) == 0)
{
lean_object* v_id_2219_; lean_object* v___x_2220_; 
v_id_2219_ = lean_ctor_get(v_a_2218_, 0);
lean_inc(v_id_2219_);
lean_dec_ref_known(v_a_2218_, 1);
v___x_2220_ = l_Lean_IR_ToIR_lowerCode(v_k_2213_, v_a_1783_, v_a_1784_, v_a_1785_);
if (lean_ptr_tag(v___x_2220_) == 0)
{
lean_object* v_a_2221_; lean_object* v___x_2223_; uint8_t v_isShared_2224_; uint8_t v_isSharedCheck_2231_; 
v_a_2221_ = lean_ctor_get(v___x_2220_, 0);
v_isSharedCheck_2231_ = !lean_is_exclusive(v___x_2220_);
if (v_isSharedCheck_2231_ == 0)
{
v___x_2223_ = v___x_2220_;
v_isShared_2224_ = v_isSharedCheck_2231_;
goto v_resetjp_2222_;
}
else
{
lean_inc(v_a_2221_);
lean_dec(v___x_2220_);
v___x_2223_ = lean_box(0);
v_isShared_2224_ = v_isSharedCheck_2231_;
goto v_resetjp_2222_;
}
v_resetjp_2222_:
{
lean_object* v___x_2226_; 
if (v_isShared_2216_ == 0)
{
lean_ctor_set_tag(v___x_2215_, 8);
lean_ctor_set(v___x_2215_, 1, v_a_2221_);
lean_ctor_set(v___x_2215_, 0, v_id_2219_);
v___x_2226_ = v___x_2215_;
goto v_reusejp_2225_;
}
else
{
lean_object* v_reuseFailAlloc_2230_; 
v_reuseFailAlloc_2230_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2230_, 0, v_id_2219_);
lean_ctor_set(v_reuseFailAlloc_2230_, 1, v_a_2221_);
v___x_2226_ = v_reuseFailAlloc_2230_;
goto v_reusejp_2225_;
}
v_reusejp_2225_:
{
lean_object* v___x_2228_; 
if (v_isShared_2224_ == 0)
{
lean_ctor_set(v___x_2223_, 0, v___x_2226_);
v___x_2228_ = v___x_2223_;
goto v_reusejp_2227_;
}
else
{
lean_object* v_reuseFailAlloc_2229_; 
v_reuseFailAlloc_2229_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2229_, 0, v___x_2226_);
v___x_2228_ = v_reuseFailAlloc_2229_;
goto v_reusejp_2227_;
}
v_reusejp_2227_:
{
return v___x_2228_;
}
}
}
}
else
{
lean_dec(v_id_2219_);
lean_del_object(v___x_2215_);
return v___x_2220_;
}
}
else
{
lean_object* v___x_2232_; lean_object* v___x_2233_; 
lean_dec(v_a_2218_);
lean_del_object(v___x_2215_);
lean_dec_ref(v_k_2213_);
v___x_2232_ = lean_obj_once(&l_Lean_IR_ToIR_lowerCode___closed__12, &l_Lean_IR_ToIR_lowerCode___closed__12_once, _init_l_Lean_IR_ToIR_lowerCode___closed__12);
v___x_2233_ = l_panic___at___00Lean_IR_ToIR_lowerReturnValues_spec__2(v___x_2232_, v_a_1783_, v_a_1784_, v_a_1785_);
return v___x_2233_;
}
}
else
{
lean_object* v_a_2234_; lean_object* v___x_2236_; uint8_t v_isShared_2237_; uint8_t v_isSharedCheck_2241_; 
lean_del_object(v___x_2215_);
lean_dec_ref(v_k_2213_);
v_a_2234_ = lean_ctor_get(v___x_2217_, 0);
v_isSharedCheck_2241_ = !lean_is_exclusive(v___x_2217_);
if (v_isSharedCheck_2241_ == 0)
{
v___x_2236_ = v___x_2217_;
v_isShared_2237_ = v_isSharedCheck_2241_;
goto v_resetjp_2235_;
}
else
{
lean_inc(v_a_2234_);
lean_dec(v___x_2217_);
v___x_2236_ = lean_box(0);
v_isShared_2237_ = v_isSharedCheck_2241_;
goto v_resetjp_2235_;
}
v_resetjp_2235_:
{
lean_object* v___x_2239_; 
if (v_isShared_2237_ == 0)
{
v___x_2239_ = v___x_2236_;
goto v_reusejp_2238_;
}
else
{
lean_object* v_reuseFailAlloc_2240_; 
v_reuseFailAlloc_2240_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2240_, 0, v_a_2234_);
v___x_2239_ = v_reuseFailAlloc_2240_;
goto v_reusejp_2238_;
}
v_reusejp_2238_:
{
return v___x_2239_;
}
}
}
}
}
case 14:
{
lean_object* v_results_2243_; lean_object* v_fn_2244_; lean_object* v_args_2245_; lean_object* v_k_2246_; lean_object* v___x_2248_; uint8_t v_isShared_2249_; uint8_t v_isSharedCheck_2372_; 
v_results_2243_ = lean_ctor_get(v_c_1782_, 0);
v_fn_2244_ = lean_ctor_get(v_c_1782_, 1);
v_args_2245_ = lean_ctor_get(v_c_1782_, 2);
v_k_2246_ = lean_ctor_get(v_c_1782_, 3);
v_isSharedCheck_2372_ = !lean_is_exclusive(v_c_1782_);
if (v_isSharedCheck_2372_ == 0)
{
v___x_2248_ = v_c_1782_;
v_isShared_2249_ = v_isSharedCheck_2372_;
goto v_resetjp_2247_;
}
else
{
lean_inc(v_k_2246_);
lean_inc(v_args_2245_);
lean_inc(v_fn_2244_);
lean_inc(v_results_2243_);
lean_dec(v_c_1782_);
v___x_2248_ = lean_box(0);
v_isShared_2249_ = v_isSharedCheck_2372_;
goto v_resetjp_2247_;
}
v_resetjp_2247_:
{
lean_object* v___x_2250_; size_t v_sz_2251_; size_t v___x_2252_; lean_object* v___x_2253_; 
v___x_2250_ = l_Lean_IR_instInhabitedParam_default;
v_sz_2251_ = lean_array_size(v_args_2245_);
v___x_2252_ = ((size_t)0ULL);
v___x_2253_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerReturnValues_spec__0___redArg(v_sz_2251_, v___x_2252_, v_args_2245_, v_a_1783_);
if (lean_ptr_tag(v___x_2253_) == 0)
{
lean_object* v_a_2254_; lean_object* v___x_2255_; 
v_a_2254_ = lean_ctor_get(v___x_2253_, 0);
lean_inc(v_a_2254_);
lean_dec_ref_known(v___x_2253_, 1);
v___x_2255_ = l_Lean_IR_ToIR_getDeclModule___redArg(v_fn_2244_, v_a_1785_);
if (lean_ptr_tag(v___x_2255_) == 0)
{
lean_object* v_a_2256_; lean_object* v___x_2257_; lean_object* v___x_2258_; 
v_a_2256_ = lean_ctor_get(v___x_2255_, 0);
lean_inc(v_a_2256_);
lean_dec_ref_known(v___x_2255_, 1);
lean_inc(v_fn_2244_);
v___x_2257_ = lean_alloc_ctor(6, 3, 0);
lean_ctor_set(v___x_2257_, 0, v_fn_2244_);
lean_ctor_set(v___x_2257_, 1, v_a_2254_);
lean_ctor_set(v___x_2257_, 2, v_a_2256_);
v___x_2258_ = l_Lean_IR_ToIR_freshVar___redArg(v_a_1783_);
if (lean_ptr_tag(v___x_2258_) == 0)
{
lean_object* v_a_2259_; lean_object* v___x_2261_; uint8_t v_isShared_2262_; uint8_t v_isSharedCheck_2347_; 
v_a_2259_ = lean_ctor_get(v___x_2258_, 0);
v_isSharedCheck_2347_ = !lean_is_exclusive(v___x_2258_);
if (v_isSharedCheck_2347_ == 0)
{
v___x_2261_ = v___x_2258_;
v_isShared_2262_ = v_isSharedCheck_2347_;
goto v_resetjp_2260_;
}
else
{
lean_inc(v_a_2259_);
lean_dec(v___x_2258_);
v___x_2261_ = lean_box(0);
v_isShared_2262_ = v_isSharedCheck_2347_;
goto v_resetjp_2260_;
}
v_resetjp_2260_:
{
uint8_t v___x_2263_; uint8_t v___x_2264_; 
v___x_2263_ = 1;
lean_inc_ref(v_results_2243_);
v___x_2264_ = l_Lean_Compiler_LCNF_Code_isReturnOfValues(v___x_2263_, v_k_2246_, v_results_2243_);
if (v___x_2264_ == 0)
{
lean_object* v___x_2265_; 
lean_del_object(v___x_2261_);
v___x_2265_ = l_Lean_Compiler_LCNF_getResultLayout_x3f___redArg(v_fn_2244_, v_a_1785_);
if (lean_ptr_tag(v___x_2265_) == 0)
{
lean_object* v_a_2266_; 
v_a_2266_ = lean_ctor_get(v___x_2265_, 0);
lean_inc(v_a_2266_);
lean_dec_ref_known(v___x_2265_, 1);
if (lean_obj_tag(v_a_2266_) == 1)
{
lean_object* v_val_2267_; size_t v_sz_2268_; lean_object* v___x_2269_; 
v_val_2267_ = lean_ctor_get(v_a_2266_, 0);
lean_inc(v_val_2267_);
lean_dec_ref_known(v_a_2266_, 1);
v_sz_2268_ = lean_array_size(v_results_2243_);
v___x_2269_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__1___redArg(v_sz_2268_, v___x_2252_, v_results_2243_, v_a_1783_);
if (lean_ptr_tag(v___x_2269_) == 0)
{
lean_object* v_a_2270_; lean_object* v___x_2271_; 
v_a_2270_ = lean_ctor_get(v___x_2269_, 0);
lean_inc(v_a_2270_);
lean_dec_ref_known(v___x_2269_, 1);
v___x_2271_ = l_Lean_IR_ToIR_freshJP___redArg(v_a_1783_);
if (lean_ptr_tag(v___x_2271_) == 0)
{
lean_object* v_a_2272_; lean_object* v_ctors_2273_; lean_object* v_numObjs_2274_; size_t v_sz_2275_; lean_object* v___x_2276_; 
v_a_2272_ = lean_ctor_get(v___x_2271_, 0);
lean_inc_n(v_a_2272_, 2);
lean_dec_ref_known(v___x_2271_, 1);
v_ctors_2273_ = lean_ctor_get(v_val_2267_, 0);
lean_inc_ref(v_ctors_2273_);
v_numObjs_2274_ = lean_ctor_get(v_val_2267_, 1);
lean_inc(v_numObjs_2274_);
v_sz_2275_ = lean_array_size(v_ctors_2273_);
v___x_2276_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__3___redArg(v_val_2267_, v_a_2272_, v_sz_2275_, v___x_2252_, v_ctors_2273_, v_a_1783_);
lean_dec(v_val_2267_);
if (lean_ptr_tag(v___x_2276_) == 0)
{
lean_object* v_a_2277_; lean_object* v___x_2278_; 
v_a_2277_ = lean_ctor_get(v___x_2276_, 0);
lean_inc(v_a_2277_);
lean_dec_ref_known(v___x_2276_, 1);
v___x_2278_ = l_Lean_IR_ToIR_lowerCode(v_k_2246_, v_a_1783_, v_a_1784_, v_a_1785_);
if (lean_ptr_tag(v___x_2278_) == 0)
{
lean_object* v_a_2279_; lean_object* v___x_2280_; lean_object* v___x_2281_; lean_object* v___x_2282_; lean_object* v___x_2283_; 
v_a_2279_ = lean_ctor_get(v___x_2278_, 0);
lean_inc(v_a_2279_);
lean_dec_ref_known(v___x_2278_, 1);
v___x_2280_ = lean_unsigned_to_nat(1u);
lean_inc_n(v_a_2259_, 2);
v___x_2281_ = lean_alloc_ctor(7, 3, 2);
lean_ctor_set(v___x_2281_, 0, v_a_2259_);
lean_ctor_set(v___x_2281_, 1, v___x_2280_);
lean_ctor_set(v___x_2281_, 2, v_a_2279_);
lean_ctor_set_uint8(v___x_2281_, sizeof(void*)*3, v___x_2264_);
lean_ctor_set_uint8(v___x_2281_, sizeof(void*)*3 + 1, v___x_2264_);
v___x_2282_ = lean_unsigned_to_nat(0u);
v___x_2283_ = l_WellFounded_opaqueFix_u2083___at___00Lean_IR_ToIR_lowerCode_spec__4___redArg(v_numObjs_2274_, v_a_2270_, v_a_2259_, v___x_2264_, v___x_2282_, v___x_2281_);
lean_dec(v_numObjs_2274_);
if (lean_ptr_tag(v___x_2283_) == 0)
{
lean_object* v_a_2284_; lean_object* v___x_2286_; uint8_t v_isShared_2287_; uint8_t v_isSharedCheck_2303_; 
v_a_2284_ = lean_ctor_get(v___x_2283_, 0);
v_isSharedCheck_2303_ = !lean_is_exclusive(v___x_2283_);
if (v_isSharedCheck_2303_ == 0)
{
v___x_2286_ = v___x_2283_;
v_isShared_2287_ = v_isSharedCheck_2303_;
goto v_resetjp_2285_;
}
else
{
lean_inc(v_a_2284_);
lean_dec(v___x_2283_);
v___x_2286_ = lean_box(0);
v_isShared_2287_ = v_isSharedCheck_2303_;
goto v_resetjp_2285_;
}
v_resetjp_2285_:
{
lean_object* v___x_2288_; lean_object* v___x_2289_; lean_object* v___x_2290_; lean_object* v___x_2291_; lean_object* v___x_2292_; lean_object* v___x_2293_; lean_object* v___x_2294_; lean_object* v___x_2296_; 
v___x_2288_ = lean_box(7);
v___x_2289_ = lean_array_get_size(v_a_2270_);
v___x_2290_ = lean_nat_sub(v___x_2289_, v___x_2280_);
v___x_2291_ = lean_array_get(v___x_2250_, v_a_2270_, v___x_2290_);
lean_dec(v___x_2290_);
lean_dec(v_a_2270_);
v___x_2292_ = lean_mk_empty_array_with_capacity(v___x_2280_);
v___x_2293_ = lean_array_push(v___x_2292_, v___x_2291_);
v___x_2294_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__14));
lean_inc(v_a_2259_);
if (v_isShared_2249_ == 0)
{
lean_ctor_set_tag(v___x_2248_, 9);
lean_ctor_set(v___x_2248_, 3, v_a_2277_);
lean_ctor_set(v___x_2248_, 2, v___x_2288_);
lean_ctor_set(v___x_2248_, 1, v_a_2259_);
lean_ctor_set(v___x_2248_, 0, v___x_2294_);
v___x_2296_ = v___x_2248_;
goto v_reusejp_2295_;
}
else
{
lean_object* v_reuseFailAlloc_2302_; 
v_reuseFailAlloc_2302_ = lean_alloc_ctor(9, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2302_, 0, v___x_2294_);
lean_ctor_set(v_reuseFailAlloc_2302_, 1, v_a_2259_);
lean_ctor_set(v_reuseFailAlloc_2302_, 2, v___x_2288_);
lean_ctor_set(v_reuseFailAlloc_2302_, 3, v_a_2277_);
v___x_2296_ = v_reuseFailAlloc_2302_;
goto v_reusejp_2295_;
}
v_reusejp_2295_:
{
lean_object* v___x_2297_; lean_object* v___x_2298_; lean_object* v___x_2300_; 
v___x_2297_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_2297_, 0, v_a_2272_);
lean_ctor_set(v___x_2297_, 1, v___x_2293_);
lean_ctor_set(v___x_2297_, 2, v_a_2284_);
lean_ctor_set(v___x_2297_, 3, v___x_2296_);
v___x_2298_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2298_, 0, v_a_2259_);
lean_ctor_set(v___x_2298_, 1, v___x_2288_);
lean_ctor_set(v___x_2298_, 2, v___x_2257_);
lean_ctor_set(v___x_2298_, 3, v___x_2297_);
if (v_isShared_2287_ == 0)
{
lean_ctor_set(v___x_2286_, 0, v___x_2298_);
v___x_2300_ = v___x_2286_;
goto v_reusejp_2299_;
}
else
{
lean_object* v_reuseFailAlloc_2301_; 
v_reuseFailAlloc_2301_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2301_, 0, v___x_2298_);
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
lean_dec(v_a_2277_);
lean_dec(v_a_2272_);
lean_dec(v_a_2270_);
lean_dec(v_a_2259_);
lean_dec_ref_known(v___x_2257_, 3);
lean_del_object(v___x_2248_);
return v___x_2283_;
}
}
else
{
lean_dec(v_a_2277_);
lean_dec(v_numObjs_2274_);
lean_dec(v_a_2272_);
lean_dec(v_a_2270_);
lean_dec(v_a_2259_);
lean_dec_ref_known(v___x_2257_, 3);
lean_del_object(v___x_2248_);
return v___x_2278_;
}
}
else
{
lean_object* v_a_2304_; lean_object* v___x_2306_; uint8_t v_isShared_2307_; uint8_t v_isSharedCheck_2311_; 
lean_dec(v_numObjs_2274_);
lean_dec(v_a_2272_);
lean_dec(v_a_2270_);
lean_dec(v_a_2259_);
lean_dec_ref_known(v___x_2257_, 3);
lean_del_object(v___x_2248_);
lean_dec_ref(v_k_2246_);
v_a_2304_ = lean_ctor_get(v___x_2276_, 0);
v_isSharedCheck_2311_ = !lean_is_exclusive(v___x_2276_);
if (v_isSharedCheck_2311_ == 0)
{
v___x_2306_ = v___x_2276_;
v_isShared_2307_ = v_isSharedCheck_2311_;
goto v_resetjp_2305_;
}
else
{
lean_inc(v_a_2304_);
lean_dec(v___x_2276_);
v___x_2306_ = lean_box(0);
v_isShared_2307_ = v_isSharedCheck_2311_;
goto v_resetjp_2305_;
}
v_resetjp_2305_:
{
lean_object* v___x_2309_; 
if (v_isShared_2307_ == 0)
{
v___x_2309_ = v___x_2306_;
goto v_reusejp_2308_;
}
else
{
lean_object* v_reuseFailAlloc_2310_; 
v_reuseFailAlloc_2310_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2310_, 0, v_a_2304_);
v___x_2309_ = v_reuseFailAlloc_2310_;
goto v_reusejp_2308_;
}
v_reusejp_2308_:
{
return v___x_2309_;
}
}
}
}
else
{
lean_object* v_a_2312_; lean_object* v___x_2314_; uint8_t v_isShared_2315_; uint8_t v_isSharedCheck_2319_; 
lean_dec(v_a_2270_);
lean_dec(v_val_2267_);
lean_dec(v_a_2259_);
lean_dec_ref_known(v___x_2257_, 3);
lean_del_object(v___x_2248_);
lean_dec_ref(v_k_2246_);
v_a_2312_ = lean_ctor_get(v___x_2271_, 0);
v_isSharedCheck_2319_ = !lean_is_exclusive(v___x_2271_);
if (v_isSharedCheck_2319_ == 0)
{
v___x_2314_ = v___x_2271_;
v_isShared_2315_ = v_isSharedCheck_2319_;
goto v_resetjp_2313_;
}
else
{
lean_inc(v_a_2312_);
lean_dec(v___x_2271_);
v___x_2314_ = lean_box(0);
v_isShared_2315_ = v_isSharedCheck_2319_;
goto v_resetjp_2313_;
}
v_resetjp_2313_:
{
lean_object* v___x_2317_; 
if (v_isShared_2315_ == 0)
{
v___x_2317_ = v___x_2314_;
goto v_reusejp_2316_;
}
else
{
lean_object* v_reuseFailAlloc_2318_; 
v_reuseFailAlloc_2318_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2318_, 0, v_a_2312_);
v___x_2317_ = v_reuseFailAlloc_2318_;
goto v_reusejp_2316_;
}
v_reusejp_2316_:
{
return v___x_2317_;
}
}
}
}
else
{
lean_object* v_a_2320_; lean_object* v___x_2322_; uint8_t v_isShared_2323_; uint8_t v_isSharedCheck_2327_; 
lean_dec(v_val_2267_);
lean_dec(v_a_2259_);
lean_dec_ref_known(v___x_2257_, 3);
lean_del_object(v___x_2248_);
lean_dec_ref(v_k_2246_);
v_a_2320_ = lean_ctor_get(v___x_2269_, 0);
v_isSharedCheck_2327_ = !lean_is_exclusive(v___x_2269_);
if (v_isSharedCheck_2327_ == 0)
{
v___x_2322_ = v___x_2269_;
v_isShared_2323_ = v_isSharedCheck_2327_;
goto v_resetjp_2321_;
}
else
{
lean_inc(v_a_2320_);
lean_dec(v___x_2269_);
v___x_2322_ = lean_box(0);
v_isShared_2323_ = v_isSharedCheck_2327_;
goto v_resetjp_2321_;
}
v_resetjp_2321_:
{
lean_object* v___x_2325_; 
if (v_isShared_2323_ == 0)
{
v___x_2325_ = v___x_2322_;
goto v_reusejp_2324_;
}
else
{
lean_object* v_reuseFailAlloc_2326_; 
v_reuseFailAlloc_2326_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2326_, 0, v_a_2320_);
v___x_2325_ = v_reuseFailAlloc_2326_;
goto v_reusejp_2324_;
}
v_reusejp_2324_:
{
return v___x_2325_;
}
}
}
}
else
{
lean_object* v___x_2328_; lean_object* v___x_2329_; 
lean_dec(v_a_2266_);
lean_dec(v_a_2259_);
lean_dec_ref_known(v___x_2257_, 3);
lean_del_object(v___x_2248_);
lean_dec_ref(v_k_2246_);
lean_dec_ref(v_results_2243_);
v___x_2328_ = lean_obj_once(&l_Lean_IR_ToIR_lowerCode___closed__15, &l_Lean_IR_ToIR_lowerCode___closed__15_once, _init_l_Lean_IR_ToIR_lowerCode___closed__15);
v___x_2329_ = l_panic___at___00Lean_IR_ToIR_lowerReturnValues_spec__2(v___x_2328_, v_a_1783_, v_a_1784_, v_a_1785_);
return v___x_2329_;
}
}
else
{
lean_object* v_a_2330_; lean_object* v___x_2332_; uint8_t v_isShared_2333_; uint8_t v_isSharedCheck_2337_; 
lean_dec(v_a_2259_);
lean_dec_ref_known(v___x_2257_, 3);
lean_del_object(v___x_2248_);
lean_dec_ref(v_k_2246_);
lean_dec_ref(v_results_2243_);
v_a_2330_ = lean_ctor_get(v___x_2265_, 0);
v_isSharedCheck_2337_ = !lean_is_exclusive(v___x_2265_);
if (v_isSharedCheck_2337_ == 0)
{
v___x_2332_ = v___x_2265_;
v_isShared_2333_ = v_isSharedCheck_2337_;
goto v_resetjp_2331_;
}
else
{
lean_inc(v_a_2330_);
lean_dec(v___x_2265_);
v___x_2332_ = lean_box(0);
v_isShared_2333_ = v_isSharedCheck_2337_;
goto v_resetjp_2331_;
}
v_resetjp_2331_:
{
lean_object* v___x_2335_; 
if (v_isShared_2333_ == 0)
{
v___x_2335_ = v___x_2332_;
goto v_reusejp_2334_;
}
else
{
lean_object* v_reuseFailAlloc_2336_; 
v_reuseFailAlloc_2336_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2336_, 0, v_a_2330_);
v___x_2335_ = v_reuseFailAlloc_2336_;
goto v_reusejp_2334_;
}
v_reusejp_2334_:
{
return v___x_2335_;
}
}
}
}
else
{
lean_object* v___x_2338_; lean_object* v___x_2339_; lean_object* v___x_2340_; lean_object* v___x_2342_; 
lean_dec_ref(v_k_2246_);
lean_dec(v_fn_2244_);
lean_dec_ref(v_results_2243_);
v___x_2338_ = lean_box(7);
lean_inc(v_a_2259_);
v___x_2339_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2339_, 0, v_a_2259_);
v___x_2340_ = lean_alloc_ctor(10, 1, 0);
lean_ctor_set(v___x_2340_, 0, v___x_2339_);
if (v_isShared_2249_ == 0)
{
lean_ctor_set_tag(v___x_2248_, 0);
lean_ctor_set(v___x_2248_, 3, v___x_2340_);
lean_ctor_set(v___x_2248_, 2, v___x_2257_);
lean_ctor_set(v___x_2248_, 1, v___x_2338_);
lean_ctor_set(v___x_2248_, 0, v_a_2259_);
v___x_2342_ = v___x_2248_;
goto v_reusejp_2341_;
}
else
{
lean_object* v_reuseFailAlloc_2346_; 
v_reuseFailAlloc_2346_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2346_, 0, v_a_2259_);
lean_ctor_set(v_reuseFailAlloc_2346_, 1, v___x_2338_);
lean_ctor_set(v_reuseFailAlloc_2346_, 2, v___x_2257_);
lean_ctor_set(v_reuseFailAlloc_2346_, 3, v___x_2340_);
v___x_2342_ = v_reuseFailAlloc_2346_;
goto v_reusejp_2341_;
}
v_reusejp_2341_:
{
lean_object* v___x_2344_; 
if (v_isShared_2262_ == 0)
{
lean_ctor_set(v___x_2261_, 0, v___x_2342_);
v___x_2344_ = v___x_2261_;
goto v_reusejp_2343_;
}
else
{
lean_object* v_reuseFailAlloc_2345_; 
v_reuseFailAlloc_2345_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2345_, 0, v___x_2342_);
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
}
else
{
lean_object* v_a_2348_; lean_object* v___x_2350_; uint8_t v_isShared_2351_; uint8_t v_isSharedCheck_2355_; 
lean_dec_ref_known(v___x_2257_, 3);
lean_del_object(v___x_2248_);
lean_dec_ref(v_k_2246_);
lean_dec(v_fn_2244_);
lean_dec_ref(v_results_2243_);
v_a_2348_ = lean_ctor_get(v___x_2258_, 0);
v_isSharedCheck_2355_ = !lean_is_exclusive(v___x_2258_);
if (v_isSharedCheck_2355_ == 0)
{
v___x_2350_ = v___x_2258_;
v_isShared_2351_ = v_isSharedCheck_2355_;
goto v_resetjp_2349_;
}
else
{
lean_inc(v_a_2348_);
lean_dec(v___x_2258_);
v___x_2350_ = lean_box(0);
v_isShared_2351_ = v_isSharedCheck_2355_;
goto v_resetjp_2349_;
}
v_resetjp_2349_:
{
lean_object* v___x_2353_; 
if (v_isShared_2351_ == 0)
{
v___x_2353_ = v___x_2350_;
goto v_reusejp_2352_;
}
else
{
lean_object* v_reuseFailAlloc_2354_; 
v_reuseFailAlloc_2354_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2354_, 0, v_a_2348_);
v___x_2353_ = v_reuseFailAlloc_2354_;
goto v_reusejp_2352_;
}
v_reusejp_2352_:
{
return v___x_2353_;
}
}
}
}
else
{
lean_object* v_a_2356_; lean_object* v___x_2358_; uint8_t v_isShared_2359_; uint8_t v_isSharedCheck_2363_; 
lean_dec(v_a_2254_);
lean_del_object(v___x_2248_);
lean_dec_ref(v_k_2246_);
lean_dec(v_fn_2244_);
lean_dec_ref(v_results_2243_);
v_a_2356_ = lean_ctor_get(v___x_2255_, 0);
v_isSharedCheck_2363_ = !lean_is_exclusive(v___x_2255_);
if (v_isSharedCheck_2363_ == 0)
{
v___x_2358_ = v___x_2255_;
v_isShared_2359_ = v_isSharedCheck_2363_;
goto v_resetjp_2357_;
}
else
{
lean_inc(v_a_2356_);
lean_dec(v___x_2255_);
v___x_2358_ = lean_box(0);
v_isShared_2359_ = v_isSharedCheck_2363_;
goto v_resetjp_2357_;
}
v_resetjp_2357_:
{
lean_object* v___x_2361_; 
if (v_isShared_2359_ == 0)
{
v___x_2361_ = v___x_2358_;
goto v_reusejp_2360_;
}
else
{
lean_object* v_reuseFailAlloc_2362_; 
v_reuseFailAlloc_2362_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2362_, 0, v_a_2356_);
v___x_2361_ = v_reuseFailAlloc_2362_;
goto v_reusejp_2360_;
}
v_reusejp_2360_:
{
return v___x_2361_;
}
}
}
}
else
{
lean_object* v_a_2364_; lean_object* v___x_2366_; uint8_t v_isShared_2367_; uint8_t v_isSharedCheck_2371_; 
lean_del_object(v___x_2248_);
lean_dec_ref(v_k_2246_);
lean_dec(v_fn_2244_);
lean_dec_ref(v_results_2243_);
v_a_2364_ = lean_ctor_get(v___x_2253_, 0);
v_isSharedCheck_2371_ = !lean_is_exclusive(v___x_2253_);
if (v_isSharedCheck_2371_ == 0)
{
v___x_2366_ = v___x_2253_;
v_isShared_2367_ = v_isSharedCheck_2371_;
goto v_resetjp_2365_;
}
else
{
lean_inc(v_a_2364_);
lean_dec(v___x_2253_);
v___x_2366_ = lean_box(0);
v_isShared_2367_ = v_isSharedCheck_2371_;
goto v_resetjp_2365_;
}
v_resetjp_2365_:
{
lean_object* v___x_2369_; 
if (v_isShared_2367_ == 0)
{
v___x_2369_ = v___x_2366_;
goto v_reusejp_2368_;
}
else
{
lean_object* v_reuseFailAlloc_2370_; 
v_reuseFailAlloc_2370_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2370_, 0, v_a_2364_);
v___x_2369_ = v_reuseFailAlloc_2370_;
goto v_reusejp_2368_;
}
v_reusejp_2368_:
{
return v___x_2369_;
}
}
}
}
}
case 15:
{
lean_object* v_args_2373_; lean_object* v___x_2374_; lean_object* v___x_2375_; 
v_args_2373_ = lean_ctor_get(v_c_1782_, 0);
lean_inc_ref(v_args_2373_);
lean_dec_ref_known(v_c_1782_, 1);
v___x_2374_ = lean_box(0);
v___x_2375_ = l_Lean_IR_ToIR_lowerReturnValues(v_args_2373_, v___x_2374_, v_a_1783_, v_a_1784_, v_a_1785_);
return v___x_2375_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_mkErased___redArg(lean_object* v_decl_2376_, lean_object* v_k_2377_, lean_object* v_a_2378_, lean_object* v_a_2379_, lean_object* v_a_2380_){
_start:
{
lean_object* v_fvarId_2382_; lean_object* v___x_2383_; 
v_fvarId_2382_ = lean_ctor_get(v_decl_2376_, 0);
lean_inc(v_fvarId_2382_);
lean_dec_ref(v_decl_2376_);
v___x_2383_ = l_Lean_IR_ToIR_bindErased___redArg(v_fvarId_2382_, v_a_2378_);
if (lean_ptr_tag(v___x_2383_) == 0)
{
lean_object* v___x_2384_; 
lean_dec_ref_known(v___x_2383_, 1);
v___x_2384_ = l_Lean_IR_ToIR_lowerCode(v_k_2377_, v_a_2378_, v_a_2379_, v_a_2380_);
return v___x_2384_;
}
else
{
lean_object* v_a_2385_; lean_object* v___x_2387_; uint8_t v_isShared_2388_; uint8_t v_isSharedCheck_2392_; 
lean_dec_ref(v_k_2377_);
v_a_2385_ = lean_ctor_get(v___x_2383_, 0);
v_isSharedCheck_2392_ = !lean_is_exclusive(v___x_2383_);
if (v_isSharedCheck_2392_ == 0)
{
v___x_2387_ = v___x_2383_;
v_isShared_2388_ = v_isSharedCheck_2392_;
goto v_resetjp_2386_;
}
else
{
lean_inc(v_a_2385_);
lean_dec(v___x_2383_);
v___x_2387_ = lean_box(0);
v_isShared_2388_ = v_isSharedCheck_2392_;
goto v_resetjp_2386_;
}
v_resetjp_2386_:
{
lean_object* v___x_2390_; 
if (v_isShared_2388_ == 0)
{
v___x_2390_ = v___x_2387_;
goto v_reusejp_2389_;
}
else
{
lean_object* v_reuseFailAlloc_2391_; 
v_reuseFailAlloc_2391_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2391_, 0, v_a_2385_);
v___x_2390_ = v_reuseFailAlloc_2391_;
goto v_reusejp_2389_;
}
v_reusejp_2389_:
{
return v___x_2390_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_mkErased___redArg___boxed(lean_object* v_decl_2393_, lean_object* v_k_2394_, lean_object* v_a_2395_, lean_object* v_a_2396_, lean_object* v_a_2397_, lean_object* v_a_2398_){
_start:
{
lean_object* v_res_2399_; 
v_res_2399_ = l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_mkErased___redArg(v_decl_2393_, v_k_2394_, v_a_2395_, v_a_2396_, v_a_2397_);
lean_dec(v_a_2397_);
lean_dec_ref(v_a_2396_);
lean_dec(v_a_2395_);
return v_res_2399_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_withGetFVarValue___boxed(lean_object* v_decl_2400_, lean_object* v_k_2401_, lean_object* v_fvarId_2402_, lean_object* v_f_2403_, lean_object* v_a_2404_, lean_object* v_a_2405_, lean_object* v_a_2406_, lean_object* v_a_2407_){
_start:
{
lean_object* v_res_2408_; 
v_res_2408_ = l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_withGetFVarValue(v_decl_2400_, v_k_2401_, v_fvarId_2402_, v_f_2403_, v_a_2404_, v_a_2405_, v_a_2406_);
lean_dec(v_a_2406_);
lean_dec_ref(v_a_2405_);
lean_dec(v_a_2404_);
lean_dec(v_fvarId_2402_);
return v_res_2408_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__2___boxed(lean_object* v_sz_2409_, lean_object* v_i_2410_, lean_object* v_bs_2411_, lean_object* v___y_2412_, lean_object* v___y_2413_, lean_object* v___y_2414_, lean_object* v___y_2415_){
_start:
{
size_t v_sz_boxed_2416_; size_t v_i_boxed_2417_; lean_object* v_res_2418_; 
v_sz_boxed_2416_ = lean_unbox_usize(v_sz_2409_);
lean_dec(v_sz_2409_);
v_i_boxed_2417_ = lean_unbox_usize(v_i_2410_);
lean_dec(v_i_2410_);
v_res_2418_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__2(v_sz_boxed_2416_, v_i_boxed_2417_, v_bs_2411_, v___y_2412_, v___y_2413_, v___y_2414_);
lean_dec(v___y_2414_);
lean_dec_ref(v___y_2413_);
lean_dec(v___y_2412_);
return v_res_2418_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerAlt___boxed(lean_object* v_a_2419_, lean_object* v_a_2420_, lean_object* v_a_2421_, lean_object* v_a_2422_, lean_object* v_a_2423_){
_start:
{
lean_object* v_res_2424_; 
v_res_2424_ = l_Lean_IR_ToIR_lowerAlt(v_a_2419_, v_a_2420_, v_a_2421_, v_a_2422_);
lean_dec(v_a_2422_);
lean_dec_ref(v_a_2421_);
lean_dec(v_a_2420_);
return v_res_2424_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___boxed(lean_object* v_decl_2425_, lean_object* v_k_2426_, lean_object* v_a_2427_, lean_object* v_a_2428_, lean_object* v_a_2429_, lean_object* v_a_2430_){
_start:
{
lean_object* v_res_2431_; 
v_res_2431_ = l_Lean_IR_ToIR_lowerLet(v_decl_2425_, v_k_2426_, v_a_2427_, v_a_2428_, v_a_2429_);
lean_dec(v_a_2429_);
lean_dec_ref(v_a_2428_);
lean_dec(v_a_2427_);
return v_res_2431_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerCode___boxed(lean_object* v_c_2432_, lean_object* v_a_2433_, lean_object* v_a_2434_, lean_object* v_a_2435_, lean_object* v_a_2436_){
_start:
{
lean_object* v_res_2437_; 
v_res_2437_ = l_Lean_IR_ToIR_lowerCode(v_c_2432_, v_a_2433_, v_a_2434_, v_a_2435_);
lean_dec(v_a_2435_);
lean_dec_ref(v_a_2434_);
lean_dec(v_a_2433_);
return v_res_2437_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_mkErased(lean_object* v_decl_2438_, lean_object* v_k_2439_, lean_object* v_x_2440_, lean_object* v_a_2441_, lean_object* v_a_2442_, lean_object* v_a_2443_){
_start:
{
lean_object* v___x_2445_; 
v___x_2445_ = l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_mkErased___redArg(v_decl_2438_, v_k_2439_, v_a_2441_, v_a_2442_, v_a_2443_);
return v___x_2445_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_mkErased___boxed(lean_object* v_decl_2446_, lean_object* v_k_2447_, lean_object* v_x_2448_, lean_object* v_a_2449_, lean_object* v_a_2450_, lean_object* v_a_2451_, lean_object* v_a_2452_){
_start:
{
lean_object* v_res_2453_; 
v_res_2453_ = l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_mkErased(v_decl_2446_, v_k_2447_, v_x_2448_, v_a_2449_, v_a_2450_, v_a_2451_);
lean_dec(v_a_2451_);
lean_dec_ref(v_a_2450_);
lean_dec(v_a_2449_);
return v_res_2453_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__1(size_t v_sz_2454_, size_t v_i_2455_, lean_object* v_bs_2456_, lean_object* v___y_2457_, lean_object* v___y_2458_, lean_object* v___y_2459_){
_start:
{
lean_object* v___x_2461_; 
v___x_2461_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__1___redArg(v_sz_2454_, v_i_2455_, v_bs_2456_, v___y_2457_);
return v___x_2461_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__1___boxed(lean_object* v_sz_2462_, lean_object* v_i_2463_, lean_object* v_bs_2464_, lean_object* v___y_2465_, lean_object* v___y_2466_, lean_object* v___y_2467_, lean_object* v___y_2468_){
_start:
{
size_t v_sz_boxed_2469_; size_t v_i_boxed_2470_; lean_object* v_res_2471_; 
v_sz_boxed_2469_ = lean_unbox_usize(v_sz_2462_);
lean_dec(v_sz_2462_);
v_i_boxed_2470_ = lean_unbox_usize(v_i_2463_);
lean_dec(v_i_2463_);
v_res_2471_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__1(v_sz_boxed_2469_, v_i_boxed_2470_, v_bs_2464_, v___y_2465_, v___y_2466_, v___y_2467_);
lean_dec(v___y_2467_);
lean_dec_ref(v___y_2466_);
lean_dec(v___y_2465_);
return v_res_2471_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__3(lean_object* v_val_2472_, lean_object* v_a_2473_, lean_object* v_as_2474_, size_t v_sz_2475_, size_t v_i_2476_, lean_object* v_bs_2477_, lean_object* v___y_2478_, lean_object* v___y_2479_, lean_object* v___y_2480_){
_start:
{
lean_object* v___x_2482_; 
v___x_2482_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__3___redArg(v_val_2472_, v_a_2473_, v_sz_2475_, v_i_2476_, v_bs_2477_, v___y_2478_);
return v___x_2482_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__3___boxed(lean_object* v_val_2483_, lean_object* v_a_2484_, lean_object* v_as_2485_, lean_object* v_sz_2486_, lean_object* v_i_2487_, lean_object* v_bs_2488_, lean_object* v___y_2489_, lean_object* v___y_2490_, lean_object* v___y_2491_, lean_object* v___y_2492_){
_start:
{
size_t v_sz_boxed_2493_; size_t v_i_boxed_2494_; lean_object* v_res_2495_; 
v_sz_boxed_2493_ = lean_unbox_usize(v_sz_2486_);
lean_dec(v_sz_2486_);
v_i_boxed_2494_ = lean_unbox_usize(v_i_2487_);
lean_dec(v_i_2487_);
v_res_2495_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__3(v_val_2483_, v_a_2484_, v_as_2485_, v_sz_boxed_2493_, v_i_boxed_2494_, v_bs_2488_, v___y_2489_, v___y_2490_, v___y_2491_);
lean_dec(v___y_2491_);
lean_dec_ref(v___y_2490_);
lean_dec(v___y_2489_);
lean_dec_ref(v_as_2485_);
lean_dec_ref(v_val_2483_);
return v_res_2495_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_IR_ToIR_lowerCode_spec__4(lean_object* v_upperBound_2496_, lean_object* v_a_2497_, lean_object* v_a_2498_, uint8_t v___x_2499_, lean_object* v_inst_2500_, lean_object* v_R_2501_, lean_object* v_a_2502_, lean_object* v_b_2503_, lean_object* v_c_2504_, lean_object* v___y_2505_, lean_object* v___y_2506_, lean_object* v___y_2507_){
_start:
{
lean_object* v___x_2509_; 
v___x_2509_ = l_WellFounded_opaqueFix_u2083___at___00Lean_IR_ToIR_lowerCode_spec__4___redArg(v_upperBound_2496_, v_a_2497_, v_a_2498_, v___x_2499_, v_a_2502_, v_b_2503_);
return v___x_2509_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_IR_ToIR_lowerCode_spec__4___boxed(lean_object* v_upperBound_2510_, lean_object* v_a_2511_, lean_object* v_a_2512_, lean_object* v___x_2513_, lean_object* v_inst_2514_, lean_object* v_R_2515_, lean_object* v_a_2516_, lean_object* v_b_2517_, lean_object* v_c_2518_, lean_object* v___y_2519_, lean_object* v___y_2520_, lean_object* v___y_2521_, lean_object* v___y_2522_){
_start:
{
uint8_t v___x_15416__boxed_2523_; lean_object* v_res_2524_; 
v___x_15416__boxed_2523_ = lean_unbox(v___x_2513_);
v_res_2524_ = l_WellFounded_opaqueFix_u2083___at___00Lean_IR_ToIR_lowerCode_spec__4(v_upperBound_2510_, v_a_2511_, v_a_2512_, v___x_15416__boxed_2523_, v_inst_2514_, v_R_2515_, v_a_2516_, v_b_2517_, v_c_2518_, v___y_2519_, v___y_2520_, v___y_2521_);
lean_dec(v___y_2521_);
lean_dec_ref(v___y_2520_);
lean_dec(v___y_2519_);
lean_dec_ref(v_a_2511_);
lean_dec(v_upperBound_2510_);
return v_res_2524_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerDecl(lean_object* v_d_2525_, lean_object* v_a_2526_, lean_object* v_a_2527_, lean_object* v_a_2528_){
_start:
{
lean_object* v_toSignature_2530_; lean_object* v_value_2531_; lean_object* v_name_2532_; lean_object* v_type_2533_; lean_object* v_params_2534_; size_t v_sz_2535_; size_t v___x_2536_; lean_object* v___x_2537_; 
v_toSignature_2530_ = lean_ctor_get(v_d_2525_, 0);
lean_inc_ref(v_toSignature_2530_);
v_value_2531_ = lean_ctor_get(v_d_2525_, 1);
lean_inc_ref(v_value_2531_);
lean_dec_ref(v_d_2525_);
v_name_2532_ = lean_ctor_get(v_toSignature_2530_, 0);
lean_inc(v_name_2532_);
v_type_2533_ = lean_ctor_get(v_toSignature_2530_, 2);
lean_inc_ref(v_type_2533_);
v_params_2534_ = lean_ctor_get(v_toSignature_2530_, 3);
lean_inc_ref(v_params_2534_);
lean_dec_ref(v_toSignature_2530_);
v_sz_2535_ = lean_array_size(v_params_2534_);
v___x_2536_ = ((size_t)0ULL);
v___x_2537_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__1___redArg(v_sz_2535_, v___x_2536_, v_params_2534_, v_a_2526_);
if (lean_ptr_tag(v___x_2537_) == 0)
{
lean_object* v_a_2538_; lean_object* v___x_2540_; uint8_t v_isShared_2541_; uint8_t v_isSharedCheck_2636_; 
v_a_2538_ = lean_ctor_get(v___x_2537_, 0);
v_isSharedCheck_2636_ = !lean_is_exclusive(v___x_2537_);
if (v_isSharedCheck_2636_ == 0)
{
v___x_2540_ = v___x_2537_;
v_isShared_2541_ = v_isSharedCheck_2636_;
goto v_resetjp_2539_;
}
else
{
lean_inc(v_a_2538_);
lean_dec(v___x_2537_);
v___x_2540_ = lean_box(0);
v_isShared_2541_ = v_isSharedCheck_2636_;
goto v_resetjp_2539_;
}
v_resetjp_2539_:
{
lean_object* v___x_2542_; 
v___x_2542_ = l_Lean_IR_toIRType(v_type_2533_);
lean_dec_ref(v_type_2533_);
if (lean_ptr_tag(v_value_2531_) == 0)
{
lean_object* v_code_2543_; lean_object* v___x_2545_; uint8_t v_isShared_2546_; uint8_t v_isSharedCheck_2611_; 
lean_del_object(v___x_2540_);
v_code_2543_ = lean_ctor_get(v_value_2531_, 0);
v_isSharedCheck_2611_ = !lean_is_exclusive(v_value_2531_);
if (v_isSharedCheck_2611_ == 0)
{
v___x_2545_ = v_value_2531_;
v_isShared_2546_ = v_isSharedCheck_2611_;
goto v_resetjp_2544_;
}
else
{
lean_inc(v_code_2543_);
lean_dec(v_value_2531_);
v___x_2545_ = lean_box(0);
v_isShared_2546_ = v_isSharedCheck_2611_;
goto v_resetjp_2544_;
}
v_resetjp_2544_:
{
lean_object* v___x_2547_; 
lean_inc(v_name_2532_);
v___x_2547_ = l_Lean_Compiler_LCNF_getResultLayout_x3f___redArg(v_name_2532_, v_a_2528_);
if (lean_ptr_tag(v___x_2547_) == 0)
{
lean_object* v_a_2548_; lean_object* v___x_2549_; lean_object* v_vars_2550_; lean_object* v_joinPoints_2551_; lean_object* v_nextVarId_2552_; lean_object* v_nextJpId_2553_; lean_object* v___x_2555_; uint8_t v_isShared_2556_; uint8_t v_isSharedCheck_2601_; 
v_a_2548_ = lean_ctor_get(v___x_2547_, 0);
lean_inc(v_a_2548_);
lean_dec_ref_known(v___x_2547_, 1);
v___x_2549_ = lean_st_ref_take(v_a_2526_);
v_vars_2550_ = lean_ctor_get(v___x_2549_, 1);
v_joinPoints_2551_ = lean_ctor_get(v___x_2549_, 2);
v_nextVarId_2552_ = lean_ctor_get(v___x_2549_, 3);
v_nextJpId_2553_ = lean_ctor_get(v___x_2549_, 4);
v_isSharedCheck_2601_ = !lean_is_exclusive(v___x_2549_);
if (v_isSharedCheck_2601_ == 0)
{
lean_object* v_unused_2602_; 
v_unused_2602_ = lean_ctor_get(v___x_2549_, 0);
lean_dec(v_unused_2602_);
v___x_2555_ = v___x_2549_;
v_isShared_2556_ = v_isSharedCheck_2601_;
goto v_resetjp_2554_;
}
else
{
lean_inc(v_nextJpId_2553_);
lean_inc(v_nextVarId_2552_);
lean_inc(v_joinPoints_2551_);
lean_inc(v_vars_2550_);
lean_dec(v___x_2549_);
v___x_2555_ = lean_box(0);
v_isShared_2556_ = v_isSharedCheck_2601_;
goto v_resetjp_2554_;
}
v_resetjp_2554_:
{
lean_object* v___x_2558_; 
if (v_isShared_2556_ == 0)
{
lean_ctor_set(v___x_2555_, 0, v_a_2548_);
v___x_2558_ = v___x_2555_;
goto v_reusejp_2557_;
}
else
{
lean_object* v_reuseFailAlloc_2600_; 
v_reuseFailAlloc_2600_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2600_, 0, v_a_2548_);
lean_ctor_set(v_reuseFailAlloc_2600_, 1, v_vars_2550_);
lean_ctor_set(v_reuseFailAlloc_2600_, 2, v_joinPoints_2551_);
lean_ctor_set(v_reuseFailAlloc_2600_, 3, v_nextVarId_2552_);
lean_ctor_set(v_reuseFailAlloc_2600_, 4, v_nextJpId_2553_);
v___x_2558_ = v_reuseFailAlloc_2600_;
goto v_reusejp_2557_;
}
v_reusejp_2557_:
{
lean_object* v___x_2559_; lean_object* v___x_2560_; 
v___x_2559_ = lean_st_ref_put(v_a_2526_, v___x_2558_);
v___x_2560_ = l_Lean_IR_ToIR_lowerCode(v_code_2543_, v_a_2526_, v_a_2527_, v_a_2528_);
if (lean_ptr_tag(v___x_2560_) == 0)
{
lean_object* v_a_2561_; lean_object* v___x_2563_; uint8_t v_isShared_2564_; uint8_t v_isSharedCheck_2591_; 
v_a_2561_ = lean_ctor_get(v___x_2560_, 0);
v_isSharedCheck_2591_ = !lean_is_exclusive(v___x_2560_);
if (v_isSharedCheck_2591_ == 0)
{
v___x_2563_ = v___x_2560_;
v_isShared_2564_ = v_isSharedCheck_2591_;
goto v_resetjp_2562_;
}
else
{
lean_inc(v_a_2561_);
lean_dec(v___x_2560_);
v___x_2563_ = lean_box(0);
v_isShared_2564_ = v_isSharedCheck_2591_;
goto v_resetjp_2562_;
}
v_resetjp_2562_:
{
lean_object* v___x_2565_; lean_object* v_nextJpId_2566_; lean_object* v___x_2567_; lean_object* v___x_2568_; lean_object* v___x_2569_; lean_object* v_nextVarId_2570_; lean_object* v___x_2572_; uint8_t v_isShared_2573_; uint8_t v_isSharedCheck_2586_; 
v___x_2565_ = lean_st_ref_get(v_a_2526_);
v_nextJpId_2566_ = lean_ctor_get(v___x_2565_, 4);
lean_inc(v_nextJpId_2566_);
lean_dec(v___x_2565_);
v___x_2567_ = lean_unsigned_to_nat(1u);
v___x_2568_ = lean_nat_sub(v_nextJpId_2566_, v___x_2567_);
lean_dec(v_nextJpId_2566_);
v___x_2569_ = lean_st_ref_get(v_a_2526_);
v_nextVarId_2570_ = lean_ctor_get(v___x_2569_, 3);
v_isSharedCheck_2586_ = !lean_is_exclusive(v___x_2569_);
if (v_isSharedCheck_2586_ == 0)
{
lean_object* v_unused_2587_; lean_object* v_unused_2588_; lean_object* v_unused_2589_; lean_object* v_unused_2590_; 
v_unused_2587_ = lean_ctor_get(v___x_2569_, 4);
lean_dec(v_unused_2587_);
v_unused_2588_ = lean_ctor_get(v___x_2569_, 2);
lean_dec(v_unused_2588_);
v_unused_2589_ = lean_ctor_get(v___x_2569_, 1);
lean_dec(v_unused_2589_);
v_unused_2590_ = lean_ctor_get(v___x_2569_, 0);
lean_dec(v_unused_2590_);
v___x_2572_ = v___x_2569_;
v_isShared_2573_ = v_isSharedCheck_2586_;
goto v_resetjp_2571_;
}
else
{
lean_inc(v_nextVarId_2570_);
lean_dec(v___x_2569_);
v___x_2572_ = lean_box(0);
v_isShared_2573_ = v_isSharedCheck_2586_;
goto v_resetjp_2571_;
}
v_resetjp_2571_:
{
lean_object* v___x_2574_; lean_object* v___x_2575_; lean_object* v___x_2576_; lean_object* v___x_2578_; 
v___x_2574_ = lean_nat_sub(v_nextVarId_2570_, v___x_2567_);
lean_dec(v_nextVarId_2570_);
v___x_2575_ = lean_box(0);
v___x_2576_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2576_, 0, v___x_2575_);
lean_ctor_set(v___x_2576_, 1, v___x_2568_);
lean_ctor_set(v___x_2576_, 2, v___x_2574_);
if (v_isShared_2573_ == 0)
{
lean_ctor_set(v___x_2572_, 4, v___x_2576_);
lean_ctor_set(v___x_2572_, 3, v_a_2561_);
lean_ctor_set(v___x_2572_, 2, v___x_2542_);
lean_ctor_set(v___x_2572_, 1, v_a_2538_);
lean_ctor_set(v___x_2572_, 0, v_name_2532_);
v___x_2578_ = v___x_2572_;
goto v_reusejp_2577_;
}
else
{
lean_object* v_reuseFailAlloc_2585_; 
v_reuseFailAlloc_2585_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2585_, 0, v_name_2532_);
lean_ctor_set(v_reuseFailAlloc_2585_, 1, v_a_2538_);
lean_ctor_set(v_reuseFailAlloc_2585_, 2, v___x_2542_);
lean_ctor_set(v_reuseFailAlloc_2585_, 3, v_a_2561_);
lean_ctor_set(v_reuseFailAlloc_2585_, 4, v___x_2576_);
v___x_2578_ = v_reuseFailAlloc_2585_;
goto v_reusejp_2577_;
}
v_reusejp_2577_:
{
lean_object* v___x_2580_; 
if (v_isShared_2546_ == 0)
{
lean_ctor_set_tag(v___x_2545_, 1);
lean_ctor_set(v___x_2545_, 0, v___x_2578_);
v___x_2580_ = v___x_2545_;
goto v_reusejp_2579_;
}
else
{
lean_object* v_reuseFailAlloc_2584_; 
v_reuseFailAlloc_2584_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2584_, 0, v___x_2578_);
v___x_2580_ = v_reuseFailAlloc_2584_;
goto v_reusejp_2579_;
}
v_reusejp_2579_:
{
lean_object* v___x_2582_; 
if (v_isShared_2564_ == 0)
{
lean_ctor_set(v___x_2563_, 0, v___x_2580_);
v___x_2582_ = v___x_2563_;
goto v_reusejp_2581_;
}
else
{
lean_object* v_reuseFailAlloc_2583_; 
v_reuseFailAlloc_2583_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2583_, 0, v___x_2580_);
v___x_2582_ = v_reuseFailAlloc_2583_;
goto v_reusejp_2581_;
}
v_reusejp_2581_:
{
return v___x_2582_;
}
}
}
}
}
}
else
{
lean_object* v_a_2592_; lean_object* v___x_2594_; uint8_t v_isShared_2595_; uint8_t v_isSharedCheck_2599_; 
lean_del_object(v___x_2545_);
lean_dec(v___x_2542_);
lean_dec(v_a_2538_);
lean_dec(v_name_2532_);
v_a_2592_ = lean_ctor_get(v___x_2560_, 0);
v_isSharedCheck_2599_ = !lean_is_exclusive(v___x_2560_);
if (v_isSharedCheck_2599_ == 0)
{
v___x_2594_ = v___x_2560_;
v_isShared_2595_ = v_isSharedCheck_2599_;
goto v_resetjp_2593_;
}
else
{
lean_inc(v_a_2592_);
lean_dec(v___x_2560_);
v___x_2594_ = lean_box(0);
v_isShared_2595_ = v_isSharedCheck_2599_;
goto v_resetjp_2593_;
}
v_resetjp_2593_:
{
lean_object* v___x_2597_; 
if (v_isShared_2595_ == 0)
{
v___x_2597_ = v___x_2594_;
goto v_reusejp_2596_;
}
else
{
lean_object* v_reuseFailAlloc_2598_; 
v_reuseFailAlloc_2598_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2598_, 0, v_a_2592_);
v___x_2597_ = v_reuseFailAlloc_2598_;
goto v_reusejp_2596_;
}
v_reusejp_2596_:
{
return v___x_2597_;
}
}
}
}
}
}
else
{
lean_object* v_a_2603_; lean_object* v___x_2605_; uint8_t v_isShared_2606_; uint8_t v_isSharedCheck_2610_; 
lean_del_object(v___x_2545_);
lean_dec_ref(v_code_2543_);
lean_dec(v___x_2542_);
lean_dec(v_a_2538_);
lean_dec(v_name_2532_);
v_a_2603_ = lean_ctor_get(v___x_2547_, 0);
v_isSharedCheck_2610_ = !lean_is_exclusive(v___x_2547_);
if (v_isSharedCheck_2610_ == 0)
{
v___x_2605_ = v___x_2547_;
v_isShared_2606_ = v_isSharedCheck_2610_;
goto v_resetjp_2604_;
}
else
{
lean_inc(v_a_2603_);
lean_dec(v___x_2547_);
v___x_2605_ = lean_box(0);
v_isShared_2606_ = v_isSharedCheck_2610_;
goto v_resetjp_2604_;
}
v_resetjp_2604_:
{
lean_object* v___x_2608_; 
if (v_isShared_2606_ == 0)
{
v___x_2608_ = v___x_2605_;
goto v_reusejp_2607_;
}
else
{
lean_object* v_reuseFailAlloc_2609_; 
v_reuseFailAlloc_2609_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2609_, 0, v_a_2603_);
v___x_2608_ = v_reuseFailAlloc_2609_;
goto v_reusejp_2607_;
}
v_reusejp_2607_:
{
return v___x_2608_;
}
}
}
}
}
else
{
lean_object* v_externAttrData_2612_; lean_object* v___x_2614_; uint8_t v_isShared_2615_; uint8_t v_isSharedCheck_2635_; 
v_externAttrData_2612_ = lean_ctor_get(v_value_2531_, 0);
v_isSharedCheck_2635_ = !lean_is_exclusive(v_value_2531_);
if (v_isSharedCheck_2635_ == 0)
{
v___x_2614_ = v_value_2531_;
v_isShared_2615_ = v_isSharedCheck_2635_;
goto v_resetjp_2613_;
}
else
{
lean_inc(v_externAttrData_2612_);
lean_dec(v_value_2531_);
v___x_2614_ = lean_box(0);
v_isShared_2615_ = v_isSharedCheck_2635_;
goto v_resetjp_2613_;
}
v_resetjp_2613_:
{
uint8_t v___x_2616_; 
v___x_2616_ = l_List_isEmpty___redArg(v_externAttrData_2612_);
if (v___x_2616_ == 0)
{
lean_object* v___x_2617_; lean_object* v___x_2619_; 
v___x_2617_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_2617_, 0, v_name_2532_);
lean_ctor_set(v___x_2617_, 1, v_a_2538_);
lean_ctor_set(v___x_2617_, 2, v___x_2542_);
lean_ctor_set(v___x_2617_, 3, v_externAttrData_2612_);
if (v_isShared_2615_ == 0)
{
lean_ctor_set(v___x_2614_, 0, v___x_2617_);
v___x_2619_ = v___x_2614_;
goto v_reusejp_2618_;
}
else
{
lean_object* v_reuseFailAlloc_2623_; 
v_reuseFailAlloc_2623_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2623_, 0, v___x_2617_);
v___x_2619_ = v_reuseFailAlloc_2623_;
goto v_reusejp_2618_;
}
v_reusejp_2618_:
{
lean_object* v___x_2621_; 
if (v_isShared_2541_ == 0)
{
lean_ctor_set(v___x_2540_, 0, v___x_2619_);
v___x_2621_ = v___x_2540_;
goto v_reusejp_2620_;
}
else
{
lean_object* v_reuseFailAlloc_2622_; 
v_reuseFailAlloc_2622_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2622_, 0, v___x_2619_);
v___x_2621_ = v_reuseFailAlloc_2622_;
goto v_reusejp_2620_;
}
v_reusejp_2620_:
{
return v___x_2621_;
}
}
}
else
{
lean_object* v___x_2624_; lean_object* v___x_2625_; lean_object* v___x_2627_; uint8_t v_isShared_2628_; uint8_t v_isSharedCheck_2633_; 
lean_del_object(v___x_2614_);
lean_dec(v_externAttrData_2612_);
lean_del_object(v___x_2540_);
v___x_2624_ = l_Lean_IR_mkDummyExternDecl(v_name_2532_, v_a_2538_, v___x_2542_);
v___x_2625_ = l_Lean_IR_ToIR_addDecl___redArg(v___x_2624_, v_a_2528_);
v_isSharedCheck_2633_ = !lean_is_exclusive(v___x_2625_);
if (v_isSharedCheck_2633_ == 0)
{
lean_object* v_unused_2634_; 
v_unused_2634_ = lean_ctor_get(v___x_2625_, 0);
lean_dec(v_unused_2634_);
v___x_2627_ = v___x_2625_;
v_isShared_2628_ = v_isSharedCheck_2633_;
goto v_resetjp_2626_;
}
else
{
lean_dec(v___x_2625_);
v___x_2627_ = lean_box(0);
v_isShared_2628_ = v_isSharedCheck_2633_;
goto v_resetjp_2626_;
}
v_resetjp_2626_:
{
lean_object* v___x_2629_; lean_object* v___x_2631_; 
v___x_2629_ = lean_box(0);
if (v_isShared_2628_ == 0)
{
lean_ctor_set(v___x_2627_, 0, v___x_2629_);
v___x_2631_ = v___x_2627_;
goto v_reusejp_2630_;
}
else
{
lean_object* v_reuseFailAlloc_2632_; 
v_reuseFailAlloc_2632_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2632_, 0, v___x_2629_);
v___x_2631_ = v_reuseFailAlloc_2632_;
goto v_reusejp_2630_;
}
v_reusejp_2630_:
{
return v___x_2631_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_2637_; lean_object* v___x_2639_; uint8_t v_isShared_2640_; uint8_t v_isSharedCheck_2644_; 
lean_dec_ref(v_type_2533_);
lean_dec(v_name_2532_);
lean_dec_ref(v_value_2531_);
v_a_2637_ = lean_ctor_get(v___x_2537_, 0);
v_isSharedCheck_2644_ = !lean_is_exclusive(v___x_2537_);
if (v_isSharedCheck_2644_ == 0)
{
v___x_2639_ = v___x_2537_;
v_isShared_2640_ = v_isSharedCheck_2644_;
goto v_resetjp_2638_;
}
else
{
lean_inc(v_a_2637_);
lean_dec(v___x_2537_);
v___x_2639_ = lean_box(0);
v_isShared_2640_ = v_isSharedCheck_2644_;
goto v_resetjp_2638_;
}
v_resetjp_2638_:
{
lean_object* v___x_2642_; 
if (v_isShared_2640_ == 0)
{
v___x_2642_ = v___x_2639_;
goto v_reusejp_2641_;
}
else
{
lean_object* v_reuseFailAlloc_2643_; 
v_reuseFailAlloc_2643_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2643_, 0, v_a_2637_);
v___x_2642_ = v_reuseFailAlloc_2643_;
goto v_reusejp_2641_;
}
v_reusejp_2641_:
{
return v___x_2642_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerDecl___boxed(lean_object* v_d_2645_, lean_object* v_a_2646_, lean_object* v_a_2647_, lean_object* v_a_2648_, lean_object* v_a_2649_){
_start:
{
lean_object* v_res_2650_; 
v_res_2650_ = l_Lean_IR_ToIR_lowerDecl(v_d_2645_, v_a_2646_, v_a_2647_, v_a_2648_);
lean_dec(v_a_2648_);
lean_dec_ref(v_a_2647_);
lean_dec(v_a_2646_);
return v_res_2650_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_IR_toIR_spec__0(lean_object* v_as_2651_, size_t v_sz_2652_, size_t v_i_2653_, lean_object* v_b_2654_, lean_object* v___y_2655_, lean_object* v___y_2656_){
_start:
{
lean_object* v_a_2659_; uint8_t v___x_2663_; 
v___x_2663_ = lean_usize_dec_lt(v_i_2653_, v_sz_2652_);
if (v___x_2663_ == 0)
{
lean_object* v___x_2664_; 
v___x_2664_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2664_, 0, v_b_2654_);
return v___x_2664_;
}
else
{
lean_object* v_a_2665_; lean_object* v___x_2666_; lean_object* v___x_2667_; 
v_a_2665_ = lean_array_uget_borrowed(v_as_2651_, v_i_2653_);
lean_inc(v_a_2665_);
v___x_2666_ = lean_alloc_closure((void*)(l_Lean_IR_ToIR_lowerDecl___boxed), 5, 1);
lean_closure_set(v___x_2666_, 0, v_a_2665_);
v___x_2667_ = l_Lean_IR_ToIR_M_run___redArg(v___x_2666_, v___y_2655_, v___y_2656_);
if (lean_ptr_tag(v___x_2667_) == 0)
{
lean_object* v_a_2668_; 
v_a_2668_ = lean_ctor_get(v___x_2667_, 0);
lean_inc(v_a_2668_);
lean_dec_ref_known(v___x_2667_, 1);
if (lean_obj_tag(v_a_2668_) == 1)
{
lean_object* v_val_2669_; lean_object* v___x_2670_; 
v_val_2669_ = lean_ctor_get(v_a_2668_, 0);
lean_inc(v_val_2669_);
lean_dec_ref_known(v_a_2668_, 1);
v___x_2670_ = lean_array_push(v_b_2654_, v_val_2669_);
v_a_2659_ = v___x_2670_;
goto v___jp_2658_;
}
else
{
lean_dec(v_a_2668_);
v_a_2659_ = v_b_2654_;
goto v___jp_2658_;
}
}
else
{
lean_object* v_a_2671_; lean_object* v___x_2673_; uint8_t v_isShared_2674_; uint8_t v_isSharedCheck_2678_; 
lean_dec_ref(v_b_2654_);
v_a_2671_ = lean_ctor_get(v___x_2667_, 0);
v_isSharedCheck_2678_ = !lean_is_exclusive(v___x_2667_);
if (v_isSharedCheck_2678_ == 0)
{
v___x_2673_ = v___x_2667_;
v_isShared_2674_ = v_isSharedCheck_2678_;
goto v_resetjp_2672_;
}
else
{
lean_inc(v_a_2671_);
lean_dec(v___x_2667_);
v___x_2673_ = lean_box(0);
v_isShared_2674_ = v_isSharedCheck_2678_;
goto v_resetjp_2672_;
}
v_resetjp_2672_:
{
lean_object* v___x_2676_; 
if (v_isShared_2674_ == 0)
{
v___x_2676_ = v___x_2673_;
goto v_reusejp_2675_;
}
else
{
lean_object* v_reuseFailAlloc_2677_; 
v_reuseFailAlloc_2677_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2677_, 0, v_a_2671_);
v___x_2676_ = v_reuseFailAlloc_2677_;
goto v_reusejp_2675_;
}
v_reusejp_2675_:
{
return v___x_2676_;
}
}
}
}
v___jp_2658_:
{
size_t v___x_2660_; size_t v___x_2661_; 
v___x_2660_ = ((size_t)1ULL);
v___x_2661_ = lean_usize_add(v_i_2653_, v___x_2660_);
v_i_2653_ = v___x_2661_;
v_b_2654_ = v_a_2659_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_IR_toIR_spec__0___boxed(lean_object* v_as_2679_, lean_object* v_sz_2680_, lean_object* v_i_2681_, lean_object* v_b_2682_, lean_object* v___y_2683_, lean_object* v___y_2684_, lean_object* v___y_2685_){
_start:
{
size_t v_sz_boxed_2686_; size_t v_i_boxed_2687_; lean_object* v_res_2688_; 
v_sz_boxed_2686_ = lean_unbox_usize(v_sz_2680_);
lean_dec(v_sz_2680_);
v_i_boxed_2687_ = lean_unbox_usize(v_i_2681_);
lean_dec(v_i_2681_);
v_res_2688_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_IR_toIR_spec__0(v_as_2679_, v_sz_boxed_2686_, v_i_boxed_2687_, v_b_2682_, v___y_2683_, v___y_2684_);
lean_dec(v___y_2684_);
lean_dec_ref(v___y_2683_);
lean_dec_ref(v_as_2679_);
return v_res_2688_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_toIR(lean_object* v_decls_2691_, lean_object* v_a_2692_, lean_object* v_a_2693_){
_start:
{
lean_object* v_irDecls_2695_; size_t v_sz_2696_; size_t v___x_2697_; lean_object* v___x_2698_; 
v_irDecls_2695_ = ((lean_object*)(l_Lean_IR_toIR___closed__0));
v_sz_2696_ = lean_array_size(v_decls_2691_);
v___x_2697_ = ((size_t)0ULL);
v___x_2698_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_IR_toIR_spec__0(v_decls_2691_, v_sz_2696_, v___x_2697_, v_irDecls_2695_, v_a_2692_, v_a_2693_);
return v___x_2698_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_toIR___boxed(lean_object* v_decls_2699_, lean_object* v_a_2700_, lean_object* v_a_2701_, lean_object* v_a_2702_){
_start:
{
lean_object* v_res_2703_; 
v_res_2703_ = l_Lean_IR_toIR(v_decls_2699_, v_a_2700_, v_a_2701_);
lean_dec(v_a_2701_);
lean_dec_ref(v_a_2700_);
lean_dec_ref(v_decls_2699_);
return v_res_2703_;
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
