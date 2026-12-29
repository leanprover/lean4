// Lean compiler output
// Module: Lean.Compiler.IR.ToIR
// Imports: public import Lean.Compiler.IR.CompilerM public import Lean.Compiler.IR.ToIRType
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
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t l_List_isEmpty___redArg(lean_object*);
lean_object* l_Lean_IR_mkDummyExternDecl(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_IR_declMapExt;
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_object*, lean_object*, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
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
static lean_once_cell_t l_panic___at___00Lean_IR_ToIR_lowerCode_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Lean_IR_ToIR_lowerCode_spec__1___closed__0;
static const lean_closure_object l_panic___at___00Lean_IR_ToIR_lowerCode_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_IR_ToIR_lowerCode_spec__1___closed__1 = (const lean_object*)&l_panic___at___00Lean_IR_ToIR_lowerCode_spec__1___closed__1_value;
static const lean_closure_object l_panic___at___00Lean_IR_ToIR_lowerCode_spec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_IR_ToIR_lowerCode_spec__1___closed__2 = (const lean_object*)&l_panic___at___00Lean_IR_ToIR_lowerCode_spec__1___closed__2_value;
LEAN_EXPORT lean_object* l_panic___at___00Lean_IR_ToIR_lowerCode_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_IR_ToIR_lowerCode_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__3___redArg(size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__2___redArg(size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__6(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_withGetFVarValue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_IR_ToIR_lowerCode___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 38, .m_data = "all local functions should be λ-lifted"};
static const lean_object* l_Lean_IR_ToIR_lowerCode___closed__2 = (const lean_object*)&l_Lean_IR_ToIR_lowerCode___closed__2_value;
static const lean_string_object l_Lean_IR_ToIR_lowerCode___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "Lean.IR.ToIR.lowerCode"};
static const lean_object* l_Lean_IR_ToIR_lowerCode___closed__1 = (const lean_object*)&l_Lean_IR_ToIR_lowerCode___closed__1_value;
static const lean_string_object l_Lean_IR_ToIR_lowerCode___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Lean.Compiler.IR.ToIR"};
static const lean_object* l_Lean_IR_ToIR_lowerCode___closed__0 = (const lean_object*)&l_Lean_IR_ToIR_lowerCode___closed__0_value;
static lean_once_cell_t l_Lean_IR_ToIR_lowerCode___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IR_ToIR_lowerCode___closed__3;
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerAlt(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__4(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_IR_ToIR_lowerCode___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l_Lean_IR_ToIR_lowerCode___closed__4 = (const lean_object*)&l_Lean_IR_ToIR_lowerCode___closed__4_value;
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
static lean_once_cell_t l_Lean_IR_ToIR_lowerCode___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IR_ToIR_lowerCode___closed__13;
static lean_once_cell_t l_Lean_IR_ToIR_lowerCode___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IR_ToIR_lowerCode___closed__14;
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerCode(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_mkErased___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_mkErased___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_withGetFVarValue___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerAlt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerCode___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_mkErased(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_mkErased___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__2(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__3(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* v___x_7_; lean_object* v___x_8_; lean_object* v___x_9_; 
v___x_7_ = lean_unsigned_to_nat(1u);
v___x_8_ = lean_obj_once(&l_Lean_IR_ToIR_M_run___redArg___closed__1, &l_Lean_IR_ToIR_M_run___redArg___closed__1_once, _init_l_Lean_IR_ToIR_M_run___redArg___closed__1);
v___x_9_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_9_, 0, v___x_8_);
lean_ctor_set(v___x_9_, 1, v___x_8_);
lean_ctor_set(v___x_9_, 2, v___x_7_);
lean_ctor_set(v___x_9_, 3, v___x_7_);
return v___x_9_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_M_run___redArg(lean_object* v_x_10_, lean_object* v_a_11_, lean_object* v_a_12_){
_start:
{
lean_object* v___x_14_; lean_object* v___x_15_; lean_object* v___x_16_; 
v___x_14_ = lean_obj_once(&l_Lean_IR_ToIR_M_run___redArg___closed__2, &l_Lean_IR_ToIR_M_run___redArg___closed__2_once, _init_l_Lean_IR_ToIR_M_run___redArg___closed__2);
v___x_15_ = lean_st_mk_ref(v___x_14_);
lean_inc(v_a_12_);
lean_inc_ref(v_a_11_);
lean_inc(v___x_15_);
v___x_16_ = lean_apply_4(v_x_10_, v___x_15_, v_a_11_, v_a_12_, lean_box(0));
if (lean_ptr_tag(v___x_16_) == 0)
{
lean_object* v_a_17_; lean_object* v___x_19_; uint8_t v_isShared_20_; uint8_t v_isSharedCheck_25_; 
v_a_17_ = lean_ctor_get(v___x_16_, 0);
v_isSharedCheck_25_ = !lean_is_exclusive(v___x_16_);
if (v_isSharedCheck_25_ == 0)
{
v___x_19_ = v___x_16_;
v_isShared_20_ = v_isSharedCheck_25_;
goto v_resetjp_18_;
}
else
{
lean_inc(v_a_17_);
lean_dec(v___x_16_);
v___x_19_ = lean_box(0);
v_isShared_20_ = v_isSharedCheck_25_;
goto v_resetjp_18_;
}
v_resetjp_18_:
{
lean_object* v___x_21_; lean_object* v___x_23_; 
v___x_21_ = lean_st_ref_get(v___x_15_);
lean_dec(v___x_15_);
lean_dec(v___x_21_);
if (v_isShared_20_ == 0)
{
v___x_23_ = v___x_19_;
goto v_reusejp_22_;
}
else
{
lean_object* v_reuseFailAlloc_24_; 
v_reuseFailAlloc_24_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_24_, 0, v_a_17_);
v___x_23_ = v_reuseFailAlloc_24_;
goto v_reusejp_22_;
}
v_reusejp_22_:
{
return v___x_23_;
}
}
}
else
{
lean_dec(v___x_15_);
return v___x_16_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_M_run___redArg___boxed(lean_object* v_x_26_, lean_object* v_a_27_, lean_object* v_a_28_, lean_object* v_a_29_){
_start:
{
lean_object* v_res_30_; 
v_res_30_ = l_Lean_IR_ToIR_M_run___redArg(v_x_26_, v_a_27_, v_a_28_);
lean_dec(v_a_28_);
lean_dec_ref(v_a_27_);
return v_res_30_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_M_run(lean_object* v_00_u03b1_31_, lean_object* v_x_32_, lean_object* v_a_33_, lean_object* v_a_34_){
_start:
{
lean_object* v___x_36_; 
v___x_36_ = l_Lean_IR_ToIR_M_run___redArg(v_x_32_, v_a_33_, v_a_34_);
return v___x_36_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_M_run___boxed(lean_object* v_00_u03b1_37_, lean_object* v_x_38_, lean_object* v_a_39_, lean_object* v_a_40_, lean_object* v_a_41_){
_start:
{
lean_object* v_res_42_; 
v_res_42_ = l_Lean_IR_ToIR_M_run(v_00_u03b1_37_, v_x_38_, v_a_39_, v_a_40_);
lean_dec(v_a_40_);
lean_dec_ref(v_a_39_);
return v_res_42_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0_spec__0_spec__1(lean_object* v_msg_43_){
_start:
{
lean_object* v___x_44_; lean_object* v___x_45_; 
v___x_44_ = l_Lean_IR_instInhabitedArg_default;
v___x_45_ = lean_panic_fn_borrowed(v___x_44_, v_msg_43_);
return v___x_45_;
}
}
static lean_object* _init_l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0_spec__0___closed__3(void){
_start:
{
lean_object* v___x_49_; lean_object* v___x_50_; lean_object* v___x_51_; lean_object* v___x_52_; lean_object* v___x_53_; lean_object* v___x_54_; 
v___x_49_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0_spec__0___closed__2));
v___x_50_ = lean_unsigned_to_nat(11u);
v___x_51_ = lean_unsigned_to_nat(163u);
v___x_52_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0_spec__0___closed__1));
v___x_53_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0_spec__0___closed__0));
v___x_54_ = l_mkPanicMessageWithDecl(v___x_53_, v___x_52_, v___x_51_, v___x_50_, v___x_49_);
return v___x_54_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0_spec__0(lean_object* v_a_55_, lean_object* v_x_56_){
_start:
{
if (!lean_is_scalar(v_x_56_))
{
lean_object* v_key_59_; lean_object* v_value_60_; lean_object* v_tail_61_; uint8_t v___x_62_; 
v_key_59_ = lean_ctor_get(v_x_56_, 0);
v_value_60_ = lean_ctor_get(v_x_56_, 1);
v_tail_61_ = lean_ctor_get(v_x_56_, 2);
v___x_62_ = l_Lean_instBEqFVarId_beq(v_key_59_, v_a_55_);
if (v___x_62_ == 0)
{
v_x_56_ = v_tail_61_;
goto _start;
}
else
{
lean_inc(v_value_60_);
return v_value_60_;
}
}
else
{
lean_object* v___x_57_; lean_object* v___x_58_; 
v___x_57_ = lean_obj_once(&l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0_spec__0___closed__3, &l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0_spec__0___closed__3_once, _init_l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0_spec__0___closed__3);
v___x_58_ = l_panic___at___00Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0_spec__0_spec__1(v___x_57_);
return v___x_58_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0_spec__0___boxed(lean_object* v_a_64_, lean_object* v_x_65_){
_start:
{
lean_object* v_res_66_; 
v_res_66_ = l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0_spec__0(v_a_64_, v_x_65_);
lean_dec(v_x_65_);
lean_dec(v_a_64_);
return v_res_66_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0(lean_object* v_m_67_, lean_object* v_a_68_){
_start:
{
lean_object* v_buckets_69_; lean_object* v___x_70_; uint64_t v___x_71_; uint64_t v___x_72_; uint64_t v___x_73_; uint64_t v_fold_74_; uint64_t v___x_75_; uint64_t v___x_76_; uint64_t v___x_77_; size_t v___x_78_; size_t v___x_79_; size_t v___x_80_; size_t v___x_81_; size_t v___x_82_; lean_object* v___x_83_; lean_object* v___x_84_; 
v_buckets_69_ = lean_ctor_get(v_m_67_, 1);
v___x_70_ = lean_array_get_size(v_buckets_69_);
v___x_71_ = l_Lean_instHashableFVarId_hash(v_a_68_);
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
v___x_83_ = lean_array_uget_borrowed(v_buckets_69_, v___x_82_);
v___x_84_ = l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0_spec__0(v_a_68_, v___x_83_);
return v___x_84_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0___boxed(lean_object* v_m_85_, lean_object* v_a_86_){
_start:
{
lean_object* v_res_87_; 
v_res_87_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0(v_m_85_, v_a_86_);
lean_dec(v_a_86_);
lean_dec_ref(v_m_85_);
return v_res_87_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_getFVarValue___redArg(lean_object* v_fvarId_88_, lean_object* v_a_89_){
_start:
{
lean_object* v___x_91_; lean_object* v_vars_92_; lean_object* v___x_93_; lean_object* v___x_94_; 
v___x_91_ = lean_st_ref_get(v_a_89_);
v_vars_92_ = lean_ctor_get(v___x_91_, 0);
lean_inc_ref(v_vars_92_);
lean_dec(v___x_91_);
v___x_93_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0(v_vars_92_, v_fvarId_88_);
lean_dec_ref(v_vars_92_);
v___x_94_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_94_, 0, v___x_93_);
return v___x_94_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_getFVarValue___redArg___boxed(lean_object* v_fvarId_95_, lean_object* v_a_96_, lean_object* v_a_97_){
_start:
{
lean_object* v_res_98_; 
v_res_98_ = l_Lean_IR_ToIR_getFVarValue___redArg(v_fvarId_95_, v_a_96_);
lean_dec(v_a_96_);
lean_dec(v_fvarId_95_);
return v_res_98_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_getFVarValue(lean_object* v_fvarId_99_, lean_object* v_a_100_, lean_object* v_a_101_, lean_object* v_a_102_){
_start:
{
lean_object* v___x_104_; 
v___x_104_ = l_Lean_IR_ToIR_getFVarValue___redArg(v_fvarId_99_, v_a_100_);
return v___x_104_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_getFVarValue___boxed(lean_object* v_fvarId_105_, lean_object* v_a_106_, lean_object* v_a_107_, lean_object* v_a_108_, lean_object* v_a_109_){
_start:
{
lean_object* v_res_110_; 
v_res_110_ = l_Lean_IR_ToIR_getFVarValue(v_fvarId_105_, v_a_106_, v_a_107_, v_a_108_);
lean_dec(v_a_108_);
lean_dec_ref(v_a_107_);
lean_dec(v_a_106_);
lean_dec(v_fvarId_105_);
return v_res_110_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getJoinPointValue_spec__0_spec__0_spec__1(lean_object* v_msg_111_){
_start:
{
lean_object* v___x_112_; lean_object* v___x_113_; 
v___x_112_ = lean_unsigned_to_nat(0u);
v___x_113_ = lean_panic_fn_borrowed(v___x_112_, v_msg_111_);
return v___x_113_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getJoinPointValue_spec__0_spec__0(lean_object* v_a_114_, lean_object* v_x_115_){
_start:
{
if (!lean_is_scalar(v_x_115_))
{
lean_object* v_key_118_; lean_object* v_value_119_; lean_object* v_tail_120_; uint8_t v___x_121_; 
v_key_118_ = lean_ctor_get(v_x_115_, 0);
v_value_119_ = lean_ctor_get(v_x_115_, 1);
v_tail_120_ = lean_ctor_get(v_x_115_, 2);
v___x_121_ = l_Lean_instBEqFVarId_beq(v_key_118_, v_a_114_);
if (v___x_121_ == 0)
{
v_x_115_ = v_tail_120_;
goto _start;
}
else
{
lean_inc(v_value_119_);
return v_value_119_;
}
}
else
{
lean_object* v___x_116_; lean_object* v___x_117_; 
v___x_116_ = lean_obj_once(&l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0_spec__0___closed__3, &l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0_spec__0___closed__3_once, _init_l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0_spec__0___closed__3);
v___x_117_ = l_panic___at___00Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getJoinPointValue_spec__0_spec__0_spec__1(v___x_116_);
return v___x_117_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getJoinPointValue_spec__0_spec__0___boxed(lean_object* v_a_123_, lean_object* v_x_124_){
_start:
{
lean_object* v_res_125_; 
v_res_125_ = l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getJoinPointValue_spec__0_spec__0(v_a_123_, v_x_124_);
lean_dec(v_x_124_);
lean_dec(v_a_123_);
return v_res_125_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getJoinPointValue_spec__0(lean_object* v_m_126_, lean_object* v_a_127_){
_start:
{
lean_object* v_buckets_128_; lean_object* v___x_129_; uint64_t v___x_130_; uint64_t v___x_131_; uint64_t v___x_132_; uint64_t v_fold_133_; uint64_t v___x_134_; uint64_t v___x_135_; uint64_t v___x_136_; size_t v___x_137_; size_t v___x_138_; size_t v___x_139_; size_t v___x_140_; size_t v___x_141_; lean_object* v___x_142_; lean_object* v___x_143_; 
v_buckets_128_ = lean_ctor_get(v_m_126_, 1);
v___x_129_ = lean_array_get_size(v_buckets_128_);
v___x_130_ = l_Lean_instHashableFVarId_hash(v_a_127_);
v___x_131_ = 32ULL;
v___x_132_ = lean_uint64_shift_right(v___x_130_, v___x_131_);
v_fold_133_ = lean_uint64_xor(v___x_130_, v___x_132_);
v___x_134_ = 16ULL;
v___x_135_ = lean_uint64_shift_right(v_fold_133_, v___x_134_);
v___x_136_ = lean_uint64_xor(v_fold_133_, v___x_135_);
v___x_137_ = lean_uint64_to_usize(v___x_136_);
v___x_138_ = lean_usize_of_nat(v___x_129_);
v___x_139_ = ((size_t)1ULL);
v___x_140_ = lean_usize_sub(v___x_138_, v___x_139_);
v___x_141_ = lean_usize_land(v___x_137_, v___x_140_);
v___x_142_ = lean_array_uget_borrowed(v_buckets_128_, v___x_141_);
v___x_143_ = l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getJoinPointValue_spec__0_spec__0(v_a_127_, v___x_142_);
return v___x_143_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getJoinPointValue_spec__0___boxed(lean_object* v_m_144_, lean_object* v_a_145_){
_start:
{
lean_object* v_res_146_; 
v_res_146_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getJoinPointValue_spec__0(v_m_144_, v_a_145_);
lean_dec(v_a_145_);
lean_dec_ref(v_m_144_);
return v_res_146_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_getJoinPointValue___redArg(lean_object* v_fvarId_147_, lean_object* v_a_148_){
_start:
{
lean_object* v___x_150_; lean_object* v_joinPoints_151_; lean_object* v___x_152_; lean_object* v___x_153_; 
v___x_150_ = lean_st_ref_get(v_a_148_);
v_joinPoints_151_ = lean_ctor_get(v___x_150_, 1);
lean_inc_ref(v_joinPoints_151_);
lean_dec(v___x_150_);
v___x_152_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getJoinPointValue_spec__0(v_joinPoints_151_, v_fvarId_147_);
lean_dec_ref(v_joinPoints_151_);
v___x_153_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_153_, 0, v___x_152_);
return v___x_153_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_getJoinPointValue___redArg___boxed(lean_object* v_fvarId_154_, lean_object* v_a_155_, lean_object* v_a_156_){
_start:
{
lean_object* v_res_157_; 
v_res_157_ = l_Lean_IR_ToIR_getJoinPointValue___redArg(v_fvarId_154_, v_a_155_);
lean_dec(v_a_155_);
lean_dec(v_fvarId_154_);
return v_res_157_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_getJoinPointValue(lean_object* v_fvarId_158_, lean_object* v_a_159_, lean_object* v_a_160_, lean_object* v_a_161_){
_start:
{
lean_object* v___x_163_; 
v___x_163_ = l_Lean_IR_ToIR_getJoinPointValue___redArg(v_fvarId_158_, v_a_159_);
return v___x_163_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_getJoinPointValue___boxed(lean_object* v_fvarId_164_, lean_object* v_a_165_, lean_object* v_a_166_, lean_object* v_a_167_, lean_object* v_a_168_){
_start:
{
lean_object* v_res_169_; 
v_res_169_ = l_Lean_IR_ToIR_getJoinPointValue(v_fvarId_164_, v_a_165_, v_a_166_, v_a_167_);
lean_dec(v_a_167_);
lean_dec_ref(v_a_166_);
lean_dec(v_a_165_);
lean_dec(v_fvarId_164_);
return v_res_169_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__0___redArg(lean_object* v_a_170_, lean_object* v_x_171_){
_start:
{
if (!lean_is_scalar(v_x_171_))
{
lean_object* v_key_173_; lean_object* v_tail_174_; uint8_t v___x_175_; 
v_key_173_ = lean_ctor_get(v_x_171_, 0);
v_tail_174_ = lean_ctor_get(v_x_171_, 2);
v___x_175_ = l_Lean_instBEqFVarId_beq(v_key_173_, v_a_170_);
if (v___x_175_ == 0)
{
v_x_171_ = v_tail_174_;
goto _start;
}
else
{
return v___x_175_;
}
}
else
{
uint8_t v___x_172_; 
v___x_172_ = 0;
return v___x_172_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__0___redArg___boxed(lean_object* v_a_177_, lean_object* v_x_178_){
_start:
{
uint8_t v_res_179_; lean_object* v_r_180_; 
v_res_179_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__0___redArg(v_a_177_, v_x_178_);
lean_dec(v_x_178_);
lean_dec(v_a_177_);
v_r_180_ = lean_box(v_res_179_);
return v_r_180_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__1_spec__2_spec__3___redArg(lean_object* v_x_181_, lean_object* v_x_182_){
_start:
{
if (!lean_is_scalar(v_x_182_))
{
lean_object* v_key_183_; lean_object* v_value_184_; lean_object* v_tail_185_; lean_object* v___x_187_; uint8_t v_isShared_188_; uint8_t v_isSharedCheck_208_; 
v_key_183_ = lean_ctor_get(v_x_182_, 0);
v_value_184_ = lean_ctor_get(v_x_182_, 1);
v_tail_185_ = lean_ctor_get(v_x_182_, 2);
v_isSharedCheck_208_ = !lean_is_exclusive(v_x_182_);
if (v_isSharedCheck_208_ == 0)
{
v___x_187_ = v_x_182_;
v_isShared_188_ = v_isSharedCheck_208_;
goto v_resetjp_186_;
}
else
{
lean_inc(v_tail_185_);
lean_inc(v_value_184_);
lean_inc(v_key_183_);
lean_dec(v_x_182_);
v___x_187_ = lean_box(0);
v_isShared_188_ = v_isSharedCheck_208_;
goto v_resetjp_186_;
}
v_resetjp_186_:
{
lean_object* v___x_189_; uint64_t v___x_190_; uint64_t v___x_191_; uint64_t v___x_192_; uint64_t v_fold_193_; uint64_t v___x_194_; uint64_t v___x_195_; uint64_t v___x_196_; size_t v___x_197_; size_t v___x_198_; size_t v___x_199_; size_t v___x_200_; size_t v___x_201_; lean_object* v___x_202_; lean_object* v___x_204_; 
v___x_189_ = lean_array_get_size(v_x_181_);
v___x_190_ = l_Lean_instHashableFVarId_hash(v_key_183_);
v___x_191_ = 32ULL;
v___x_192_ = lean_uint64_shift_right(v___x_190_, v___x_191_);
v_fold_193_ = lean_uint64_xor(v___x_190_, v___x_192_);
v___x_194_ = 16ULL;
v___x_195_ = lean_uint64_shift_right(v_fold_193_, v___x_194_);
v___x_196_ = lean_uint64_xor(v_fold_193_, v___x_195_);
v___x_197_ = lean_uint64_to_usize(v___x_196_);
v___x_198_ = lean_usize_of_nat(v___x_189_);
v___x_199_ = ((size_t)1ULL);
v___x_200_ = lean_usize_sub(v___x_198_, v___x_199_);
v___x_201_ = lean_usize_land(v___x_197_, v___x_200_);
v___x_202_ = lean_array_uget_borrowed(v_x_181_, v___x_201_);
lean_inc(v___x_202_);
if (v_isShared_188_ == 0)
{
lean_ctor_set(v___x_187_, 2, v___x_202_);
v___x_204_ = v___x_187_;
goto v_reusejp_203_;
}
else
{
lean_object* v_reuseFailAlloc_207_; 
v_reuseFailAlloc_207_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_207_, 0, v_key_183_);
lean_ctor_set(v_reuseFailAlloc_207_, 1, v_value_184_);
lean_ctor_set(v_reuseFailAlloc_207_, 2, v___x_202_);
v___x_204_ = v_reuseFailAlloc_207_;
goto v_reusejp_203_;
}
v_reusejp_203_:
{
lean_object* v___x_205_; 
v___x_205_ = lean_array_uset(v_x_181_, v___x_201_, v___x_204_);
v_x_181_ = v___x_205_;
v_x_182_ = v_tail_185_;
goto _start;
}
}
}
else
{
return v_x_181_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__1_spec__2___redArg(lean_object* v_i_209_, lean_object* v_source_210_, lean_object* v_target_211_){
_start:
{
lean_object* v___x_212_; uint8_t v___x_213_; 
v___x_212_ = lean_array_get_size(v_source_210_);
v___x_213_ = lean_nat_dec_lt(v_i_209_, v___x_212_);
if (v___x_213_ == 0)
{
lean_dec_ref(v_source_210_);
lean_dec(v_i_209_);
return v_target_211_;
}
else
{
lean_object* v_xs_214_; lean_object* v_es_215_; lean_object* v___x_216_; lean_object* v_source_217_; lean_object* v_target_218_; lean_object* v___x_219_; lean_object* v___x_220_; 
v_xs_214_ = lean_ensure_exclusive_array(v_source_210_);
v_es_215_ = lean_array_fget_borrowed(v_xs_214_, v_i_209_);
v___x_216_ = lean_box(0);
v_source_217_ = lean_array_fset_exclusive_no_dec(v_xs_214_, v_i_209_, v___x_216_);
v_target_218_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__1_spec__2_spec__3___redArg(v_target_211_, v_es_215_);
v___x_219_ = lean_unsigned_to_nat(1u);
v___x_220_ = lean_nat_add(v_i_209_, v___x_219_);
lean_dec(v_i_209_);
v_i_209_ = v___x_220_;
v_source_210_ = v_source_217_;
v_target_211_ = v_target_218_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__1___redArg(lean_object* v_data_222_){
_start:
{
lean_object* v___x_223_; lean_object* v___x_224_; lean_object* v_nbuckets_225_; lean_object* v___x_226_; lean_object* v___x_227_; lean_object* v___x_228_; lean_object* v___x_229_; lean_object* v___x_230_; 
v___x_223_ = lean_array_get_size(v_data_222_);
v___x_224_ = lean_unsigned_to_nat(2u);
v_nbuckets_225_ = lean_nat_mul(v___x_223_, v___x_224_);
v___x_226_ = lean_unsigned_to_nat(0u);
v___x_227_ = lean_box(0);
v___x_228_ = lean_mk_array(v_nbuckets_225_, v___x_227_);
v___x_229_ = lean_array_propagate_mark(v_data_222_, v___x_228_);
v___x_230_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__1_spec__2___redArg(v___x_226_, v_data_222_, v___x_229_);
return v___x_230_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0___redArg(lean_object* v_m_231_, lean_object* v_a_232_, lean_object* v_b_233_){
_start:
{
lean_object* v_size_234_; lean_object* v_buckets_235_; lean_object* v___x_236_; uint64_t v___x_237_; uint64_t v___x_238_; uint64_t v___x_239_; uint64_t v_fold_240_; uint64_t v___x_241_; uint64_t v___x_242_; uint64_t v___x_243_; size_t v___x_244_; size_t v___x_245_; size_t v___x_246_; size_t v___x_247_; size_t v___x_248_; lean_object* v_bkt_249_; uint8_t v___x_250_; 
v_size_234_ = lean_ctor_get(v_m_231_, 0);
v_buckets_235_ = lean_ctor_get(v_m_231_, 1);
v___x_236_ = lean_array_get_size(v_buckets_235_);
v___x_237_ = l_Lean_instHashableFVarId_hash(v_a_232_);
v___x_238_ = 32ULL;
v___x_239_ = lean_uint64_shift_right(v___x_237_, v___x_238_);
v_fold_240_ = lean_uint64_xor(v___x_237_, v___x_239_);
v___x_241_ = 16ULL;
v___x_242_ = lean_uint64_shift_right(v_fold_240_, v___x_241_);
v___x_243_ = lean_uint64_xor(v_fold_240_, v___x_242_);
v___x_244_ = lean_uint64_to_usize(v___x_243_);
v___x_245_ = lean_usize_of_nat(v___x_236_);
v___x_246_ = ((size_t)1ULL);
v___x_247_ = lean_usize_sub(v___x_245_, v___x_246_);
v___x_248_ = lean_usize_land(v___x_244_, v___x_247_);
v_bkt_249_ = lean_array_uget_borrowed(v_buckets_235_, v___x_248_);
v___x_250_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__0___redArg(v_a_232_, v_bkt_249_);
if (v___x_250_ == 0)
{
lean_object* v___x_252_; uint8_t v_isShared_253_; uint8_t v_isSharedCheck_271_; 
lean_inc_ref(v_buckets_235_);
lean_inc(v_size_234_);
v_isSharedCheck_271_ = !lean_is_exclusive(v_m_231_);
if (v_isSharedCheck_271_ == 0)
{
lean_object* v_unused_272_; lean_object* v_unused_273_; 
v_unused_272_ = lean_ctor_get(v_m_231_, 1);
lean_dec(v_unused_272_);
v_unused_273_ = lean_ctor_get(v_m_231_, 0);
lean_dec(v_unused_273_);
v___x_252_ = v_m_231_;
v_isShared_253_ = v_isSharedCheck_271_;
goto v_resetjp_251_;
}
else
{
lean_dec(v_m_231_);
v___x_252_ = lean_box(0);
v_isShared_253_ = v_isSharedCheck_271_;
goto v_resetjp_251_;
}
v_resetjp_251_:
{
lean_object* v___x_254_; lean_object* v_size_x27_255_; lean_object* v___x_256_; lean_object* v_buckets_x27_257_; lean_object* v___x_258_; lean_object* v___x_259_; lean_object* v___x_260_; lean_object* v___x_261_; lean_object* v___x_262_; uint8_t v___x_263_; 
v___x_254_ = lean_unsigned_to_nat(1u);
v_size_x27_255_ = lean_nat_add(v_size_234_, v___x_254_);
lean_dec(v_size_234_);
lean_inc(v_bkt_249_);
v___x_256_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_256_, 0, v_a_232_);
lean_ctor_set(v___x_256_, 1, v_b_233_);
lean_ctor_set(v___x_256_, 2, v_bkt_249_);
v_buckets_x27_257_ = lean_array_uset(v_buckets_235_, v___x_248_, v___x_256_);
v___x_258_ = lean_unsigned_to_nat(4u);
v___x_259_ = lean_nat_mul(v_size_x27_255_, v___x_258_);
v___x_260_ = lean_unsigned_to_nat(3u);
v___x_261_ = lean_nat_div(v___x_259_, v___x_260_);
lean_dec(v___x_259_);
v___x_262_ = lean_array_get_size(v_buckets_x27_257_);
v___x_263_ = lean_nat_dec_le(v___x_261_, v___x_262_);
lean_dec(v___x_261_);
if (v___x_263_ == 0)
{
lean_object* v_val_264_; lean_object* v___x_266_; 
v_val_264_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__1___redArg(v_buckets_x27_257_);
if (v_isShared_253_ == 0)
{
lean_ctor_set(v___x_252_, 1, v_val_264_);
lean_ctor_set(v___x_252_, 0, v_size_x27_255_);
v___x_266_ = v___x_252_;
goto v_reusejp_265_;
}
else
{
lean_object* v_reuseFailAlloc_267_; 
v_reuseFailAlloc_267_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_267_, 0, v_size_x27_255_);
lean_ctor_set(v_reuseFailAlloc_267_, 1, v_val_264_);
v___x_266_ = v_reuseFailAlloc_267_;
goto v_reusejp_265_;
}
v_reusejp_265_:
{
return v___x_266_;
}
}
else
{
lean_object* v___x_269_; 
if (v_isShared_253_ == 0)
{
lean_ctor_set(v___x_252_, 1, v_buckets_x27_257_);
lean_ctor_set(v___x_252_, 0, v_size_x27_255_);
v___x_269_ = v___x_252_;
goto v_reusejp_268_;
}
else
{
lean_object* v_reuseFailAlloc_270_; 
v_reuseFailAlloc_270_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_270_, 0, v_size_x27_255_);
lean_ctor_set(v_reuseFailAlloc_270_, 1, v_buckets_x27_257_);
v___x_269_ = v_reuseFailAlloc_270_;
goto v_reusejp_268_;
}
v_reusejp_268_:
{
return v___x_269_;
}
}
}
}
else
{
lean_dec(v_b_233_);
lean_dec(v_a_232_);
return v_m_231_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_bindVar___redArg(lean_object* v_fvarId_274_, lean_object* v_a_275_){
_start:
{
lean_object* v___x_277_; lean_object* v_vars_278_; lean_object* v_joinPoints_279_; lean_object* v_nextVarId_280_; lean_object* v_nextJpId_281_; lean_object* v___x_283_; uint8_t v_isShared_284_; uint8_t v_isSharedCheck_294_; 
v___x_277_ = lean_st_ref_take(v_a_275_);
v_vars_278_ = lean_ctor_get(v___x_277_, 0);
v_joinPoints_279_ = lean_ctor_get(v___x_277_, 1);
v_nextVarId_280_ = lean_ctor_get(v___x_277_, 2);
v_nextJpId_281_ = lean_ctor_get(v___x_277_, 3);
v_isSharedCheck_294_ = !lean_is_exclusive(v___x_277_);
if (v_isSharedCheck_294_ == 0)
{
v___x_283_ = v___x_277_;
v_isShared_284_ = v_isSharedCheck_294_;
goto v_resetjp_282_;
}
else
{
lean_inc(v_nextJpId_281_);
lean_inc(v_nextVarId_280_);
lean_inc(v_joinPoints_279_);
lean_inc(v_vars_278_);
lean_dec(v___x_277_);
v___x_283_ = lean_box(0);
v_isShared_284_ = v_isSharedCheck_294_;
goto v_resetjp_282_;
}
v_resetjp_282_:
{
lean_object* v___x_285_; lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v___x_288_; lean_object* v___x_290_; 
lean_inc(v_nextVarId_280_);
v___x_285_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_285_, 0, v_nextVarId_280_);
v___x_286_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0___redArg(v_vars_278_, v_fvarId_274_, v___x_285_);
v___x_287_ = lean_unsigned_to_nat(1u);
v___x_288_ = lean_nat_add(v_nextVarId_280_, v___x_287_);
if (v_isShared_284_ == 0)
{
lean_ctor_set(v___x_283_, 2, v___x_288_);
lean_ctor_set(v___x_283_, 0, v___x_286_);
v___x_290_ = v___x_283_;
goto v_reusejp_289_;
}
else
{
lean_object* v_reuseFailAlloc_293_; 
v_reuseFailAlloc_293_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_293_, 0, v___x_286_);
lean_ctor_set(v_reuseFailAlloc_293_, 1, v_joinPoints_279_);
lean_ctor_set(v_reuseFailAlloc_293_, 2, v___x_288_);
lean_ctor_set(v_reuseFailAlloc_293_, 3, v_nextJpId_281_);
v___x_290_ = v_reuseFailAlloc_293_;
goto v_reusejp_289_;
}
v_reusejp_289_:
{
lean_object* v___x_291_; lean_object* v___x_292_; 
v___x_291_ = lean_st_ref_put(v_a_275_, v___x_290_);
v___x_292_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_292_, 0, v_nextVarId_280_);
return v___x_292_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_bindVar___redArg___boxed(lean_object* v_fvarId_295_, lean_object* v_a_296_, lean_object* v_a_297_){
_start:
{
lean_object* v_res_298_; 
v_res_298_ = l_Lean_IR_ToIR_bindVar___redArg(v_fvarId_295_, v_a_296_);
lean_dec(v_a_296_);
return v_res_298_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_bindVar(lean_object* v_fvarId_299_, lean_object* v_a_300_, lean_object* v_a_301_, lean_object* v_a_302_){
_start:
{
lean_object* v___x_304_; 
v___x_304_ = l_Lean_IR_ToIR_bindVar___redArg(v_fvarId_299_, v_a_300_);
return v___x_304_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_bindVar___boxed(lean_object* v_fvarId_305_, lean_object* v_a_306_, lean_object* v_a_307_, lean_object* v_a_308_, lean_object* v_a_309_){
_start:
{
lean_object* v_res_310_; 
v_res_310_ = l_Lean_IR_ToIR_bindVar(v_fvarId_305_, v_a_306_, v_a_307_, v_a_308_);
lean_dec(v_a_308_);
lean_dec_ref(v_a_307_);
lean_dec(v_a_306_);
return v_res_310_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0(lean_object* v_00_u03b2_311_, lean_object* v_m_312_, lean_object* v_a_313_, lean_object* v_b_314_){
_start:
{
lean_object* v___x_315_; 
v___x_315_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0___redArg(v_m_312_, v_a_313_, v_b_314_);
return v___x_315_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__0(lean_object* v_00_u03b2_316_, lean_object* v_a_317_, lean_object* v_x_318_){
_start:
{
uint8_t v___x_319_; 
v___x_319_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__0___redArg(v_a_317_, v_x_318_);
return v___x_319_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__0___boxed(lean_object* v_00_u03b2_320_, lean_object* v_a_321_, lean_object* v_x_322_){
_start:
{
uint8_t v_res_323_; lean_object* v_r_324_; 
v_res_323_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__0(v_00_u03b2_320_, v_a_321_, v_x_322_);
lean_dec(v_x_322_);
lean_dec(v_a_321_);
v_r_324_ = lean_box(v_res_323_);
return v_r_324_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__1(lean_object* v_00_u03b2_325_, lean_object* v_data_326_){
_start:
{
lean_object* v___x_327_; 
v___x_327_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__1___redArg(v_data_326_);
return v___x_327_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_328_, lean_object* v_i_329_, lean_object* v_source_330_, lean_object* v_target_331_){
_start:
{
lean_object* v___x_332_; 
v___x_332_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__1_spec__2___redArg(v_i_329_, v_source_330_, v_target_331_);
return v___x_332_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_333_, lean_object* v_x_334_, lean_object* v_x_335_){
_start:
{
lean_object* v___x_336_; 
v___x_336_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__1_spec__2_spec__3___redArg(v_x_334_, v_x_335_);
return v___x_336_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_bindJoinPoint___redArg(lean_object* v_fvarId_337_, lean_object* v_a_338_){
_start:
{
lean_object* v___x_340_; lean_object* v_vars_341_; lean_object* v_joinPoints_342_; lean_object* v_nextVarId_343_; lean_object* v_nextJpId_344_; lean_object* v___x_346_; uint8_t v_isShared_347_; uint8_t v_isSharedCheck_356_; 
v___x_340_ = lean_st_ref_take(v_a_338_);
v_vars_341_ = lean_ctor_get(v___x_340_, 0);
v_joinPoints_342_ = lean_ctor_get(v___x_340_, 1);
v_nextVarId_343_ = lean_ctor_get(v___x_340_, 2);
v_nextJpId_344_ = lean_ctor_get(v___x_340_, 3);
v_isSharedCheck_356_ = !lean_is_exclusive(v___x_340_);
if (v_isSharedCheck_356_ == 0)
{
v___x_346_ = v___x_340_;
v_isShared_347_ = v_isSharedCheck_356_;
goto v_resetjp_345_;
}
else
{
lean_inc(v_nextJpId_344_);
lean_inc(v_nextVarId_343_);
lean_inc(v_joinPoints_342_);
lean_inc(v_vars_341_);
lean_dec(v___x_340_);
v___x_346_ = lean_box(0);
v_isShared_347_ = v_isSharedCheck_356_;
goto v_resetjp_345_;
}
v_resetjp_345_:
{
lean_object* v___x_348_; lean_object* v___x_349_; lean_object* v___x_350_; lean_object* v___x_352_; 
lean_inc(v_nextJpId_344_);
v___x_348_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0___redArg(v_joinPoints_342_, v_fvarId_337_, v_nextJpId_344_);
v___x_349_ = lean_unsigned_to_nat(1u);
v___x_350_ = lean_nat_add(v_nextJpId_344_, v___x_349_);
if (v_isShared_347_ == 0)
{
lean_ctor_set(v___x_346_, 3, v___x_350_);
lean_ctor_set(v___x_346_, 1, v___x_348_);
v___x_352_ = v___x_346_;
goto v_reusejp_351_;
}
else
{
lean_object* v_reuseFailAlloc_355_; 
v_reuseFailAlloc_355_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_355_, 0, v_vars_341_);
lean_ctor_set(v_reuseFailAlloc_355_, 1, v___x_348_);
lean_ctor_set(v_reuseFailAlloc_355_, 2, v_nextVarId_343_);
lean_ctor_set(v_reuseFailAlloc_355_, 3, v___x_350_);
v___x_352_ = v_reuseFailAlloc_355_;
goto v_reusejp_351_;
}
v_reusejp_351_:
{
lean_object* v___x_353_; lean_object* v___x_354_; 
v___x_353_ = lean_st_ref_put(v_a_338_, v___x_352_);
v___x_354_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_354_, 0, v_nextJpId_344_);
return v___x_354_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_bindJoinPoint___redArg___boxed(lean_object* v_fvarId_357_, lean_object* v_a_358_, lean_object* v_a_359_){
_start:
{
lean_object* v_res_360_; 
v_res_360_ = l_Lean_IR_ToIR_bindJoinPoint___redArg(v_fvarId_357_, v_a_358_);
lean_dec(v_a_358_);
return v_res_360_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_bindJoinPoint(lean_object* v_fvarId_361_, lean_object* v_a_362_, lean_object* v_a_363_, lean_object* v_a_364_){
_start:
{
lean_object* v___x_366_; 
v___x_366_ = l_Lean_IR_ToIR_bindJoinPoint___redArg(v_fvarId_361_, v_a_362_);
return v___x_366_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_bindJoinPoint___boxed(lean_object* v_fvarId_367_, lean_object* v_a_368_, lean_object* v_a_369_, lean_object* v_a_370_, lean_object* v_a_371_){
_start:
{
lean_object* v_res_372_; 
v_res_372_ = l_Lean_IR_ToIR_bindJoinPoint(v_fvarId_367_, v_a_368_, v_a_369_, v_a_370_);
lean_dec(v_a_370_);
lean_dec_ref(v_a_369_);
lean_dec(v_a_368_);
return v_res_372_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_bindErased___redArg(lean_object* v_fvarId_373_, lean_object* v_a_374_){
_start:
{
lean_object* v___x_376_; lean_object* v_vars_377_; lean_object* v_joinPoints_378_; lean_object* v_nextVarId_379_; lean_object* v_nextJpId_380_; lean_object* v___x_382_; uint8_t v_isShared_383_; uint8_t v_isSharedCheck_392_; 
v___x_376_ = lean_st_ref_take(v_a_374_);
v_vars_377_ = lean_ctor_get(v___x_376_, 0);
v_joinPoints_378_ = lean_ctor_get(v___x_376_, 1);
v_nextVarId_379_ = lean_ctor_get(v___x_376_, 2);
v_nextJpId_380_ = lean_ctor_get(v___x_376_, 3);
v_isSharedCheck_392_ = !lean_is_exclusive(v___x_376_);
if (v_isSharedCheck_392_ == 0)
{
v___x_382_ = v___x_376_;
v_isShared_383_ = v_isSharedCheck_392_;
goto v_resetjp_381_;
}
else
{
lean_inc(v_nextJpId_380_);
lean_inc(v_nextVarId_379_);
lean_inc(v_joinPoints_378_);
lean_inc(v_vars_377_);
lean_dec(v___x_376_);
v___x_382_ = lean_box(0);
v_isShared_383_ = v_isSharedCheck_392_;
goto v_resetjp_381_;
}
v_resetjp_381_:
{
lean_object* v___x_384_; lean_object* v___x_385_; lean_object* v___x_386_; lean_object* v___x_388_; 
v___x_384_ = lean_box(0);
v___x_385_ = lean_box(1);
v___x_386_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0___redArg(v_vars_377_, v_fvarId_373_, v___x_385_);
if (v_isShared_383_ == 0)
{
lean_ctor_set(v___x_382_, 0, v___x_386_);
v___x_388_ = v___x_382_;
goto v_reusejp_387_;
}
else
{
lean_object* v_reuseFailAlloc_391_; 
v_reuseFailAlloc_391_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_391_, 0, v___x_386_);
lean_ctor_set(v_reuseFailAlloc_391_, 1, v_joinPoints_378_);
lean_ctor_set(v_reuseFailAlloc_391_, 2, v_nextVarId_379_);
lean_ctor_set(v_reuseFailAlloc_391_, 3, v_nextJpId_380_);
v___x_388_ = v_reuseFailAlloc_391_;
goto v_reusejp_387_;
}
v_reusejp_387_:
{
lean_object* v___x_389_; lean_object* v___x_390_; 
v___x_389_ = lean_st_ref_put(v_a_374_, v___x_388_);
v___x_390_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_390_, 0, v___x_384_);
return v___x_390_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_bindErased___redArg___boxed(lean_object* v_fvarId_393_, lean_object* v_a_394_, lean_object* v_a_395_){
_start:
{
lean_object* v_res_396_; 
v_res_396_ = l_Lean_IR_ToIR_bindErased___redArg(v_fvarId_393_, v_a_394_);
lean_dec(v_a_394_);
return v_res_396_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_bindErased(lean_object* v_fvarId_397_, lean_object* v_a_398_, lean_object* v_a_399_, lean_object* v_a_400_){
_start:
{
lean_object* v___x_402_; 
v___x_402_ = l_Lean_IR_ToIR_bindErased___redArg(v_fvarId_397_, v_a_398_);
return v___x_402_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_bindErased___boxed(lean_object* v_fvarId_403_, lean_object* v_a_404_, lean_object* v_a_405_, lean_object* v_a_406_, lean_object* v_a_407_){
_start:
{
lean_object* v_res_408_; 
v_res_408_ = l_Lean_IR_ToIR_bindErased(v_fvarId_403_, v_a_404_, v_a_405_, v_a_406_);
lean_dec(v_a_406_);
lean_dec_ref(v_a_405_);
lean_dec(v_a_404_);
return v_res_408_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_addDecl___redArg___lam__0(lean_object* v_addEntryFn_409_, lean_object* v_d_410_, lean_object* v_s_411_){
_start:
{
lean_object* v_importedEntries_412_; lean_object* v_state_413_; lean_object* v___x_415_; uint8_t v_isShared_416_; uint8_t v_isSharedCheck_421_; 
v_importedEntries_412_ = lean_ctor_get(v_s_411_, 0);
v_state_413_ = lean_ctor_get(v_s_411_, 1);
v_isSharedCheck_421_ = !lean_is_exclusive(v_s_411_);
if (v_isSharedCheck_421_ == 0)
{
v___x_415_ = v_s_411_;
v_isShared_416_ = v_isSharedCheck_421_;
goto v_resetjp_414_;
}
else
{
lean_inc(v_state_413_);
lean_inc(v_importedEntries_412_);
lean_dec(v_s_411_);
v___x_415_ = lean_box(0);
v_isShared_416_ = v_isSharedCheck_421_;
goto v_resetjp_414_;
}
v_resetjp_414_:
{
lean_object* v_state_417_; lean_object* v___x_419_; 
v_state_417_ = lean_apply_2(v_addEntryFn_409_, v_state_413_, v_d_410_);
if (v_isShared_416_ == 0)
{
lean_ctor_set(v___x_415_, 1, v_state_417_);
v___x_419_ = v___x_415_;
goto v_reusejp_418_;
}
else
{
lean_object* v_reuseFailAlloc_420_; 
v_reuseFailAlloc_420_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_420_, 0, v_importedEntries_412_);
lean_ctor_set(v_reuseFailAlloc_420_, 1, v_state_417_);
v___x_419_ = v_reuseFailAlloc_420_;
goto v_reusejp_418_;
}
v_reusejp_418_:
{
return v___x_419_;
}
}
}
}
static lean_object* _init_l_Lean_IR_ToIR_addDecl___redArg___closed__0(void){
_start:
{
lean_object* v___x_422_; 
v___x_422_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_422_;
}
}
static lean_object* _init_l_Lean_IR_ToIR_addDecl___redArg___closed__1(void){
_start:
{
lean_object* v___x_423_; lean_object* v___x_424_; 
v___x_423_ = lean_obj_once(&l_Lean_IR_ToIR_addDecl___redArg___closed__0, &l_Lean_IR_ToIR_addDecl___redArg___closed__0_once, _init_l_Lean_IR_ToIR_addDecl___redArg___closed__0);
v___x_424_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_424_, 0, v___x_423_);
return v___x_424_;
}
}
static lean_object* _init_l_Lean_IR_ToIR_addDecl___redArg___closed__2(void){
_start:
{
lean_object* v___x_425_; lean_object* v___x_426_; 
v___x_425_ = lean_obj_once(&l_Lean_IR_ToIR_addDecl___redArg___closed__1, &l_Lean_IR_ToIR_addDecl___redArg___closed__1_once, _init_l_Lean_IR_ToIR_addDecl___redArg___closed__1);
v___x_426_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_426_, 0, v___x_425_);
lean_ctor_set(v___x_426_, 1, v___x_425_);
return v___x_426_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_addDecl___redArg(lean_object* v_d_427_, lean_object* v_a_428_){
_start:
{
lean_object* v___x_430_; lean_object* v_env_431_; lean_object* v_nextMacroScope_432_; lean_object* v_ngen_433_; lean_object* v_auxDeclNGen_434_; lean_object* v_traceState_435_; lean_object* v_recordedDeps_436_; lean_object* v_messages_437_; lean_object* v_infoState_438_; lean_object* v_snapshotTasks_439_; lean_object* v___x_441_; uint8_t v_isShared_442_; uint8_t v_isSharedCheck_463_; 
v___x_430_ = lean_st_ref_take(v_a_428_);
v_env_431_ = lean_ctor_get(v___x_430_, 0);
v_nextMacroScope_432_ = lean_ctor_get(v___x_430_, 1);
v_ngen_433_ = lean_ctor_get(v___x_430_, 2);
v_auxDeclNGen_434_ = lean_ctor_get(v___x_430_, 3);
v_traceState_435_ = lean_ctor_get(v___x_430_, 4);
v_recordedDeps_436_ = lean_ctor_get(v___x_430_, 6);
v_messages_437_ = lean_ctor_get(v___x_430_, 7);
v_infoState_438_ = lean_ctor_get(v___x_430_, 8);
v_snapshotTasks_439_ = lean_ctor_get(v___x_430_, 9);
v_isSharedCheck_463_ = !lean_is_exclusive(v___x_430_);
if (v_isSharedCheck_463_ == 0)
{
lean_object* v_unused_464_; 
v_unused_464_ = lean_ctor_get(v___x_430_, 5);
lean_dec(v_unused_464_);
v___x_441_ = v___x_430_;
v_isShared_442_ = v_isSharedCheck_463_;
goto v_resetjp_440_;
}
else
{
lean_inc(v_snapshotTasks_439_);
lean_inc(v_infoState_438_);
lean_inc(v_messages_437_);
lean_inc(v_recordedDeps_436_);
lean_inc(v_traceState_435_);
lean_inc(v_auxDeclNGen_434_);
lean_inc(v_ngen_433_);
lean_inc(v_nextMacroScope_432_);
lean_inc(v_env_431_);
lean_dec(v___x_430_);
v___x_441_ = lean_box(0);
v_isShared_442_ = v_isSharedCheck_463_;
goto v_resetjp_440_;
}
v_resetjp_440_:
{
lean_object* v___x_443_; lean_object* v_toEnvExtension_444_; lean_object* v_addEntryFn_445_; lean_object* v_asyncMode_446_; uint8_t v_logWrites_447_; lean_object* v___x_448_; lean_object* v___y_450_; lean_object* v___f_457_; lean_object* v___x_458_; uint8_t v___x_459_; 
v___x_443_ = l_Lean_IR_declMapExt;
v_toEnvExtension_444_ = lean_ctor_get(v___x_443_, 0);
v_addEntryFn_445_ = lean_ctor_get(v___x_443_, 3);
v_asyncMode_446_ = lean_ctor_get(v_toEnvExtension_444_, 2);
v_logWrites_447_ = lean_ctor_get_uint8(v_toEnvExtension_444_, sizeof(void*)*6);
v___x_448_ = lean_box(0);
lean_inc(v_addEntryFn_445_);
v___f_457_ = lean_alloc_closure((void*)(l_Lean_IR_ToIR_addDecl___redArg___lam__0), 3, 2);
lean_closure_set(v___f_457_, 0, v_addEntryFn_445_);
lean_closure_set(v___f_457_, 1, v_d_427_);
v___x_458_ = lean_box(0);
v___x_459_ = 1;
if (v_logWrites_447_ == 0)
{
lean_object* v___x_460_; 
lean_inc_ref(v_toEnvExtension_444_);
v___x_460_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_444_, v_env_431_, v___f_457_, v_asyncMode_446_, v___x_458_, v___x_459_);
v___y_450_ = v___x_460_;
goto v___jp_449_;
}
else
{
lean_object* v___x_461_; lean_object* v___x_462_; 
lean_inc_ref_n(v_toEnvExtension_444_, 2);
v___x_461_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_444_, v_env_431_);
lean_dec_ref(v_env_431_);
v___x_462_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_444_, v___x_461_, v___f_457_, v_asyncMode_446_, v___x_458_, v___x_459_);
v___y_450_ = v___x_462_;
goto v___jp_449_;
}
v___jp_449_:
{
lean_object* v___x_451_; lean_object* v___x_453_; 
v___x_451_ = lean_obj_once(&l_Lean_IR_ToIR_addDecl___redArg___closed__2, &l_Lean_IR_ToIR_addDecl___redArg___closed__2_once, _init_l_Lean_IR_ToIR_addDecl___redArg___closed__2);
if (v_isShared_442_ == 0)
{
lean_ctor_set(v___x_441_, 5, v___x_451_);
lean_ctor_set(v___x_441_, 0, v___y_450_);
v___x_453_ = v___x_441_;
goto v_reusejp_452_;
}
else
{
lean_object* v_reuseFailAlloc_456_; 
v_reuseFailAlloc_456_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_456_, 0, v___y_450_);
lean_ctor_set(v_reuseFailAlloc_456_, 1, v_nextMacroScope_432_);
lean_ctor_set(v_reuseFailAlloc_456_, 2, v_ngen_433_);
lean_ctor_set(v_reuseFailAlloc_456_, 3, v_auxDeclNGen_434_);
lean_ctor_set(v_reuseFailAlloc_456_, 4, v_traceState_435_);
lean_ctor_set(v_reuseFailAlloc_456_, 5, v___x_451_);
lean_ctor_set(v_reuseFailAlloc_456_, 6, v_recordedDeps_436_);
lean_ctor_set(v_reuseFailAlloc_456_, 7, v_messages_437_);
lean_ctor_set(v_reuseFailAlloc_456_, 8, v_infoState_438_);
lean_ctor_set(v_reuseFailAlloc_456_, 9, v_snapshotTasks_439_);
v___x_453_ = v_reuseFailAlloc_456_;
goto v_reusejp_452_;
}
v_reusejp_452_:
{
lean_object* v___x_454_; lean_object* v___x_455_; 
v___x_454_ = lean_st_ref_put(v_a_428_, v___x_453_);
v___x_455_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_455_, 0, v___x_448_);
return v___x_455_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_addDecl___redArg___boxed(lean_object* v_d_465_, lean_object* v_a_466_, lean_object* v_a_467_){
_start:
{
lean_object* v_res_468_; 
v_res_468_ = l_Lean_IR_ToIR_addDecl___redArg(v_d_465_, v_a_466_);
lean_dec(v_a_466_);
return v_res_468_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_addDecl(lean_object* v_d_469_, lean_object* v_a_470_, lean_object* v_a_471_, lean_object* v_a_472_){
_start:
{
lean_object* v___x_474_; 
v___x_474_ = l_Lean_IR_ToIR_addDecl___redArg(v_d_469_, v_a_472_);
return v___x_474_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_addDecl___boxed(lean_object* v_d_475_, lean_object* v_a_476_, lean_object* v_a_477_, lean_object* v_a_478_, lean_object* v_a_479_){
_start:
{
lean_object* v_res_480_; 
v_res_480_ = l_Lean_IR_ToIR_addDecl(v_d_475_, v_a_476_, v_a_477_, v_a_478_);
lean_dec(v_a_478_);
lean_dec_ref(v_a_477_);
lean_dec(v_a_476_);
return v_res_480_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_getDeclModule___redArg(lean_object* v_fn_481_, lean_object* v_a_482_){
_start:
{
lean_object* v___x_484_; lean_object* v___x_485_; lean_object* v_env_486_; lean_object* v___x_487_; 
v___x_484_ = lean_box(0);
v___x_485_ = lean_st_ref_get(v_a_482_);
v_env_486_ = lean_ctor_get(v___x_485_, 0);
lean_inc_ref(v_env_486_);
lean_dec(v___x_485_);
v___x_487_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_486_, v_fn_481_);
if (!lean_is_scalar(v___x_487_))
{
lean_object* v_val_490_; lean_object* v___x_492_; uint8_t v_isShared_493_; uint8_t v_isSharedCheck_500_; 
v_val_490_ = lean_ctor_get(v___x_487_, 0);
v_isSharedCheck_500_ = !lean_is_exclusive(v___x_487_);
if (v_isSharedCheck_500_ == 0)
{
v___x_492_ = v___x_487_;
v_isShared_493_ = v_isSharedCheck_500_;
goto v_resetjp_491_;
}
else
{
lean_inc(v_val_490_);
lean_dec(v___x_487_);
v___x_492_ = lean_box(0);
v_isShared_493_ = v_isSharedCheck_500_;
goto v_resetjp_491_;
}
v_resetjp_491_:
{
lean_object* v___x_494_; lean_object* v_moduleNames_495_; lean_object* v___x_496_; lean_object* v___x_498_; 
v___x_494_ = l_Lean_Environment_header(v_env_486_);
lean_dec_ref(v_env_486_);
v_moduleNames_495_ = lean_ctor_get(v___x_494_, 4);
lean_inc_ref(v_moduleNames_495_);
lean_dec_ref(v___x_494_);
v___x_496_ = lean_array_get(v___x_484_, v_moduleNames_495_, v_val_490_);
lean_dec(v_val_490_);
lean_dec_ref(v_moduleNames_495_);
if (v_isShared_493_ == 0)
{
lean_ctor_set_tag(v___x_492_, 0);
lean_ctor_set(v___x_492_, 0, v___x_496_);
v___x_498_ = v___x_492_;
goto v_reusejp_497_;
}
else
{
lean_object* v_reuseFailAlloc_499_; 
v_reuseFailAlloc_499_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_499_, 0, v___x_496_);
v___x_498_ = v_reuseFailAlloc_499_;
goto v_reusejp_497_;
}
v_reusejp_497_:
{
return v___x_498_;
}
}
}
else
{
lean_object* v___x_488_; lean_object* v___x_489_; 
v___x_488_ = l_Lean_Environment_mainModule(v_env_486_);
lean_dec_ref(v_env_486_);
v___x_489_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_489_, 0, v___x_488_);
return v___x_489_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_getDeclModule___redArg___boxed(lean_object* v_fn_501_, lean_object* v_a_502_, lean_object* v_a_503_){
_start:
{
lean_object* v_res_504_; 
v_res_504_ = l_Lean_IR_ToIR_getDeclModule___redArg(v_fn_501_, v_a_502_);
lean_dec(v_a_502_);
lean_dec(v_fn_501_);
return v_res_504_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_getDeclModule(lean_object* v_fn_505_, lean_object* v_a_506_, lean_object* v_a_507_, lean_object* v_a_508_){
_start:
{
lean_object* v___x_510_; 
v___x_510_ = l_Lean_IR_ToIR_getDeclModule___redArg(v_fn_505_, v_a_508_);
return v___x_510_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_getDeclModule___boxed(lean_object* v_fn_511_, lean_object* v_a_512_, lean_object* v_a_513_, lean_object* v_a_514_, lean_object* v_a_515_){
_start:
{
lean_object* v_res_516_; 
v_res_516_ = l_Lean_IR_ToIR_getDeclModule(v_fn_511_, v_a_512_, v_a_513_, v_a_514_);
lean_dec(v_a_514_);
lean_dec_ref(v_a_513_);
lean_dec(v_a_512_);
lean_dec(v_fn_511_);
return v_res_516_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLitValue(lean_object* v_v_517_){
_start:
{
switch(lean_ptr_tag(v_v_517_))
{
case 0:
{
lean_object* v_val_518_; lean_object* v___x_520_; uint8_t v_isShared_521_; uint8_t v_isSharedCheck_532_; 
v_val_518_ = lean_ctor_get(v_v_517_, 0);
v_isSharedCheck_532_ = !lean_is_exclusive(v_v_517_);
if (v_isSharedCheck_532_ == 0)
{
v___x_520_ = v_v_517_;
v_isShared_521_ = v_isSharedCheck_532_;
goto v_resetjp_519_;
}
else
{
lean_inc(v_val_518_);
lean_dec(v_v_517_);
v___x_520_ = lean_box(0);
v_isShared_521_ = v_isSharedCheck_532_;
goto v_resetjp_519_;
}
v_resetjp_519_:
{
lean_object* v___y_523_; lean_object* v___x_528_; uint8_t v___x_529_; 
v___x_528_ = lean_uint64_to_nat(4294967296ULL);
v___x_529_ = lean_nat_dec_lt(v_val_518_, v___x_528_);
lean_dec(v___x_528_);
if (v___x_529_ == 0)
{
lean_object* v___x_530_; 
v___x_530_ = lean_box(8);
v___y_523_ = v___x_530_;
goto v___jp_522_;
}
else
{
lean_object* v___x_531_; 
v___x_531_ = lean_box(12);
v___y_523_ = v___x_531_;
goto v___jp_522_;
}
v___jp_522_:
{
lean_object* v___x_525_; 
if (v_isShared_521_ == 0)
{
v___x_525_ = v___x_520_;
goto v_reusejp_524_;
}
else
{
lean_object* v_reuseFailAlloc_527_; 
v_reuseFailAlloc_527_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_527_, 0, v_val_518_);
v___x_525_ = v_reuseFailAlloc_527_;
goto v_reusejp_524_;
}
v_reusejp_524_:
{
lean_object* v___x_526_; 
lean_inc(v___y_523_);
v___x_526_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_526_, 0, v___x_525_);
lean_ctor_set(v___x_526_, 1, v___y_523_);
return v___x_526_;
}
}
}
}
case 1:
{
lean_object* v_val_533_; lean_object* v___x_535_; uint8_t v_isShared_536_; uint8_t v_isSharedCheck_542_; 
v_val_533_ = lean_ctor_get(v_v_517_, 0);
v_isSharedCheck_542_ = !lean_is_exclusive(v_v_517_);
if (v_isSharedCheck_542_ == 0)
{
v___x_535_ = v_v_517_;
v_isShared_536_ = v_isSharedCheck_542_;
goto v_resetjp_534_;
}
else
{
lean_inc(v_val_533_);
lean_dec(v_v_517_);
v___x_535_ = lean_box(0);
v_isShared_536_ = v_isSharedCheck_542_;
goto v_resetjp_534_;
}
v_resetjp_534_:
{
lean_object* v___x_538_; 
if (v_isShared_536_ == 0)
{
v___x_538_ = v___x_535_;
goto v_reusejp_537_;
}
else
{
lean_object* v_reuseFailAlloc_541_; 
v_reuseFailAlloc_541_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_541_, 0, v_val_533_);
v___x_538_ = v_reuseFailAlloc_541_;
goto v_reusejp_537_;
}
v_reusejp_537_:
{
lean_object* v___x_539_; lean_object* v___x_540_; 
v___x_539_ = lean_box(7);
v___x_540_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_540_, 0, v___x_538_);
lean_ctor_set(v___x_540_, 1, v___x_539_);
return v___x_540_;
}
}
}
case 2:
{
uint8_t v_val_543_; lean_object* v___x_544_; lean_object* v___x_545_; lean_object* v___x_546_; lean_object* v___x_547_; 
v_val_543_ = lean_ctor_get_uint8(v_v_517_, 0);
lean_dec_ref_known(v_v_517_, 0);
v___x_544_ = lean_uint8_to_nat(v_val_543_);
v___x_545_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_545_, 0, v___x_544_);
v___x_546_ = lean_box(1);
v___x_547_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_547_, 0, v___x_545_);
lean_ctor_set(v___x_547_, 1, v___x_546_);
return v___x_547_;
}
case 3:
{
uint16_t v_val_548_; lean_object* v___x_549_; lean_object* v___x_550_; lean_object* v___x_551_; lean_object* v___x_552_; 
v_val_548_ = lean_ctor_get_uint16(v_v_517_, 0);
lean_dec_ref_known(v_v_517_, 0);
v___x_549_ = lean_uint16_to_nat(v_val_548_);
v___x_550_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_550_, 0, v___x_549_);
v___x_551_ = lean_box(2);
v___x_552_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_552_, 0, v___x_550_);
lean_ctor_set(v___x_552_, 1, v___x_551_);
return v___x_552_;
}
case 4:
{
uint32_t v_val_553_; lean_object* v___x_554_; lean_object* v___x_555_; lean_object* v___x_556_; lean_object* v___x_557_; 
v_val_553_ = lean_ctor_get_uint32(v_v_517_, 0);
lean_dec_ref_known(v_v_517_, 0);
v___x_554_ = lean_uint32_to_nat(v_val_553_);
v___x_555_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_555_, 0, v___x_554_);
v___x_556_ = lean_box(3);
v___x_557_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_557_, 0, v___x_555_);
lean_ctor_set(v___x_557_, 1, v___x_556_);
return v___x_557_;
}
case 5:
{
uint64_t v_val_558_; lean_object* v___x_559_; lean_object* v___x_560_; lean_object* v___x_561_; lean_object* v___x_562_; 
v_val_558_ = lean_ctor_get_uint64(v_v_517_, 0);
lean_dec_ref_known(v_v_517_, 0);
v___x_559_ = lean_uint64_to_nat(v_val_558_);
v___x_560_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_560_, 0, v___x_559_);
v___x_561_ = lean_box(4);
v___x_562_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_562_, 0, v___x_560_);
lean_ctor_set(v___x_562_, 1, v___x_561_);
return v___x_562_;
}
case 6:
{
uint64_t v_val_563_; lean_object* v___x_564_; lean_object* v___x_565_; lean_object* v___x_566_; lean_object* v___x_567_; 
v_val_563_ = lean_ctor_get_uint64(v_v_517_, 0);
lean_dec_ref_known(v_v_517_, 0);
v___x_564_ = lean_uint64_to_nat(v_val_563_);
v___x_565_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_565_, 0, v___x_564_);
v___x_566_ = lean_box(5);
v___x_567_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_567_, 0, v___x_565_);
lean_ctor_set(v___x_567_, 1, v___x_566_);
return v___x_567_;
}
case 7:
{
lean_object* v_val_568_; lean_object* v___x_570_; uint8_t v_isShared_571_; uint8_t v_isSharedCheck_577_; 
v_val_568_ = lean_ctor_get(v_v_517_, 0);
v_isSharedCheck_577_ = !lean_is_exclusive(v_v_517_);
if (v_isSharedCheck_577_ == 0)
{
v___x_570_ = v_v_517_;
v_isShared_571_ = v_isSharedCheck_577_;
goto v_resetjp_569_;
}
else
{
lean_inc(v_val_568_);
lean_dec(v_v_517_);
v___x_570_ = lean_box(0);
v_isShared_571_ = v_isSharedCheck_577_;
goto v_resetjp_569_;
}
v_resetjp_569_:
{
lean_object* v___x_573_; 
if (v_isShared_571_ == 0)
{
lean_ctor_set_tag(v___x_570_, 2);
v___x_573_ = v___x_570_;
goto v_reusejp_572_;
}
else
{
lean_object* v_reuseFailAlloc_576_; 
v_reuseFailAlloc_576_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_576_, 0, v_val_568_);
v___x_573_ = v_reuseFailAlloc_576_;
goto v_reusejp_572_;
}
v_reusejp_572_:
{
lean_object* v___x_574_; lean_object* v___x_575_; 
v___x_574_ = lean_box(7);
v___x_575_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_575_, 0, v___x_573_);
lean_ctor_set(v___x_575_, 1, v___x_574_);
return v___x_575_;
}
}
}
case 8:
{
uint64_t v_bits_578_; lean_object* v___x_580_; uint8_t v_isShared_581_; uint8_t v_isSharedCheck_587_; 
v_bits_578_ = lean_ctor_get_uint64(v_v_517_, 0);
v_isSharedCheck_587_ = !lean_is_exclusive(v_v_517_);
if (v_isSharedCheck_587_ == 0)
{
v___x_580_ = v_v_517_;
v_isShared_581_ = v_isSharedCheck_587_;
goto v_resetjp_579_;
}
else
{
lean_dec(v_v_517_);
v___x_580_ = lean_box(0);
v_isShared_581_ = v_isSharedCheck_587_;
goto v_resetjp_579_;
}
v_resetjp_579_:
{
lean_object* v___x_583_; 
if (v_isShared_581_ == 0)
{
lean_ctor_set_tag(v___x_580_, 3);
v___x_583_ = v___x_580_;
goto v_reusejp_582_;
}
else
{
lean_object* v_reuseFailAlloc_586_; 
v_reuseFailAlloc_586_ = lean_alloc_ctor(3, 0, 8);
lean_ctor_set_uint64(v_reuseFailAlloc_586_, 0, v_bits_578_);
v___x_583_ = v_reuseFailAlloc_586_;
goto v_reusejp_582_;
}
v_reusejp_582_:
{
lean_object* v___x_584_; lean_object* v___x_585_; 
v___x_584_ = lean_box(0);
v___x_585_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_585_, 0, v___x_583_);
lean_ctor_set(v___x_585_, 1, v___x_584_);
return v___x_585_;
}
}
}
case 9:
{
uint32_t v_bits_588_; lean_object* v___x_590_; uint8_t v_isShared_591_; uint8_t v_isSharedCheck_597_; 
v_bits_588_ = lean_ctor_get_uint32(v_v_517_, 0);
v_isSharedCheck_597_ = !lean_is_exclusive(v_v_517_);
if (v_isSharedCheck_597_ == 0)
{
v___x_590_ = v_v_517_;
v_isShared_591_ = v_isSharedCheck_597_;
goto v_resetjp_589_;
}
else
{
lean_dec(v_v_517_);
v___x_590_ = lean_box(0);
v_isShared_591_ = v_isSharedCheck_597_;
goto v_resetjp_589_;
}
v_resetjp_589_:
{
lean_object* v___x_593_; 
if (v_isShared_591_ == 0)
{
lean_ctor_set_tag(v___x_590_, 4);
v___x_593_ = v___x_590_;
goto v_reusejp_592_;
}
else
{
lean_object* v_reuseFailAlloc_596_; 
v_reuseFailAlloc_596_ = lean_alloc_ctor(4, 0, 4);
lean_ctor_set_uint32(v_reuseFailAlloc_596_, 0, v_bits_588_);
v___x_593_ = v_reuseFailAlloc_596_;
goto v_reusejp_592_;
}
v_reusejp_592_:
{
lean_object* v___x_594_; lean_object* v___x_595_; 
v___x_594_ = lean_box(9);
v___x_595_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_595_, 0, v___x_593_);
lean_ctor_set(v___x_595_, 1, v___x_594_);
return v___x_595_;
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerArg___redArg(lean_object* v_a_598_, lean_object* v_a_599_){
_start:
{
if (!lean_is_scalar(v_a_598_))
{
lean_object* v_fvarId_603_; lean_object* v___x_604_; 
v_fvarId_603_ = lean_ctor_get(v_a_598_, 0);
v___x_604_ = l_Lean_IR_ToIR_getFVarValue___redArg(v_fvarId_603_, v_a_599_);
return v___x_604_;
}
else
{
lean_object* v___x_601_; lean_object* v___x_602_; 
v___x_601_ = lean_box(1);
v___x_602_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_602_, 0, v___x_601_);
return v___x_602_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerArg___redArg___boxed(lean_object* v_a_605_, lean_object* v_a_606_, lean_object* v_a_607_){
_start:
{
lean_object* v_res_608_; 
v_res_608_ = l_Lean_IR_ToIR_lowerArg___redArg(v_a_605_, v_a_606_);
lean_dec(v_a_606_);
lean_dec(v_a_605_);
return v_res_608_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerArg(lean_object* v_a_609_, lean_object* v_a_610_, lean_object* v_a_611_, lean_object* v_a_612_){
_start:
{
lean_object* v___x_614_; 
v___x_614_ = l_Lean_IR_ToIR_lowerArg___redArg(v_a_609_, v_a_610_);
return v___x_614_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerArg___boxed(lean_object* v_a_615_, lean_object* v_a_616_, lean_object* v_a_617_, lean_object* v_a_618_, lean_object* v_a_619_){
_start:
{
lean_object* v_res_620_; 
v_res_620_ = l_Lean_IR_ToIR_lowerArg(v_a_615_, v_a_616_, v_a_617_, v_a_618_);
lean_dec(v_a_618_);
lean_dec_ref(v_a_617_);
lean_dec(v_a_616_);
lean_dec(v_a_615_);
return v_res_620_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerParam___redArg(lean_object* v_p_621_, lean_object* v_a_622_){
_start:
{
lean_object* v_fvarId_624_; lean_object* v_type_625_; uint8_t v_borrow_626_; lean_object* v___x_627_; lean_object* v_a_628_; lean_object* v___x_630_; uint8_t v_isShared_631_; uint8_t v_isSharedCheck_641_; 
v_fvarId_624_ = lean_ctor_get(v_p_621_, 0);
lean_inc(v_fvarId_624_);
v_type_625_ = lean_ctor_get(v_p_621_, 2);
lean_inc_ref(v_type_625_);
v_borrow_626_ = lean_ctor_get_uint8(v_p_621_, sizeof(void*)*3);
lean_dec_ref(v_p_621_);
v___x_627_ = l_Lean_IR_ToIR_bindVar___redArg(v_fvarId_624_, v_a_622_);
v_a_628_ = lean_ctor_get(v___x_627_, 0);
v_isSharedCheck_641_ = !lean_is_exclusive(v___x_627_);
if (v_isSharedCheck_641_ == 0)
{
v___x_630_ = v___x_627_;
v_isShared_631_ = v_isSharedCheck_641_;
goto v_resetjp_629_;
}
else
{
lean_inc(v_a_628_);
lean_dec(v___x_627_);
v___x_630_ = lean_box(0);
v_isShared_631_ = v_isSharedCheck_641_;
goto v_resetjp_629_;
}
v_resetjp_629_:
{
lean_object* v___x_632_; uint8_t v___y_634_; 
v___x_632_ = l_Lean_IR_toIRType(v_type_625_);
lean_dec_ref(v_type_625_);
if (v_borrow_626_ == 0)
{
v___y_634_ = v_borrow_626_;
goto v___jp_633_;
}
else
{
uint8_t v___x_639_; 
v___x_639_ = l_Lean_IR_IRType_isScalar(v___x_632_);
if (v___x_639_ == 0)
{
v___y_634_ = v_borrow_626_;
goto v___jp_633_;
}
else
{
uint8_t v___x_640_; 
v___x_640_ = 0;
v___y_634_ = v___x_640_;
goto v___jp_633_;
}
}
v___jp_633_:
{
lean_object* v___x_635_; lean_object* v___x_637_; 
v___x_635_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_635_, 0, v_a_628_);
lean_ctor_set(v___x_635_, 1, v___x_632_);
lean_ctor_set_uint8(v___x_635_, sizeof(void*)*2, v___y_634_);
if (v_isShared_631_ == 0)
{
lean_ctor_set(v___x_630_, 0, v___x_635_);
v___x_637_ = v___x_630_;
goto v_reusejp_636_;
}
else
{
lean_object* v_reuseFailAlloc_638_; 
v_reuseFailAlloc_638_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_638_, 0, v___x_635_);
v___x_637_ = v_reuseFailAlloc_638_;
goto v_reusejp_636_;
}
v_reusejp_636_:
{
return v___x_637_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerParam___redArg___boxed(lean_object* v_p_642_, lean_object* v_a_643_, lean_object* v_a_644_){
_start:
{
lean_object* v_res_645_; 
v_res_645_ = l_Lean_IR_ToIR_lowerParam___redArg(v_p_642_, v_a_643_);
lean_dec(v_a_643_);
return v_res_645_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerParam(lean_object* v_p_646_, lean_object* v_a_647_, lean_object* v_a_648_, lean_object* v_a_649_){
_start:
{
lean_object* v___x_651_; 
v___x_651_ = l_Lean_IR_ToIR_lowerParam___redArg(v_p_646_, v_a_647_);
return v___x_651_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerParam___boxed(lean_object* v_p_652_, lean_object* v_a_653_, lean_object* v_a_654_, lean_object* v_a_655_, lean_object* v_a_656_){
_start:
{
lean_object* v_res_657_; 
v_res_657_ = l_Lean_IR_ToIR_lowerParam(v_p_652_, v_a_653_, v_a_654_, v_a_655_);
lean_dec(v_a_655_);
lean_dec_ref(v_a_654_);
lean_dec(v_a_653_);
return v_res_657_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerCtorInfo(lean_object* v_i_658_){
_start:
{
lean_object* v_name_659_; lean_object* v_cidx_660_; lean_object* v_size_661_; lean_object* v_usize_662_; lean_object* v_ssize_663_; lean_object* v___x_665_; uint8_t v_isShared_666_; uint8_t v_isSharedCheck_670_; 
v_name_659_ = lean_ctor_get(v_i_658_, 0);
v_cidx_660_ = lean_ctor_get(v_i_658_, 1);
v_size_661_ = lean_ctor_get(v_i_658_, 2);
v_usize_662_ = lean_ctor_get(v_i_658_, 3);
v_ssize_663_ = lean_ctor_get(v_i_658_, 4);
v_isSharedCheck_670_ = !lean_is_exclusive(v_i_658_);
if (v_isSharedCheck_670_ == 0)
{
v___x_665_ = v_i_658_;
v_isShared_666_ = v_isSharedCheck_670_;
goto v_resetjp_664_;
}
else
{
lean_inc(v_ssize_663_);
lean_inc(v_usize_662_);
lean_inc(v_size_661_);
lean_inc(v_cidx_660_);
lean_inc(v_name_659_);
lean_dec(v_i_658_);
v___x_665_ = lean_box(0);
v_isShared_666_ = v_isSharedCheck_670_;
goto v_resetjp_664_;
}
v_resetjp_664_:
{
lean_object* v___x_668_; 
if (v_isShared_666_ == 0)
{
v___x_668_ = v___x_665_;
goto v_reusejp_667_;
}
else
{
lean_object* v_reuseFailAlloc_669_; 
v_reuseFailAlloc_669_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_669_, 0, v_name_659_);
lean_ctor_set(v_reuseFailAlloc_669_, 1, v_cidx_660_);
lean_ctor_set(v_reuseFailAlloc_669_, 2, v_size_661_);
lean_ctor_set(v_reuseFailAlloc_669_, 3, v_usize_662_);
lean_ctor_set(v_reuseFailAlloc_669_, 4, v_ssize_663_);
v___x_668_ = v_reuseFailAlloc_669_;
goto v_reusejp_667_;
}
v_reusejp_667_:
{
return v___x_668_;
}
}
}
}
static lean_object* _init_l_panic___at___00Lean_IR_ToIR_lowerCode_spec__1___closed__0(void){
_start:
{
lean_object* v___x_671_; 
v___x_671_ = l_instMonadEIO___redArg();
return v___x_671_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_IR_ToIR_lowerCode_spec__1(lean_object* v_msg_674_, lean_object* v___y_675_, lean_object* v___y_676_, lean_object* v___y_677_){
_start:
{
lean_object* v___x_679_; lean_object* v___x_680_; lean_object* v_toApplicative_681_; lean_object* v___x_683_; uint8_t v_isShared_684_; uint8_t v_isSharedCheck_713_; 
v___x_679_ = lean_obj_once(&l_panic___at___00Lean_IR_ToIR_lowerCode_spec__1___closed__0, &l_panic___at___00Lean_IR_ToIR_lowerCode_spec__1___closed__0_once, _init_l_panic___at___00Lean_IR_ToIR_lowerCode_spec__1___closed__0);
v___x_680_ = l_StateRefT_x27_instMonad___redArg(v___x_679_);
v_toApplicative_681_ = lean_ctor_get(v___x_680_, 0);
v_isSharedCheck_713_ = !lean_is_exclusive(v___x_680_);
if (v_isSharedCheck_713_ == 0)
{
lean_object* v_unused_714_; 
v_unused_714_ = lean_ctor_get(v___x_680_, 1);
lean_dec(v_unused_714_);
v___x_683_ = v___x_680_;
v_isShared_684_ = v_isSharedCheck_713_;
goto v_resetjp_682_;
}
else
{
lean_inc(v_toApplicative_681_);
lean_dec(v___x_680_);
v___x_683_ = lean_box(0);
v_isShared_684_ = v_isSharedCheck_713_;
goto v_resetjp_682_;
}
v_resetjp_682_:
{
lean_object* v_toFunctor_685_; lean_object* v_toSeq_686_; lean_object* v_toSeqLeft_687_; lean_object* v_toSeqRight_688_; lean_object* v___x_690_; uint8_t v_isShared_691_; uint8_t v_isSharedCheck_711_; 
v_toFunctor_685_ = lean_ctor_get(v_toApplicative_681_, 0);
v_toSeq_686_ = lean_ctor_get(v_toApplicative_681_, 2);
v_toSeqLeft_687_ = lean_ctor_get(v_toApplicative_681_, 3);
v_toSeqRight_688_ = lean_ctor_get(v_toApplicative_681_, 4);
v_isSharedCheck_711_ = !lean_is_exclusive(v_toApplicative_681_);
if (v_isSharedCheck_711_ == 0)
{
lean_object* v_unused_712_; 
v_unused_712_ = lean_ctor_get(v_toApplicative_681_, 1);
lean_dec(v_unused_712_);
v___x_690_ = v_toApplicative_681_;
v_isShared_691_ = v_isSharedCheck_711_;
goto v_resetjp_689_;
}
else
{
lean_inc(v_toSeqRight_688_);
lean_inc(v_toSeqLeft_687_);
lean_inc(v_toSeq_686_);
lean_inc(v_toFunctor_685_);
lean_dec(v_toApplicative_681_);
v___x_690_ = lean_box(0);
v_isShared_691_ = v_isSharedCheck_711_;
goto v_resetjp_689_;
}
v_resetjp_689_:
{
lean_object* v___f_692_; lean_object* v___f_693_; lean_object* v___f_694_; lean_object* v___f_695_; lean_object* v___x_696_; lean_object* v___f_697_; lean_object* v___f_698_; lean_object* v___f_699_; lean_object* v___x_701_; 
v___f_692_ = ((lean_object*)(l_panic___at___00Lean_IR_ToIR_lowerCode_spec__1___closed__1));
v___f_693_ = ((lean_object*)(l_panic___at___00Lean_IR_ToIR_lowerCode_spec__1___closed__2));
lean_inc_ref(v_toFunctor_685_);
v___f_694_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_694_, 0, v_toFunctor_685_);
v___f_695_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_695_, 0, v_toFunctor_685_);
v___x_696_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_696_, 0, v___f_694_);
lean_ctor_set(v___x_696_, 1, v___f_695_);
v___f_697_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_697_, 0, v_toSeqRight_688_);
v___f_698_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_698_, 0, v_toSeqLeft_687_);
v___f_699_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_699_, 0, v_toSeq_686_);
if (v_isShared_691_ == 0)
{
lean_ctor_set(v___x_690_, 4, v___f_697_);
lean_ctor_set(v___x_690_, 3, v___f_698_);
lean_ctor_set(v___x_690_, 2, v___f_699_);
lean_ctor_set(v___x_690_, 1, v___f_692_);
lean_ctor_set(v___x_690_, 0, v___x_696_);
v___x_701_ = v___x_690_;
goto v_reusejp_700_;
}
else
{
lean_object* v_reuseFailAlloc_710_; 
v_reuseFailAlloc_710_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_710_, 0, v___x_696_);
lean_ctor_set(v_reuseFailAlloc_710_, 1, v___f_692_);
lean_ctor_set(v_reuseFailAlloc_710_, 2, v___f_699_);
lean_ctor_set(v_reuseFailAlloc_710_, 3, v___f_698_);
lean_ctor_set(v_reuseFailAlloc_710_, 4, v___f_697_);
v___x_701_ = v_reuseFailAlloc_710_;
goto v_reusejp_700_;
}
v_reusejp_700_:
{
lean_object* v___x_703_; 
if (v_isShared_684_ == 0)
{
lean_ctor_set(v___x_683_, 1, v___f_693_);
lean_ctor_set(v___x_683_, 0, v___x_701_);
v___x_703_ = v___x_683_;
goto v_reusejp_702_;
}
else
{
lean_object* v_reuseFailAlloc_709_; 
v_reuseFailAlloc_709_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_709_, 0, v___x_701_);
lean_ctor_set(v_reuseFailAlloc_709_, 1, v___f_693_);
v___x_703_ = v_reuseFailAlloc_709_;
goto v_reusejp_702_;
}
v_reusejp_702_:
{
lean_object* v___x_704_; lean_object* v___x_705_; lean_object* v___x_706_; lean_object* v___x_6795__overap_707_; lean_object* v___x_708_; 
v___x_704_ = l_StateRefT_x27_instMonad___redArg(v___x_703_);
v___x_705_ = l_Lean_IR_instInhabitedFnBody_default__1;
v___x_706_ = l_instInhabitedOfMonad___redArg(v___x_704_, v___x_705_);
v___x_6795__overap_707_ = lean_panic_fn_borrowed(v___x_706_, v_msg_674_);
lean_dec(v___x_706_);
lean_inc(v___y_677_);
lean_inc_ref(v___y_676_);
lean_inc(v___y_675_);
v___x_708_ = lean_apply_4(v___x_6795__overap_707_, v___y_675_, v___y_676_, v___y_677_, lean_box(0));
return v___x_708_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_IR_ToIR_lowerCode_spec__1___boxed(lean_object* v_msg_715_, lean_object* v___y_716_, lean_object* v___y_717_, lean_object* v___y_718_, lean_object* v___y_719_){
_start:
{
lean_object* v_res_720_; 
v_res_720_ = l_panic___at___00Lean_IR_ToIR_lowerCode_spec__1(v_msg_715_, v___y_716_, v___y_717_, v___y_718_);
lean_dec(v___y_718_);
lean_dec_ref(v___y_717_);
lean_dec(v___y_716_);
return v_res_720_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__3___redArg(size_t v_sz_721_, size_t v_i_722_, lean_object* v_bs_723_, lean_object* v___y_724_){
_start:
{
uint8_t v___x_726_; 
v___x_726_ = lean_usize_dec_lt(v_i_722_, v_sz_721_);
if (v___x_726_ == 0)
{
lean_object* v___x_727_; 
v___x_727_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_727_, 0, v_bs_723_);
return v___x_727_;
}
else
{
lean_object* v_v_728_; lean_object* v___x_729_; lean_object* v_bs_x27_730_; lean_object* v___x_731_; 
v_v_728_ = lean_array_uget(v_bs_723_, v_i_722_);
v___x_729_ = lean_unsigned_to_nat(0u);
v_bs_x27_730_ = lean_array_uset(v_bs_723_, v_i_722_, v___x_729_);
v___x_731_ = l_Lean_IR_ToIR_lowerArg___redArg(v_v_728_, v___y_724_);
lean_dec(v_v_728_);
if (lean_ptr_tag(v___x_731_) == 0)
{
lean_object* v_a_732_; size_t v___x_733_; size_t v___x_734_; lean_object* v___x_735_; 
v_a_732_ = lean_ctor_get(v___x_731_, 0);
lean_inc(v_a_732_);
lean_dec_ref_known(v___x_731_, 1);
v___x_733_ = ((size_t)1ULL);
v___x_734_ = lean_usize_add(v_i_722_, v___x_733_);
v___x_735_ = lean_array_uset(v_bs_x27_730_, v_i_722_, v_a_732_);
v_i_722_ = v___x_734_;
v_bs_723_ = v___x_735_;
goto _start;
}
else
{
lean_object* v_a_737_; lean_object* v___x_739_; uint8_t v_isShared_740_; uint8_t v_isSharedCheck_744_; 
lean_dec_ref(v_bs_x27_730_);
v_a_737_ = lean_ctor_get(v___x_731_, 0);
v_isSharedCheck_744_ = !lean_is_exclusive(v___x_731_);
if (v_isSharedCheck_744_ == 0)
{
v___x_739_ = v___x_731_;
v_isShared_740_ = v_isSharedCheck_744_;
goto v_resetjp_738_;
}
else
{
lean_inc(v_a_737_);
lean_dec(v___x_731_);
v___x_739_ = lean_box(0);
v_isShared_740_ = v_isSharedCheck_744_;
goto v_resetjp_738_;
}
v_resetjp_738_:
{
lean_object* v___x_742_; 
if (v_isShared_740_ == 0)
{
v___x_742_ = v___x_739_;
goto v_reusejp_741_;
}
else
{
lean_object* v_reuseFailAlloc_743_; 
v_reuseFailAlloc_743_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_743_, 0, v_a_737_);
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
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__3___redArg___boxed(lean_object* v_sz_745_, lean_object* v_i_746_, lean_object* v_bs_747_, lean_object* v___y_748_, lean_object* v___y_749_){
_start:
{
size_t v_sz_boxed_750_; size_t v_i_boxed_751_; lean_object* v_res_752_; 
v_sz_boxed_750_ = lean_unbox_usize(v_sz_745_);
lean_dec(v_sz_745_);
v_i_boxed_751_ = lean_unbox_usize(v_i_746_);
lean_dec(v_i_746_);
v_res_752_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__3___redArg(v_sz_boxed_750_, v_i_boxed_751_, v_bs_747_, v___y_748_);
lean_dec(v___y_748_);
return v_res_752_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__2___redArg(size_t v_sz_753_, size_t v_i_754_, lean_object* v_bs_755_, lean_object* v___y_756_){
_start:
{
uint8_t v___x_758_; 
v___x_758_ = lean_usize_dec_lt(v_i_754_, v_sz_753_);
if (v___x_758_ == 0)
{
lean_object* v___x_759_; 
v___x_759_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_759_, 0, v_bs_755_);
return v___x_759_;
}
else
{
lean_object* v_v_760_; lean_object* v___x_761_; lean_object* v_bs_x27_762_; lean_object* v___x_763_; 
v_v_760_ = lean_array_uget(v_bs_755_, v_i_754_);
v___x_761_ = lean_unsigned_to_nat(0u);
v_bs_x27_762_ = lean_array_uset(v_bs_755_, v_i_754_, v___x_761_);
v___x_763_ = l_Lean_IR_ToIR_lowerParam___redArg(v_v_760_, v___y_756_);
if (lean_ptr_tag(v___x_763_) == 0)
{
lean_object* v_a_764_; size_t v___x_765_; size_t v___x_766_; lean_object* v___x_767_; 
v_a_764_ = lean_ctor_get(v___x_763_, 0);
lean_inc(v_a_764_);
lean_dec_ref_known(v___x_763_, 1);
v___x_765_ = ((size_t)1ULL);
v___x_766_ = lean_usize_add(v_i_754_, v___x_765_);
v___x_767_ = lean_array_uset(v_bs_x27_762_, v_i_754_, v_a_764_);
v_i_754_ = v___x_766_;
v_bs_755_ = v___x_767_;
goto _start;
}
else
{
lean_object* v_a_769_; lean_object* v___x_771_; uint8_t v_isShared_772_; uint8_t v_isSharedCheck_776_; 
lean_dec_ref(v_bs_x27_762_);
v_a_769_ = lean_ctor_get(v___x_763_, 0);
v_isSharedCheck_776_ = !lean_is_exclusive(v___x_763_);
if (v_isSharedCheck_776_ == 0)
{
v___x_771_ = v___x_763_;
v_isShared_772_ = v_isSharedCheck_776_;
goto v_resetjp_770_;
}
else
{
lean_inc(v_a_769_);
lean_dec(v___x_763_);
v___x_771_ = lean_box(0);
v_isShared_772_ = v_isSharedCheck_776_;
goto v_resetjp_770_;
}
v_resetjp_770_:
{
lean_object* v___x_774_; 
if (v_isShared_772_ == 0)
{
v___x_774_ = v___x_771_;
goto v_reusejp_773_;
}
else
{
lean_object* v_reuseFailAlloc_775_; 
v_reuseFailAlloc_775_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_775_, 0, v_a_769_);
v___x_774_ = v_reuseFailAlloc_775_;
goto v_reusejp_773_;
}
v_reusejp_773_:
{
return v___x_774_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__2___redArg___boxed(lean_object* v_sz_777_, lean_object* v_i_778_, lean_object* v_bs_779_, lean_object* v___y_780_, lean_object* v___y_781_){
_start:
{
size_t v_sz_boxed_782_; size_t v_i_boxed_783_; lean_object* v_res_784_; 
v_sz_boxed_782_ = lean_unbox_usize(v_sz_777_);
lean_dec(v_sz_777_);
v_i_boxed_783_ = lean_unbox_usize(v_i_778_);
lean_dec(v_i_778_);
v_res_784_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__2___redArg(v_sz_boxed_782_, v_i_boxed_783_, v_bs_779_, v___y_780_);
lean_dec(v___y_780_);
return v_res_784_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__2(lean_object* v_i_785_, lean_object* v_continueLet_786_, lean_object* v_var_787_, lean_object* v___y_788_, lean_object* v___y_789_, lean_object* v___y_790_){
_start:
{
lean_object* v___x_792_; lean_object* v___x_793_; 
v___x_792_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_792_, 0, v_i_785_);
lean_ctor_set(v___x_792_, 1, v_var_787_);
lean_inc(v___y_790_);
lean_inc_ref(v___y_789_);
lean_inc(v___y_788_);
v___x_793_ = lean_apply_5(v_continueLet_786_, v___x_792_, v___y_788_, v___y_789_, v___y_790_, lean_box(0));
return v___x_793_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__2___boxed(lean_object* v_i_794_, lean_object* v_continueLet_795_, lean_object* v_var_796_, lean_object* v___y_797_, lean_object* v___y_798_, lean_object* v___y_799_, lean_object* v___y_800_){
_start:
{
lean_object* v_res_801_; 
v_res_801_ = l_Lean_IR_ToIR_lowerLet___lam__2(v_i_794_, v_continueLet_795_, v_var_796_, v___y_797_, v___y_798_, v___y_799_);
lean_dec(v___y_799_);
lean_dec_ref(v___y_798_);
lean_dec(v___y_797_);
return v_res_801_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__4(lean_object* v_n_802_, lean_object* v_offset_803_, lean_object* v_continueLet_804_, lean_object* v_var_805_, lean_object* v___y_806_, lean_object* v___y_807_, lean_object* v___y_808_){
_start:
{
lean_object* v___x_810_; lean_object* v___x_811_; 
v___x_810_ = lean_alloc_ctor(5, 3, 0);
lean_ctor_set(v___x_810_, 0, v_n_802_);
lean_ctor_set(v___x_810_, 1, v_offset_803_);
lean_ctor_set(v___x_810_, 2, v_var_805_);
lean_inc(v___y_808_);
lean_inc_ref(v___y_807_);
lean_inc(v___y_806_);
v___x_811_ = lean_apply_5(v_continueLet_804_, v___x_810_, v___y_806_, v___y_807_, v___y_808_, lean_box(0));
return v___x_811_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__4___boxed(lean_object* v_n_812_, lean_object* v_offset_813_, lean_object* v_continueLet_814_, lean_object* v_var_815_, lean_object* v___y_816_, lean_object* v___y_817_, lean_object* v___y_818_, lean_object* v___y_819_){
_start:
{
lean_object* v_res_820_; 
v_res_820_ = l_Lean_IR_ToIR_lowerLet___lam__4(v_n_812_, v_offset_813_, v_continueLet_814_, v_var_815_, v___y_816_, v___y_817_, v___y_818_);
lean_dec(v___y_818_);
lean_dec_ref(v___y_817_);
lean_dec(v___y_816_);
return v_res_820_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__5(lean_object* v_n_821_, lean_object* v_continueLet_822_, lean_object* v_var_823_, lean_object* v___y_824_, lean_object* v___y_825_, lean_object* v___y_826_){
_start:
{
lean_object* v___x_828_; lean_object* v___x_829_; 
v___x_828_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_828_, 0, v_n_821_);
lean_ctor_set(v___x_828_, 1, v_var_823_);
lean_inc(v___y_826_);
lean_inc_ref(v___y_825_);
lean_inc(v___y_824_);
v___x_829_ = lean_apply_5(v_continueLet_822_, v___x_828_, v___y_824_, v___y_825_, v___y_826_, lean_box(0));
return v___x_829_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__5___boxed(lean_object* v_n_830_, lean_object* v_continueLet_831_, lean_object* v_var_832_, lean_object* v___y_833_, lean_object* v___y_834_, lean_object* v___y_835_, lean_object* v___y_836_){
_start:
{
lean_object* v_res_837_; 
v_res_837_ = l_Lean_IR_ToIR_lowerLet___lam__5(v_n_830_, v_continueLet_831_, v_var_832_, v___y_833_, v___y_834_, v___y_835_);
lean_dec(v___y_835_);
lean_dec_ref(v___y_834_);
lean_dec(v___y_833_);
return v_res_837_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__8(lean_object* v_continueLet_838_, lean_object* v_var_839_, lean_object* v___y_840_, lean_object* v___y_841_, lean_object* v___y_842_){
_start:
{
lean_object* v___x_844_; lean_object* v___x_845_; 
v___x_844_ = lean_alloc_ctor(10, 1, 0);
lean_ctor_set(v___x_844_, 0, v_var_839_);
lean_inc(v___y_842_);
lean_inc_ref(v___y_841_);
lean_inc(v___y_840_);
v___x_845_ = lean_apply_5(v_continueLet_838_, v___x_844_, v___y_840_, v___y_841_, v___y_842_, lean_box(0));
return v___x_845_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__8___boxed(lean_object* v_continueLet_846_, lean_object* v_var_847_, lean_object* v___y_848_, lean_object* v___y_849_, lean_object* v___y_850_, lean_object* v___y_851_){
_start:
{
lean_object* v_res_852_; 
v_res_852_ = l_Lean_IR_ToIR_lowerLet___lam__8(v_continueLet_846_, v_var_847_, v___y_848_, v___y_849_, v___y_850_);
lean_dec(v___y_850_);
lean_dec_ref(v___y_849_);
lean_dec(v___y_848_);
return v_res_852_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__3(lean_object* v_i_853_, lean_object* v_continueLet_854_, lean_object* v_var_855_, lean_object* v___y_856_, lean_object* v___y_857_, lean_object* v___y_858_){
_start:
{
lean_object* v___x_860_; lean_object* v___x_861_; 
v___x_860_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_860_, 0, v_i_853_);
lean_ctor_set(v___x_860_, 1, v_var_855_);
lean_inc(v___y_858_);
lean_inc_ref(v___y_857_);
lean_inc(v___y_856_);
v___x_861_ = lean_apply_5(v_continueLet_854_, v___x_860_, v___y_856_, v___y_857_, v___y_858_, lean_box(0));
return v___x_861_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__3___boxed(lean_object* v_i_862_, lean_object* v_continueLet_863_, lean_object* v_var_864_, lean_object* v___y_865_, lean_object* v___y_866_, lean_object* v___y_867_, lean_object* v___y_868_){
_start:
{
lean_object* v_res_869_; 
v_res_869_ = l_Lean_IR_ToIR_lowerLet___lam__3(v_i_862_, v_continueLet_863_, v_var_864_, v___y_865_, v___y_866_, v___y_867_);
lean_dec(v___y_867_);
lean_dec_ref(v___y_866_);
lean_dec(v___y_865_);
return v_res_869_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__7(lean_object* v_ty_870_, lean_object* v_continueLet_871_, lean_object* v_var_872_, lean_object* v___y_873_, lean_object* v___y_874_, lean_object* v___y_875_){
_start:
{
lean_object* v___x_877_; lean_object* v___x_878_; lean_object* v___x_879_; 
v___x_877_ = l_Lean_IR_toIRType(v_ty_870_);
v___x_878_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_878_, 0, v___x_877_);
lean_ctor_set(v___x_878_, 1, v_var_872_);
lean_inc(v___y_875_);
lean_inc_ref(v___y_874_);
lean_inc(v___y_873_);
v___x_879_ = lean_apply_5(v_continueLet_871_, v___x_878_, v___y_873_, v___y_874_, v___y_875_, lean_box(0));
return v___x_879_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__7___boxed(lean_object* v_ty_880_, lean_object* v_continueLet_881_, lean_object* v_var_882_, lean_object* v___y_883_, lean_object* v___y_884_, lean_object* v___y_885_, lean_object* v___y_886_){
_start:
{
lean_object* v_res_887_; 
v_res_887_ = l_Lean_IR_ToIR_lowerLet___lam__7(v_ty_880_, v_continueLet_881_, v_var_882_, v___y_883_, v___y_884_, v___y_885_);
lean_dec(v___y_885_);
lean_dec_ref(v___y_884_);
lean_dec(v___y_883_);
lean_dec_ref(v_ty_880_);
return v_res_887_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__6(lean_object* v_args_888_, lean_object* v_i_889_, uint8_t v_updateHeader_890_, lean_object* v_continueLet_891_, lean_object* v_var_892_, lean_object* v___y_893_, lean_object* v___y_894_, lean_object* v___y_895_){
_start:
{
size_t v_sz_897_; size_t v___x_898_; lean_object* v___x_899_; 
v_sz_897_ = lean_array_size(v_args_888_);
v___x_898_ = ((size_t)0ULL);
v___x_899_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__3___redArg(v_sz_897_, v___x_898_, v_args_888_, v___y_893_);
if (lean_ptr_tag(v___x_899_) == 0)
{
lean_object* v_a_900_; lean_object* v_name_901_; lean_object* v_cidx_902_; lean_object* v_size_903_; lean_object* v_usize_904_; lean_object* v_ssize_905_; lean_object* v___x_907_; uint8_t v_isShared_908_; uint8_t v_isSharedCheck_914_; 
v_a_900_ = lean_ctor_get(v___x_899_, 0);
lean_inc(v_a_900_);
lean_dec_ref_known(v___x_899_, 1);
v_name_901_ = lean_ctor_get(v_i_889_, 0);
v_cidx_902_ = lean_ctor_get(v_i_889_, 1);
v_size_903_ = lean_ctor_get(v_i_889_, 2);
v_usize_904_ = lean_ctor_get(v_i_889_, 3);
v_ssize_905_ = lean_ctor_get(v_i_889_, 4);
v_isSharedCheck_914_ = !lean_is_exclusive(v_i_889_);
if (v_isSharedCheck_914_ == 0)
{
v___x_907_ = v_i_889_;
v_isShared_908_ = v_isSharedCheck_914_;
goto v_resetjp_906_;
}
else
{
lean_inc(v_ssize_905_);
lean_inc(v_usize_904_);
lean_inc(v_size_903_);
lean_inc(v_cidx_902_);
lean_inc(v_name_901_);
lean_dec(v_i_889_);
v___x_907_ = lean_box(0);
v_isShared_908_ = v_isSharedCheck_914_;
goto v_resetjp_906_;
}
v_resetjp_906_:
{
lean_object* v___x_910_; 
if (v_isShared_908_ == 0)
{
v___x_910_ = v___x_907_;
goto v_reusejp_909_;
}
else
{
lean_object* v_reuseFailAlloc_913_; 
v_reuseFailAlloc_913_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_913_, 0, v_name_901_);
lean_ctor_set(v_reuseFailAlloc_913_, 1, v_cidx_902_);
lean_ctor_set(v_reuseFailAlloc_913_, 2, v_size_903_);
lean_ctor_set(v_reuseFailAlloc_913_, 3, v_usize_904_);
lean_ctor_set(v_reuseFailAlloc_913_, 4, v_ssize_905_);
v___x_910_ = v_reuseFailAlloc_913_;
goto v_reusejp_909_;
}
v_reusejp_909_:
{
lean_object* v___x_911_; lean_object* v___x_912_; 
v___x_911_ = lean_alloc_ctor(2, 3, 1);
lean_ctor_set(v___x_911_, 0, v_var_892_);
lean_ctor_set(v___x_911_, 1, v___x_910_);
lean_ctor_set(v___x_911_, 2, v_a_900_);
lean_ctor_set_uint8(v___x_911_, sizeof(void*)*3, v_updateHeader_890_);
lean_inc(v___y_895_);
lean_inc_ref(v___y_894_);
lean_inc(v___y_893_);
v___x_912_ = lean_apply_5(v_continueLet_891_, v___x_911_, v___y_893_, v___y_894_, v___y_895_, lean_box(0));
return v___x_912_;
}
}
}
else
{
lean_object* v_a_915_; lean_object* v___x_917_; uint8_t v_isShared_918_; uint8_t v_isSharedCheck_922_; 
lean_dec(v_var_892_);
lean_dec_ref(v_continueLet_891_);
lean_dec_ref(v_i_889_);
v_a_915_ = lean_ctor_get(v___x_899_, 0);
v_isSharedCheck_922_ = !lean_is_exclusive(v___x_899_);
if (v_isSharedCheck_922_ == 0)
{
v___x_917_ = v___x_899_;
v_isShared_918_ = v_isSharedCheck_922_;
goto v_resetjp_916_;
}
else
{
lean_inc(v_a_915_);
lean_dec(v___x_899_);
v___x_917_ = lean_box(0);
v_isShared_918_ = v_isSharedCheck_922_;
goto v_resetjp_916_;
}
v_resetjp_916_:
{
lean_object* v___x_920_; 
if (v_isShared_918_ == 0)
{
v___x_920_ = v___x_917_;
goto v_reusejp_919_;
}
else
{
lean_object* v_reuseFailAlloc_921_; 
v_reuseFailAlloc_921_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_921_, 0, v_a_915_);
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
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__6___boxed(lean_object* v_args_923_, lean_object* v_i_924_, lean_object* v_updateHeader_925_, lean_object* v_continueLet_926_, lean_object* v_var_927_, lean_object* v___y_928_, lean_object* v___y_929_, lean_object* v___y_930_, lean_object* v___y_931_){
_start:
{
uint8_t v_updateHeader_7668__boxed_932_; lean_object* v_res_933_; 
v_updateHeader_7668__boxed_932_ = lean_unbox(v_updateHeader_925_);
v_res_933_ = l_Lean_IR_ToIR_lowerLet___lam__6(v_args_923_, v_i_924_, v_updateHeader_7668__boxed_932_, v_continueLet_926_, v_var_927_, v___y_928_, v___y_929_, v___y_930_);
lean_dec(v___y_930_);
lean_dec_ref(v___y_929_);
lean_dec(v___y_928_);
return v_res_933_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__9(lean_object* v_continueLet_934_, lean_object* v_var_935_, lean_object* v___y_936_, lean_object* v___y_937_, lean_object* v___y_938_){
_start:
{
lean_object* v___x_940_; lean_object* v___x_941_; 
v___x_940_ = lean_alloc_ctor(12, 1, 0);
lean_ctor_set(v___x_940_, 0, v_var_935_);
lean_inc(v___y_938_);
lean_inc_ref(v___y_937_);
lean_inc(v___y_936_);
v___x_941_ = lean_apply_5(v_continueLet_934_, v___x_940_, v___y_936_, v___y_937_, v___y_938_, lean_box(0));
return v___x_941_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__9___boxed(lean_object* v_continueLet_942_, lean_object* v_var_943_, lean_object* v___y_944_, lean_object* v___y_945_, lean_object* v___y_946_, lean_object* v___y_947_){
_start:
{
lean_object* v_res_948_; 
v_res_948_ = l_Lean_IR_ToIR_lowerLet___lam__9(v_continueLet_942_, v_var_943_, v___y_944_, v___y_945_, v___y_946_);
lean_dec(v___y_946_);
lean_dec_ref(v___y_945_);
lean_dec(v___y_944_);
return v_res_948_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__1(lean_object* v_args_949_, lean_object* v_continueLet_950_, lean_object* v_id_951_, lean_object* v___y_952_, lean_object* v___y_953_, lean_object* v___y_954_){
_start:
{
size_t v_sz_956_; size_t v___x_957_; lean_object* v___x_958_; 
v_sz_956_ = lean_array_size(v_args_949_);
v___x_957_ = ((size_t)0ULL);
v___x_958_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__3___redArg(v_sz_956_, v___x_957_, v_args_949_, v___y_952_);
if (lean_ptr_tag(v___x_958_) == 0)
{
lean_object* v_a_959_; lean_object* v___x_960_; lean_object* v___x_961_; 
v_a_959_ = lean_ctor_get(v___x_958_, 0);
lean_inc(v_a_959_);
lean_dec_ref_known(v___x_958_, 1);
v___x_960_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_960_, 0, v_id_951_);
lean_ctor_set(v___x_960_, 1, v_a_959_);
lean_inc(v___y_954_);
lean_inc_ref(v___y_953_);
lean_inc(v___y_952_);
v___x_961_ = lean_apply_5(v_continueLet_950_, v___x_960_, v___y_952_, v___y_953_, v___y_954_, lean_box(0));
return v___x_961_;
}
else
{
lean_object* v_a_962_; lean_object* v___x_964_; uint8_t v_isShared_965_; uint8_t v_isSharedCheck_969_; 
lean_dec(v_id_951_);
lean_dec_ref(v_continueLet_950_);
v_a_962_ = lean_ctor_get(v___x_958_, 0);
v_isSharedCheck_969_ = !lean_is_exclusive(v___x_958_);
if (v_isSharedCheck_969_ == 0)
{
v___x_964_ = v___x_958_;
v_isShared_965_ = v_isSharedCheck_969_;
goto v_resetjp_963_;
}
else
{
lean_inc(v_a_962_);
lean_dec(v___x_958_);
v___x_964_ = lean_box(0);
v_isShared_965_ = v_isSharedCheck_969_;
goto v_resetjp_963_;
}
v_resetjp_963_:
{
lean_object* v___x_967_; 
if (v_isShared_965_ == 0)
{
v___x_967_ = v___x_964_;
goto v_reusejp_966_;
}
else
{
lean_object* v_reuseFailAlloc_968_; 
v_reuseFailAlloc_968_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_968_, 0, v_a_962_);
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
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__1___boxed(lean_object* v_args_970_, lean_object* v_continueLet_971_, lean_object* v_id_972_, lean_object* v___y_973_, lean_object* v___y_974_, lean_object* v___y_975_, lean_object* v___y_976_){
_start:
{
lean_object* v_res_977_; 
v_res_977_ = l_Lean_IR_ToIR_lowerLet___lam__1(v_args_970_, v_continueLet_971_, v_id_972_, v___y_973_, v___y_974_, v___y_975_);
lean_dec(v___y_975_);
lean_dec_ref(v___y_974_);
lean_dec(v___y_973_);
return v_res_977_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__0(lean_object* v_fvarId_978_, lean_object* v_k_979_, lean_object* v_type_980_, lean_object* v_e_981_, lean_object* v___y_982_, lean_object* v___y_983_, lean_object* v___y_984_){
_start:
{
lean_object* v___x_986_; 
v___x_986_ = l_Lean_IR_ToIR_bindVar___redArg(v_fvarId_978_, v___y_982_);
if (lean_ptr_tag(v___x_986_) == 0)
{
lean_object* v_a_987_; lean_object* v___x_988_; 
v_a_987_ = lean_ctor_get(v___x_986_, 0);
lean_inc(v_a_987_);
lean_dec_ref_known(v___x_986_, 1);
v___x_988_ = l_Lean_IR_ToIR_lowerCode(v_k_979_, v___y_982_, v___y_983_, v___y_984_);
if (lean_ptr_tag(v___x_988_) == 0)
{
lean_object* v_a_989_; lean_object* v___x_991_; uint8_t v_isShared_992_; uint8_t v_isSharedCheck_997_; 
v_a_989_ = lean_ctor_get(v___x_988_, 0);
v_isSharedCheck_997_ = !lean_is_exclusive(v___x_988_);
if (v_isSharedCheck_997_ == 0)
{
v___x_991_ = v___x_988_;
v_isShared_992_ = v_isSharedCheck_997_;
goto v_resetjp_990_;
}
else
{
lean_inc(v_a_989_);
lean_dec(v___x_988_);
v___x_991_ = lean_box(0);
v_isShared_992_ = v_isSharedCheck_997_;
goto v_resetjp_990_;
}
v_resetjp_990_:
{
lean_object* v___x_993_; lean_object* v___x_995_; 
v___x_993_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_993_, 0, v_a_987_);
lean_ctor_set(v___x_993_, 1, v_type_980_);
lean_ctor_set(v___x_993_, 2, v_e_981_);
lean_ctor_set(v___x_993_, 3, v_a_989_);
if (v_isShared_992_ == 0)
{
lean_ctor_set(v___x_991_, 0, v___x_993_);
v___x_995_ = v___x_991_;
goto v_reusejp_994_;
}
else
{
lean_object* v_reuseFailAlloc_996_; 
v_reuseFailAlloc_996_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_996_, 0, v___x_993_);
v___x_995_ = v_reuseFailAlloc_996_;
goto v_reusejp_994_;
}
v_reusejp_994_:
{
return v___x_995_;
}
}
}
else
{
lean_dec(v_a_987_);
lean_dec_ref(v_e_981_);
lean_dec(v_type_980_);
return v___x_988_;
}
}
else
{
lean_object* v_a_998_; lean_object* v___x_1000_; uint8_t v_isShared_1001_; uint8_t v_isSharedCheck_1005_; 
lean_dec_ref(v_e_981_);
lean_dec(v_type_980_);
lean_dec_ref(v_k_979_);
v_a_998_ = lean_ctor_get(v___x_986_, 0);
v_isSharedCheck_1005_ = !lean_is_exclusive(v___x_986_);
if (v_isSharedCheck_1005_ == 0)
{
v___x_1000_ = v___x_986_;
v_isShared_1001_ = v_isSharedCheck_1005_;
goto v_resetjp_999_;
}
else
{
lean_inc(v_a_998_);
lean_dec(v___x_986_);
v___x_1000_ = lean_box(0);
v_isShared_1001_ = v_isSharedCheck_1005_;
goto v_resetjp_999_;
}
v_resetjp_999_:
{
lean_object* v___x_1003_; 
if (v_isShared_1001_ == 0)
{
v___x_1003_ = v___x_1000_;
goto v_reusejp_1002_;
}
else
{
lean_object* v_reuseFailAlloc_1004_; 
v_reuseFailAlloc_1004_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1004_, 0, v_a_998_);
v___x_1003_ = v_reuseFailAlloc_1004_;
goto v_reusejp_1002_;
}
v_reusejp_1002_:
{
return v___x_1003_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__0___boxed(lean_object* v_fvarId_1006_, lean_object* v_k_1007_, lean_object* v_type_1008_, lean_object* v_e_1009_, lean_object* v___y_1010_, lean_object* v___y_1011_, lean_object* v___y_1012_, lean_object* v___y_1013_){
_start:
{
lean_object* v_res_1014_; 
v_res_1014_ = l_Lean_IR_ToIR_lowerLet___lam__0(v_fvarId_1006_, v_k_1007_, v_type_1008_, v_e_1009_, v___y_1010_, v___y_1011_, v___y_1012_);
lean_dec(v___y_1012_);
lean_dec_ref(v___y_1011_);
lean_dec(v___y_1010_);
return v_res_1014_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_withGetFVarValue(lean_object* v_decl_1015_, lean_object* v_k_1016_, lean_object* v_fvarId_1017_, lean_object* v_f_1018_, lean_object* v_a_1019_, lean_object* v_a_1020_, lean_object* v_a_1021_){
_start:
{
lean_object* v___x_1023_; 
v___x_1023_ = l_Lean_IR_ToIR_getFVarValue___redArg(v_fvarId_1017_, v_a_1019_);
if (lean_ptr_tag(v___x_1023_) == 0)
{
lean_object* v_a_1024_; 
v_a_1024_ = lean_ctor_get(v___x_1023_, 0);
lean_inc(v_a_1024_);
lean_dec_ref_known(v___x_1023_, 1);
if (!lean_is_scalar(v_a_1024_))
{
lean_object* v_id_1025_; lean_object* v___x_1026_; 
lean_dec_ref(v_k_1016_);
lean_dec_ref(v_decl_1015_);
v_id_1025_ = lean_ctor_get(v_a_1024_, 0);
lean_inc(v_id_1025_);
lean_dec_ref_known(v_a_1024_, 1);
lean_inc(v_a_1021_);
lean_inc_ref(v_a_1020_);
lean_inc(v_a_1019_);
v___x_1026_ = lean_apply_5(v_f_1018_, v_id_1025_, v_a_1019_, v_a_1020_, v_a_1021_, lean_box(0));
return v___x_1026_;
}
else
{
lean_object* v___x_1027_; 
lean_dec_ref(v_f_1018_);
v___x_1027_ = l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_mkErased___redArg(v_decl_1015_, v_k_1016_, v_a_1019_, v_a_1020_, v_a_1021_);
return v___x_1027_;
}
}
else
{
lean_object* v_a_1028_; lean_object* v___x_1030_; uint8_t v_isShared_1031_; uint8_t v_isSharedCheck_1035_; 
lean_dec_ref(v_f_1018_);
lean_dec_ref(v_k_1016_);
lean_dec_ref(v_decl_1015_);
v_a_1028_ = lean_ctor_get(v___x_1023_, 0);
v_isSharedCheck_1035_ = !lean_is_exclusive(v___x_1023_);
if (v_isSharedCheck_1035_ == 0)
{
v___x_1030_ = v___x_1023_;
v_isShared_1031_ = v_isSharedCheck_1035_;
goto v_resetjp_1029_;
}
else
{
lean_inc(v_a_1028_);
lean_dec(v___x_1023_);
v___x_1030_ = lean_box(0);
v_isShared_1031_ = v_isSharedCheck_1035_;
goto v_resetjp_1029_;
}
v_resetjp_1029_:
{
lean_object* v___x_1033_; 
if (v_isShared_1031_ == 0)
{
v___x_1033_ = v___x_1030_;
goto v_reusejp_1032_;
}
else
{
lean_object* v_reuseFailAlloc_1034_; 
v_reuseFailAlloc_1034_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1034_, 0, v_a_1028_);
v___x_1033_ = v_reuseFailAlloc_1034_;
goto v_reusejp_1032_;
}
v_reusejp_1032_:
{
return v___x_1033_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet(lean_object* v_decl_1036_, lean_object* v_k_1037_, lean_object* v_a_1038_, lean_object* v_a_1039_, lean_object* v_a_1040_){
_start:
{
lean_object* v_fvarId_1042_; lean_object* v_type_1043_; lean_object* v_value_1044_; lean_object* v_type_1045_; lean_object* v_continueLet_1046_; 
v_fvarId_1042_ = lean_ctor_get(v_decl_1036_, 0);
v_type_1043_ = lean_ctor_get(v_decl_1036_, 2);
v_value_1044_ = lean_ctor_get(v_decl_1036_, 3);
lean_inc(v_value_1044_);
v_type_1045_ = l_Lean_IR_toIRType(v_type_1043_);
lean_inc(v_type_1045_);
lean_inc_ref(v_k_1037_);
lean_inc(v_fvarId_1042_);
v_continueLet_1046_ = lean_alloc_closure((void*)(l_Lean_IR_ToIR_lowerLet___lam__0___boxed), 8, 3);
lean_closure_set(v_continueLet_1046_, 0, v_fvarId_1042_);
lean_closure_set(v_continueLet_1046_, 1, v_k_1037_);
lean_closure_set(v_continueLet_1046_, 2, v_type_1045_);
switch(lean_obj_tag(v_value_1044_))
{
case 0:
{
lean_object* v_value_1047_; lean_object* v___x_1049_; uint8_t v_isShared_1050_; uint8_t v_isSharedCheck_1057_; 
lean_inc(v_fvarId_1042_);
lean_dec_ref(v_continueLet_1046_);
lean_dec_ref(v_decl_1036_);
v_value_1047_ = lean_ctor_get(v_value_1044_, 0);
v_isSharedCheck_1057_ = !lean_is_exclusive(v_value_1044_);
if (v_isSharedCheck_1057_ == 0)
{
v___x_1049_ = v_value_1044_;
v_isShared_1050_ = v_isSharedCheck_1057_;
goto v_resetjp_1048_;
}
else
{
lean_inc(v_value_1047_);
lean_dec(v_value_1044_);
v___x_1049_ = lean_box(0);
v_isShared_1050_ = v_isSharedCheck_1057_;
goto v_resetjp_1048_;
}
v_resetjp_1048_:
{
lean_object* v___x_1051_; lean_object* v_fst_1052_; lean_object* v___x_1054_; 
v___x_1051_ = l_Lean_IR_ToIR_lowerLitValue(v_value_1047_);
v_fst_1052_ = lean_ctor_get(v___x_1051_, 0);
lean_inc(v_fst_1052_);
lean_dec_ref(v___x_1051_);
if (v_isShared_1050_ == 0)
{
lean_ctor_set_tag(v___x_1049_, 11);
lean_ctor_set(v___x_1049_, 0, v_fst_1052_);
v___x_1054_ = v___x_1049_;
goto v_reusejp_1053_;
}
else
{
lean_object* v_reuseFailAlloc_1056_; 
v_reuseFailAlloc_1056_ = lean_alloc_ctor(11, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1056_, 0, v_fst_1052_);
v___x_1054_ = v_reuseFailAlloc_1056_;
goto v_reusejp_1053_;
}
v_reusejp_1053_:
{
lean_object* v___x_1055_; 
v___x_1055_ = l_Lean_IR_ToIR_lowerLet___lam__0(v_fvarId_1042_, v_k_1037_, v_type_1045_, v___x_1054_, v_a_1038_, v_a_1039_, v_a_1040_);
return v___x_1055_;
}
}
}
case 1:
{
lean_object* v___x_1058_; 
lean_dec_ref(v_continueLet_1046_);
lean_dec(v_type_1045_);
v___x_1058_ = l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_mkErased___redArg(v_decl_1036_, v_k_1037_, v_a_1038_, v_a_1039_, v_a_1040_);
return v___x_1058_;
}
case 4:
{
lean_object* v_fvarId_1059_; lean_object* v_args_1060_; lean_object* v___f_1061_; lean_object* v___x_1062_; 
lean_dec(v_type_1045_);
v_fvarId_1059_ = lean_ctor_get(v_value_1044_, 0);
lean_inc(v_fvarId_1059_);
v_args_1060_ = lean_ctor_get(v_value_1044_, 1);
lean_inc_ref(v_args_1060_);
lean_dec_ref_known(v_value_1044_, 2);
v___f_1061_ = lean_alloc_closure((void*)(l_Lean_IR_ToIR_lowerLet___lam__1___boxed), 7, 2);
lean_closure_set(v___f_1061_, 0, v_args_1060_);
lean_closure_set(v___f_1061_, 1, v_continueLet_1046_);
v___x_1062_ = l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_withGetFVarValue(v_decl_1036_, v_k_1037_, v_fvarId_1059_, v___f_1061_, v_a_1038_, v_a_1039_, v_a_1040_);
lean_dec(v_fvarId_1059_);
return v___x_1062_;
}
case 5:
{
lean_object* v_i_1063_; lean_object* v_args_1064_; lean_object* v___x_1066_; uint8_t v_isShared_1067_; uint8_t v_isSharedCheck_1096_; 
lean_inc(v_fvarId_1042_);
lean_dec_ref(v_continueLet_1046_);
lean_dec_ref(v_decl_1036_);
v_i_1063_ = lean_ctor_get(v_value_1044_, 0);
v_args_1064_ = lean_ctor_get(v_value_1044_, 1);
v_isSharedCheck_1096_ = !lean_is_exclusive(v_value_1044_);
if (v_isSharedCheck_1096_ == 0)
{
v___x_1066_ = v_value_1044_;
v_isShared_1067_ = v_isSharedCheck_1096_;
goto v_resetjp_1065_;
}
else
{
lean_inc(v_args_1064_);
lean_inc(v_i_1063_);
lean_dec(v_value_1044_);
v___x_1066_ = lean_box(0);
v_isShared_1067_ = v_isSharedCheck_1096_;
goto v_resetjp_1065_;
}
v_resetjp_1065_:
{
size_t v_sz_1068_; size_t v___x_1069_; lean_object* v___x_1070_; 
v_sz_1068_ = lean_array_size(v_args_1064_);
v___x_1069_ = ((size_t)0ULL);
v___x_1070_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__3___redArg(v_sz_1068_, v___x_1069_, v_args_1064_, v_a_1038_);
if (lean_ptr_tag(v___x_1070_) == 0)
{
lean_object* v_a_1071_; lean_object* v_name_1072_; lean_object* v_cidx_1073_; lean_object* v_size_1074_; lean_object* v_usize_1075_; lean_object* v_ssize_1076_; lean_object* v___x_1078_; uint8_t v_isShared_1079_; uint8_t v_isSharedCheck_1087_; 
v_a_1071_ = lean_ctor_get(v___x_1070_, 0);
lean_inc(v_a_1071_);
lean_dec_ref_known(v___x_1070_, 1);
v_name_1072_ = lean_ctor_get(v_i_1063_, 0);
v_cidx_1073_ = lean_ctor_get(v_i_1063_, 1);
v_size_1074_ = lean_ctor_get(v_i_1063_, 2);
v_usize_1075_ = lean_ctor_get(v_i_1063_, 3);
v_ssize_1076_ = lean_ctor_get(v_i_1063_, 4);
v_isSharedCheck_1087_ = !lean_is_exclusive(v_i_1063_);
if (v_isSharedCheck_1087_ == 0)
{
v___x_1078_ = v_i_1063_;
v_isShared_1079_ = v_isSharedCheck_1087_;
goto v_resetjp_1077_;
}
else
{
lean_inc(v_ssize_1076_);
lean_inc(v_usize_1075_);
lean_inc(v_size_1074_);
lean_inc(v_cidx_1073_);
lean_inc(v_name_1072_);
lean_dec(v_i_1063_);
v___x_1078_ = lean_box(0);
v_isShared_1079_ = v_isSharedCheck_1087_;
goto v_resetjp_1077_;
}
v_resetjp_1077_:
{
lean_object* v___x_1081_; 
if (v_isShared_1079_ == 0)
{
v___x_1081_ = v___x_1078_;
goto v_reusejp_1080_;
}
else
{
lean_object* v_reuseFailAlloc_1086_; 
v_reuseFailAlloc_1086_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1086_, 0, v_name_1072_);
lean_ctor_set(v_reuseFailAlloc_1086_, 1, v_cidx_1073_);
lean_ctor_set(v_reuseFailAlloc_1086_, 2, v_size_1074_);
lean_ctor_set(v_reuseFailAlloc_1086_, 3, v_usize_1075_);
lean_ctor_set(v_reuseFailAlloc_1086_, 4, v_ssize_1076_);
v___x_1081_ = v_reuseFailAlloc_1086_;
goto v_reusejp_1080_;
}
v_reusejp_1080_:
{
lean_object* v___x_1083_; 
if (v_isShared_1067_ == 0)
{
lean_ctor_set_tag(v___x_1066_, 0);
lean_ctor_set(v___x_1066_, 1, v_a_1071_);
lean_ctor_set(v___x_1066_, 0, v___x_1081_);
v___x_1083_ = v___x_1066_;
goto v_reusejp_1082_;
}
else
{
lean_object* v_reuseFailAlloc_1085_; 
v_reuseFailAlloc_1085_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1085_, 0, v___x_1081_);
lean_ctor_set(v_reuseFailAlloc_1085_, 1, v_a_1071_);
v___x_1083_ = v_reuseFailAlloc_1085_;
goto v_reusejp_1082_;
}
v_reusejp_1082_:
{
lean_object* v___x_1084_; 
v___x_1084_ = l_Lean_IR_ToIR_lowerLet___lam__0(v_fvarId_1042_, v_k_1037_, v_type_1045_, v___x_1083_, v_a_1038_, v_a_1039_, v_a_1040_);
return v___x_1084_;
}
}
}
}
else
{
lean_object* v_a_1088_; lean_object* v___x_1090_; uint8_t v_isShared_1091_; uint8_t v_isSharedCheck_1095_; 
lean_del_object(v___x_1066_);
lean_dec_ref(v_i_1063_);
lean_dec(v_type_1045_);
lean_dec(v_fvarId_1042_);
lean_dec_ref(v_k_1037_);
v_a_1088_ = lean_ctor_get(v___x_1070_, 0);
v_isSharedCheck_1095_ = !lean_is_exclusive(v___x_1070_);
if (v_isSharedCheck_1095_ == 0)
{
v___x_1090_ = v___x_1070_;
v_isShared_1091_ = v_isSharedCheck_1095_;
goto v_resetjp_1089_;
}
else
{
lean_inc(v_a_1088_);
lean_dec(v___x_1070_);
v___x_1090_ = lean_box(0);
v_isShared_1091_ = v_isSharedCheck_1095_;
goto v_resetjp_1089_;
}
v_resetjp_1089_:
{
lean_object* v___x_1093_; 
if (v_isShared_1091_ == 0)
{
v___x_1093_ = v___x_1090_;
goto v_reusejp_1092_;
}
else
{
lean_object* v_reuseFailAlloc_1094_; 
v_reuseFailAlloc_1094_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1094_, 0, v_a_1088_);
v___x_1093_ = v_reuseFailAlloc_1094_;
goto v_reusejp_1092_;
}
v_reusejp_1092_:
{
return v___x_1093_;
}
}
}
}
}
case 6:
{
lean_object* v_i_1097_; lean_object* v_var_1098_; lean_object* v___f_1099_; lean_object* v___x_1100_; 
lean_dec(v_type_1045_);
v_i_1097_ = lean_ctor_get(v_value_1044_, 0);
lean_inc(v_i_1097_);
v_var_1098_ = lean_ctor_get(v_value_1044_, 1);
lean_inc(v_var_1098_);
lean_dec_ref_known(v_value_1044_, 2);
v___f_1099_ = lean_alloc_closure((void*)(l_Lean_IR_ToIR_lowerLet___lam__2___boxed), 7, 2);
lean_closure_set(v___f_1099_, 0, v_i_1097_);
lean_closure_set(v___f_1099_, 1, v_continueLet_1046_);
v___x_1100_ = l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_withGetFVarValue(v_decl_1036_, v_k_1037_, v_var_1098_, v___f_1099_, v_a_1038_, v_a_1039_, v_a_1040_);
lean_dec(v_var_1098_);
return v___x_1100_;
}
case 7:
{
lean_object* v_i_1101_; lean_object* v_var_1102_; lean_object* v___f_1103_; lean_object* v___x_1104_; 
lean_dec(v_type_1045_);
v_i_1101_ = lean_ctor_get(v_value_1044_, 0);
lean_inc(v_i_1101_);
v_var_1102_ = lean_ctor_get(v_value_1044_, 1);
lean_inc(v_var_1102_);
lean_dec_ref_known(v_value_1044_, 2);
v___f_1103_ = lean_alloc_closure((void*)(l_Lean_IR_ToIR_lowerLet___lam__3___boxed), 7, 2);
lean_closure_set(v___f_1103_, 0, v_i_1101_);
lean_closure_set(v___f_1103_, 1, v_continueLet_1046_);
v___x_1104_ = l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_withGetFVarValue(v_decl_1036_, v_k_1037_, v_var_1102_, v___f_1103_, v_a_1038_, v_a_1039_, v_a_1040_);
lean_dec(v_var_1102_);
return v___x_1104_;
}
case 8:
{
lean_object* v_n_1105_; lean_object* v_offset_1106_; lean_object* v_var_1107_; lean_object* v___f_1108_; lean_object* v___x_1109_; 
lean_dec(v_type_1045_);
v_n_1105_ = lean_ctor_get(v_value_1044_, 0);
lean_inc(v_n_1105_);
v_offset_1106_ = lean_ctor_get(v_value_1044_, 1);
lean_inc(v_offset_1106_);
v_var_1107_ = lean_ctor_get(v_value_1044_, 2);
lean_inc(v_var_1107_);
lean_dec_ref_known(v_value_1044_, 3);
v___f_1108_ = lean_alloc_closure((void*)(l_Lean_IR_ToIR_lowerLet___lam__4___boxed), 8, 3);
lean_closure_set(v___f_1108_, 0, v_n_1105_);
lean_closure_set(v___f_1108_, 1, v_offset_1106_);
lean_closure_set(v___f_1108_, 2, v_continueLet_1046_);
v___x_1109_ = l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_withGetFVarValue(v_decl_1036_, v_k_1037_, v_var_1107_, v___f_1108_, v_a_1038_, v_a_1039_, v_a_1040_);
lean_dec(v_var_1107_);
return v___x_1109_;
}
case 9:
{
lean_object* v_fn_1110_; lean_object* v_args_1111_; size_t v_sz_1112_; size_t v___x_1113_; lean_object* v___x_1114_; 
lean_inc(v_fvarId_1042_);
lean_dec_ref(v_continueLet_1046_);
lean_dec_ref(v_decl_1036_);
v_fn_1110_ = lean_ctor_get(v_value_1044_, 0);
lean_inc(v_fn_1110_);
v_args_1111_ = lean_ctor_get(v_value_1044_, 1);
lean_inc_ref(v_args_1111_);
lean_dec_ref_known(v_value_1044_, 2);
v_sz_1112_ = lean_array_size(v_args_1111_);
v___x_1113_ = ((size_t)0ULL);
v___x_1114_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__3___redArg(v_sz_1112_, v___x_1113_, v_args_1111_, v_a_1038_);
if (lean_ptr_tag(v___x_1114_) == 0)
{
lean_object* v_a_1115_; lean_object* v___x_1116_; 
v_a_1115_ = lean_ctor_get(v___x_1114_, 0);
lean_inc(v_a_1115_);
lean_dec_ref_known(v___x_1114_, 1);
v___x_1116_ = l_Lean_IR_ToIR_getDeclModule___redArg(v_fn_1110_, v_a_1040_);
if (lean_ptr_tag(v___x_1116_) == 0)
{
lean_object* v_a_1117_; lean_object* v___x_1118_; lean_object* v___x_1119_; 
v_a_1117_ = lean_ctor_get(v___x_1116_, 0);
lean_inc(v_a_1117_);
lean_dec_ref_known(v___x_1116_, 1);
v___x_1118_ = lean_alloc_ctor(6, 3, 0);
lean_ctor_set(v___x_1118_, 0, v_fn_1110_);
lean_ctor_set(v___x_1118_, 1, v_a_1115_);
lean_ctor_set(v___x_1118_, 2, v_a_1117_);
v___x_1119_ = l_Lean_IR_ToIR_lowerLet___lam__0(v_fvarId_1042_, v_k_1037_, v_type_1045_, v___x_1118_, v_a_1038_, v_a_1039_, v_a_1040_);
return v___x_1119_;
}
else
{
lean_object* v_a_1120_; lean_object* v___x_1122_; uint8_t v_isShared_1123_; uint8_t v_isSharedCheck_1127_; 
lean_dec(v_a_1115_);
lean_dec(v_fn_1110_);
lean_dec(v_type_1045_);
lean_dec(v_fvarId_1042_);
lean_dec_ref(v_k_1037_);
v_a_1120_ = lean_ctor_get(v___x_1116_, 0);
v_isSharedCheck_1127_ = !lean_is_exclusive(v___x_1116_);
if (v_isSharedCheck_1127_ == 0)
{
v___x_1122_ = v___x_1116_;
v_isShared_1123_ = v_isSharedCheck_1127_;
goto v_resetjp_1121_;
}
else
{
lean_inc(v_a_1120_);
lean_dec(v___x_1116_);
v___x_1122_ = lean_box(0);
v_isShared_1123_ = v_isSharedCheck_1127_;
goto v_resetjp_1121_;
}
v_resetjp_1121_:
{
lean_object* v___x_1125_; 
if (v_isShared_1123_ == 0)
{
v___x_1125_ = v___x_1122_;
goto v_reusejp_1124_;
}
else
{
lean_object* v_reuseFailAlloc_1126_; 
v_reuseFailAlloc_1126_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1126_, 0, v_a_1120_);
v___x_1125_ = v_reuseFailAlloc_1126_;
goto v_reusejp_1124_;
}
v_reusejp_1124_:
{
return v___x_1125_;
}
}
}
}
else
{
lean_object* v_a_1128_; lean_object* v___x_1130_; uint8_t v_isShared_1131_; uint8_t v_isSharedCheck_1135_; 
lean_dec(v_fn_1110_);
lean_dec(v_type_1045_);
lean_dec(v_fvarId_1042_);
lean_dec_ref(v_k_1037_);
v_a_1128_ = lean_ctor_get(v___x_1114_, 0);
v_isSharedCheck_1135_ = !lean_is_exclusive(v___x_1114_);
if (v_isSharedCheck_1135_ == 0)
{
v___x_1130_ = v___x_1114_;
v_isShared_1131_ = v_isSharedCheck_1135_;
goto v_resetjp_1129_;
}
else
{
lean_inc(v_a_1128_);
lean_dec(v___x_1114_);
v___x_1130_ = lean_box(0);
v_isShared_1131_ = v_isSharedCheck_1135_;
goto v_resetjp_1129_;
}
v_resetjp_1129_:
{
lean_object* v___x_1133_; 
if (v_isShared_1131_ == 0)
{
v___x_1133_ = v___x_1130_;
goto v_reusejp_1132_;
}
else
{
lean_object* v_reuseFailAlloc_1134_; 
v_reuseFailAlloc_1134_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1134_, 0, v_a_1128_);
v___x_1133_ = v_reuseFailAlloc_1134_;
goto v_reusejp_1132_;
}
v_reusejp_1132_:
{
return v___x_1133_;
}
}
}
}
case 10:
{
lean_object* v_fn_1136_; lean_object* v_args_1137_; size_t v_sz_1138_; size_t v___x_1139_; lean_object* v___x_1140_; 
lean_inc(v_fvarId_1042_);
lean_dec_ref(v_continueLet_1046_);
lean_dec_ref(v_decl_1036_);
v_fn_1136_ = lean_ctor_get(v_value_1044_, 0);
lean_inc(v_fn_1136_);
v_args_1137_ = lean_ctor_get(v_value_1044_, 1);
lean_inc_ref(v_args_1137_);
lean_dec_ref_known(v_value_1044_, 2);
v_sz_1138_ = lean_array_size(v_args_1137_);
v___x_1139_ = ((size_t)0ULL);
v___x_1140_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__3___redArg(v_sz_1138_, v___x_1139_, v_args_1137_, v_a_1038_);
if (lean_ptr_tag(v___x_1140_) == 0)
{
lean_object* v_a_1141_; lean_object* v___x_1142_; 
v_a_1141_ = lean_ctor_get(v___x_1140_, 0);
lean_inc(v_a_1141_);
lean_dec_ref_known(v___x_1140_, 1);
v___x_1142_ = l_Lean_IR_ToIR_getDeclModule___redArg(v_fn_1136_, v_a_1040_);
if (lean_ptr_tag(v___x_1142_) == 0)
{
lean_object* v_a_1143_; lean_object* v___x_1144_; lean_object* v___x_1145_; 
v_a_1143_ = lean_ctor_get(v___x_1142_, 0);
lean_inc(v_a_1143_);
lean_dec_ref_known(v___x_1142_, 1);
v___x_1144_ = lean_alloc_ctor(7, 3, 0);
lean_ctor_set(v___x_1144_, 0, v_fn_1136_);
lean_ctor_set(v___x_1144_, 1, v_a_1141_);
lean_ctor_set(v___x_1144_, 2, v_a_1143_);
v___x_1145_ = l_Lean_IR_ToIR_lowerLet___lam__0(v_fvarId_1042_, v_k_1037_, v_type_1045_, v___x_1144_, v_a_1038_, v_a_1039_, v_a_1040_);
return v___x_1145_;
}
else
{
lean_object* v_a_1146_; lean_object* v___x_1148_; uint8_t v_isShared_1149_; uint8_t v_isSharedCheck_1153_; 
lean_dec(v_a_1141_);
lean_dec(v_fn_1136_);
lean_dec(v_type_1045_);
lean_dec(v_fvarId_1042_);
lean_dec_ref(v_k_1037_);
v_a_1146_ = lean_ctor_get(v___x_1142_, 0);
v_isSharedCheck_1153_ = !lean_is_exclusive(v___x_1142_);
if (v_isSharedCheck_1153_ == 0)
{
v___x_1148_ = v___x_1142_;
v_isShared_1149_ = v_isSharedCheck_1153_;
goto v_resetjp_1147_;
}
else
{
lean_inc(v_a_1146_);
lean_dec(v___x_1142_);
v___x_1148_ = lean_box(0);
v_isShared_1149_ = v_isSharedCheck_1153_;
goto v_resetjp_1147_;
}
v_resetjp_1147_:
{
lean_object* v___x_1151_; 
if (v_isShared_1149_ == 0)
{
v___x_1151_ = v___x_1148_;
goto v_reusejp_1150_;
}
else
{
lean_object* v_reuseFailAlloc_1152_; 
v_reuseFailAlloc_1152_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1152_, 0, v_a_1146_);
v___x_1151_ = v_reuseFailAlloc_1152_;
goto v_reusejp_1150_;
}
v_reusejp_1150_:
{
return v___x_1151_;
}
}
}
}
else
{
lean_object* v_a_1154_; lean_object* v___x_1156_; uint8_t v_isShared_1157_; uint8_t v_isSharedCheck_1161_; 
lean_dec(v_fn_1136_);
lean_dec(v_type_1045_);
lean_dec(v_fvarId_1042_);
lean_dec_ref(v_k_1037_);
v_a_1154_ = lean_ctor_get(v___x_1140_, 0);
v_isSharedCheck_1161_ = !lean_is_exclusive(v___x_1140_);
if (v_isSharedCheck_1161_ == 0)
{
v___x_1156_ = v___x_1140_;
v_isShared_1157_ = v_isSharedCheck_1161_;
goto v_resetjp_1155_;
}
else
{
lean_inc(v_a_1154_);
lean_dec(v___x_1140_);
v___x_1156_ = lean_box(0);
v_isShared_1157_ = v_isSharedCheck_1161_;
goto v_resetjp_1155_;
}
v_resetjp_1155_:
{
lean_object* v___x_1159_; 
if (v_isShared_1157_ == 0)
{
v___x_1159_ = v___x_1156_;
goto v_reusejp_1158_;
}
else
{
lean_object* v_reuseFailAlloc_1160_; 
v_reuseFailAlloc_1160_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1160_, 0, v_a_1154_);
v___x_1159_ = v_reuseFailAlloc_1160_;
goto v_reusejp_1158_;
}
v_reusejp_1158_:
{
return v___x_1159_;
}
}
}
}
case 11:
{
lean_object* v_n_1162_; lean_object* v_var_1163_; lean_object* v___f_1164_; lean_object* v___x_1165_; 
lean_dec(v_type_1045_);
v_n_1162_ = lean_ctor_get(v_value_1044_, 0);
lean_inc(v_n_1162_);
v_var_1163_ = lean_ctor_get(v_value_1044_, 1);
lean_inc(v_var_1163_);
lean_dec_ref_known(v_value_1044_, 2);
v___f_1164_ = lean_alloc_closure((void*)(l_Lean_IR_ToIR_lowerLet___lam__5___boxed), 7, 2);
lean_closure_set(v___f_1164_, 0, v_n_1162_);
lean_closure_set(v___f_1164_, 1, v_continueLet_1046_);
v___x_1165_ = l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_withGetFVarValue(v_decl_1036_, v_k_1037_, v_var_1163_, v___f_1164_, v_a_1038_, v_a_1039_, v_a_1040_);
lean_dec(v_var_1163_);
return v___x_1165_;
}
case 12:
{
lean_object* v_var_1166_; lean_object* v_i_1167_; uint8_t v_updateHeader_1168_; lean_object* v_args_1169_; lean_object* v___x_1170_; lean_object* v___f_1171_; lean_object* v___x_1172_; 
lean_dec(v_type_1045_);
v_var_1166_ = lean_ctor_get(v_value_1044_, 0);
lean_inc(v_var_1166_);
v_i_1167_ = lean_ctor_get(v_value_1044_, 1);
lean_inc_ref(v_i_1167_);
v_updateHeader_1168_ = lean_ctor_get_uint8(v_value_1044_, sizeof(void*)*3);
v_args_1169_ = lean_ctor_get(v_value_1044_, 2);
lean_inc_ref(v_args_1169_);
lean_dec_ref_known(v_value_1044_, 3);
v___x_1170_ = lean_box(v_updateHeader_1168_);
v___f_1171_ = lean_alloc_closure((void*)(l_Lean_IR_ToIR_lowerLet___lam__6___boxed), 9, 4);
lean_closure_set(v___f_1171_, 0, v_args_1169_);
lean_closure_set(v___f_1171_, 1, v_i_1167_);
lean_closure_set(v___f_1171_, 2, v___x_1170_);
lean_closure_set(v___f_1171_, 3, v_continueLet_1046_);
v___x_1172_ = l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_withGetFVarValue(v_decl_1036_, v_k_1037_, v_var_1166_, v___f_1171_, v_a_1038_, v_a_1039_, v_a_1040_);
lean_dec(v_var_1166_);
return v___x_1172_;
}
case 13:
{
lean_object* v_ty_1173_; lean_object* v_fvarId_1174_; lean_object* v___f_1175_; lean_object* v___x_1176_; 
lean_dec(v_type_1045_);
v_ty_1173_ = lean_ctor_get(v_value_1044_, 0);
lean_inc_ref(v_ty_1173_);
v_fvarId_1174_ = lean_ctor_get(v_value_1044_, 1);
lean_inc(v_fvarId_1174_);
lean_dec_ref_known(v_value_1044_, 2);
v___f_1175_ = lean_alloc_closure((void*)(l_Lean_IR_ToIR_lowerLet___lam__7___boxed), 7, 2);
lean_closure_set(v___f_1175_, 0, v_ty_1173_);
lean_closure_set(v___f_1175_, 1, v_continueLet_1046_);
v___x_1176_ = l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_withGetFVarValue(v_decl_1036_, v_k_1037_, v_fvarId_1174_, v___f_1175_, v_a_1038_, v_a_1039_, v_a_1040_);
lean_dec(v_fvarId_1174_);
return v___x_1176_;
}
case 14:
{
lean_object* v_fvarId_1177_; lean_object* v___f_1178_; lean_object* v___x_1179_; 
lean_dec(v_type_1045_);
v_fvarId_1177_ = lean_ctor_get(v_value_1044_, 0);
lean_inc(v_fvarId_1177_);
lean_dec_ref_known(v_value_1044_, 1);
v___f_1178_ = lean_alloc_closure((void*)(l_Lean_IR_ToIR_lowerLet___lam__8___boxed), 6, 1);
lean_closure_set(v___f_1178_, 0, v_continueLet_1046_);
v___x_1179_ = l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_withGetFVarValue(v_decl_1036_, v_k_1037_, v_fvarId_1177_, v___f_1178_, v_a_1038_, v_a_1039_, v_a_1040_);
lean_dec(v_fvarId_1177_);
return v___x_1179_;
}
case 15:
{
lean_object* v_fvarId_1180_; lean_object* v___f_1181_; lean_object* v___x_1182_; 
lean_dec(v_type_1045_);
v_fvarId_1180_ = lean_ctor_get(v_value_1044_, 0);
lean_inc(v_fvarId_1180_);
lean_dec_ref_known(v_value_1044_, 1);
v___f_1181_ = lean_alloc_closure((void*)(l_Lean_IR_ToIR_lowerLet___lam__9___boxed), 6, 1);
lean_closure_set(v___f_1181_, 0, v_continueLet_1046_);
v___x_1182_ = l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_withGetFVarValue(v_decl_1036_, v_k_1037_, v_fvarId_1180_, v___f_1181_, v_a_1038_, v_a_1039_, v_a_1040_);
lean_dec(v_fvarId_1180_);
return v___x_1182_;
}
default: LEAN_UNREACHABLE();
}
}
}
static lean_object* _init_l_Lean_IR_ToIR_lowerCode___closed__3(void){
_start:
{
lean_object* v___x_1186_; lean_object* v___x_1187_; lean_object* v___x_1188_; lean_object* v___x_1189_; lean_object* v___x_1190_; lean_object* v___x_1191_; 
v___x_1186_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__2));
v___x_1187_ = lean_unsigned_to_nat(15u);
v___x_1188_ = lean_unsigned_to_nat(139u);
v___x_1189_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__1));
v___x_1190_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__0));
v___x_1191_ = l_mkPanicMessageWithDecl(v___x_1190_, v___x_1189_, v___x_1188_, v___x_1187_, v___x_1186_);
return v___x_1191_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerAlt(lean_object* v_a_1192_, lean_object* v_a_1193_, lean_object* v_a_1194_, lean_object* v_a_1195_){
_start:
{
if (lean_ptr_tag(v_a_1192_) == 1)
{
lean_object* v_info_1197_; lean_object* v_code_1198_; lean_object* v___x_1200_; uint8_t v_isShared_1201_; uint8_t v_isSharedCheck_1234_; 
v_info_1197_ = lean_ctor_get(v_a_1192_, 0);
v_code_1198_ = lean_ctor_get(v_a_1192_, 1);
v_isSharedCheck_1234_ = !lean_is_exclusive(v_a_1192_);
if (v_isSharedCheck_1234_ == 0)
{
v___x_1200_ = v_a_1192_;
v_isShared_1201_ = v_isSharedCheck_1234_;
goto v_resetjp_1199_;
}
else
{
lean_inc(v_code_1198_);
lean_inc(v_info_1197_);
lean_dec(v_a_1192_);
v___x_1200_ = lean_box(0);
v_isShared_1201_ = v_isSharedCheck_1234_;
goto v_resetjp_1199_;
}
v_resetjp_1199_:
{
lean_object* v___x_1202_; 
v___x_1202_ = l_Lean_IR_ToIR_lowerCode(v_code_1198_, v_a_1193_, v_a_1194_, v_a_1195_);
if (lean_ptr_tag(v___x_1202_) == 0)
{
lean_object* v_a_1203_; lean_object* v___x_1205_; uint8_t v_isShared_1206_; uint8_t v_isSharedCheck_1225_; 
v_a_1203_ = lean_ctor_get(v___x_1202_, 0);
v_isSharedCheck_1225_ = !lean_is_exclusive(v___x_1202_);
if (v_isSharedCheck_1225_ == 0)
{
v___x_1205_ = v___x_1202_;
v_isShared_1206_ = v_isSharedCheck_1225_;
goto v_resetjp_1204_;
}
else
{
lean_inc(v_a_1203_);
lean_dec(v___x_1202_);
v___x_1205_ = lean_box(0);
v_isShared_1206_ = v_isSharedCheck_1225_;
goto v_resetjp_1204_;
}
v_resetjp_1204_:
{
lean_object* v_name_1207_; lean_object* v_cidx_1208_; lean_object* v_size_1209_; lean_object* v_usize_1210_; lean_object* v_ssize_1211_; lean_object* v___x_1213_; uint8_t v_isShared_1214_; uint8_t v_isSharedCheck_1224_; 
v_name_1207_ = lean_ctor_get(v_info_1197_, 0);
v_cidx_1208_ = lean_ctor_get(v_info_1197_, 1);
v_size_1209_ = lean_ctor_get(v_info_1197_, 2);
v_usize_1210_ = lean_ctor_get(v_info_1197_, 3);
v_ssize_1211_ = lean_ctor_get(v_info_1197_, 4);
v_isSharedCheck_1224_ = !lean_is_exclusive(v_info_1197_);
if (v_isSharedCheck_1224_ == 0)
{
v___x_1213_ = v_info_1197_;
v_isShared_1214_ = v_isSharedCheck_1224_;
goto v_resetjp_1212_;
}
else
{
lean_inc(v_ssize_1211_);
lean_inc(v_usize_1210_);
lean_inc(v_size_1209_);
lean_inc(v_cidx_1208_);
lean_inc(v_name_1207_);
lean_dec(v_info_1197_);
v___x_1213_ = lean_box(0);
v_isShared_1214_ = v_isSharedCheck_1224_;
goto v_resetjp_1212_;
}
v_resetjp_1212_:
{
lean_object* v___x_1216_; 
if (v_isShared_1214_ == 0)
{
v___x_1216_ = v___x_1213_;
goto v_reusejp_1215_;
}
else
{
lean_object* v_reuseFailAlloc_1223_; 
v_reuseFailAlloc_1223_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1223_, 0, v_name_1207_);
lean_ctor_set(v_reuseFailAlloc_1223_, 1, v_cidx_1208_);
lean_ctor_set(v_reuseFailAlloc_1223_, 2, v_size_1209_);
lean_ctor_set(v_reuseFailAlloc_1223_, 3, v_usize_1210_);
lean_ctor_set(v_reuseFailAlloc_1223_, 4, v_ssize_1211_);
v___x_1216_ = v_reuseFailAlloc_1223_;
goto v_reusejp_1215_;
}
v_reusejp_1215_:
{
lean_object* v___x_1218_; 
if (v_isShared_1201_ == 0)
{
lean_ctor_set_tag(v___x_1200_, 0);
lean_ctor_set(v___x_1200_, 1, v_a_1203_);
lean_ctor_set(v___x_1200_, 0, v___x_1216_);
v___x_1218_ = v___x_1200_;
goto v_reusejp_1217_;
}
else
{
lean_object* v_reuseFailAlloc_1222_; 
v_reuseFailAlloc_1222_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1222_, 0, v___x_1216_);
lean_ctor_set(v_reuseFailAlloc_1222_, 1, v_a_1203_);
v___x_1218_ = v_reuseFailAlloc_1222_;
goto v_reusejp_1217_;
}
v_reusejp_1217_:
{
lean_object* v___x_1220_; 
if (v_isShared_1206_ == 0)
{
lean_ctor_set(v___x_1205_, 0, v___x_1218_);
v___x_1220_ = v___x_1205_;
goto v_reusejp_1219_;
}
else
{
lean_object* v_reuseFailAlloc_1221_; 
v_reuseFailAlloc_1221_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1221_, 0, v___x_1218_);
v___x_1220_ = v_reuseFailAlloc_1221_;
goto v_reusejp_1219_;
}
v_reusejp_1219_:
{
return v___x_1220_;
}
}
}
}
}
}
else
{
lean_object* v_a_1226_; lean_object* v___x_1228_; uint8_t v_isShared_1229_; uint8_t v_isSharedCheck_1233_; 
lean_del_object(v___x_1200_);
lean_dec_ref(v_info_1197_);
v_a_1226_ = lean_ctor_get(v___x_1202_, 0);
v_isSharedCheck_1233_ = !lean_is_exclusive(v___x_1202_);
if (v_isSharedCheck_1233_ == 0)
{
v___x_1228_ = v___x_1202_;
v_isShared_1229_ = v_isSharedCheck_1233_;
goto v_resetjp_1227_;
}
else
{
lean_inc(v_a_1226_);
lean_dec(v___x_1202_);
v___x_1228_ = lean_box(0);
v_isShared_1229_ = v_isSharedCheck_1233_;
goto v_resetjp_1227_;
}
v_resetjp_1227_:
{
lean_object* v___x_1231_; 
if (v_isShared_1229_ == 0)
{
v___x_1231_ = v___x_1228_;
goto v_reusejp_1230_;
}
else
{
lean_object* v_reuseFailAlloc_1232_; 
v_reuseFailAlloc_1232_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1232_, 0, v_a_1226_);
v___x_1231_ = v_reuseFailAlloc_1232_;
goto v_reusejp_1230_;
}
v_reusejp_1230_:
{
return v___x_1231_;
}
}
}
}
}
else
{
lean_object* v_code_1235_; lean_object* v___x_1237_; uint8_t v_isShared_1238_; uint8_t v_isSharedCheck_1259_; 
v_code_1235_ = lean_ctor_get(v_a_1192_, 0);
v_isSharedCheck_1259_ = !lean_is_exclusive(v_a_1192_);
if (v_isSharedCheck_1259_ == 0)
{
v___x_1237_ = v_a_1192_;
v_isShared_1238_ = v_isSharedCheck_1259_;
goto v_resetjp_1236_;
}
else
{
lean_inc(v_code_1235_);
lean_dec(v_a_1192_);
v___x_1237_ = lean_box(0);
v_isShared_1238_ = v_isSharedCheck_1259_;
goto v_resetjp_1236_;
}
v_resetjp_1236_:
{
lean_object* v___x_1239_; 
v___x_1239_ = l_Lean_IR_ToIR_lowerCode(v_code_1235_, v_a_1193_, v_a_1194_, v_a_1195_);
if (lean_ptr_tag(v___x_1239_) == 0)
{
lean_object* v_a_1240_; lean_object* v___x_1242_; uint8_t v_isShared_1243_; uint8_t v_isSharedCheck_1250_; 
v_a_1240_ = lean_ctor_get(v___x_1239_, 0);
v_isSharedCheck_1250_ = !lean_is_exclusive(v___x_1239_);
if (v_isSharedCheck_1250_ == 0)
{
v___x_1242_ = v___x_1239_;
v_isShared_1243_ = v_isSharedCheck_1250_;
goto v_resetjp_1241_;
}
else
{
lean_inc(v_a_1240_);
lean_dec(v___x_1239_);
v___x_1242_ = lean_box(0);
v_isShared_1243_ = v_isSharedCheck_1250_;
goto v_resetjp_1241_;
}
v_resetjp_1241_:
{
lean_object* v___x_1245_; 
if (v_isShared_1238_ == 0)
{
lean_ctor_set_tag(v___x_1237_, 1);
lean_ctor_set(v___x_1237_, 0, v_a_1240_);
v___x_1245_ = v___x_1237_;
goto v_reusejp_1244_;
}
else
{
lean_object* v_reuseFailAlloc_1249_; 
v_reuseFailAlloc_1249_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1249_, 0, v_a_1240_);
v___x_1245_ = v_reuseFailAlloc_1249_;
goto v_reusejp_1244_;
}
v_reusejp_1244_:
{
lean_object* v___x_1247_; 
if (v_isShared_1243_ == 0)
{
lean_ctor_set(v___x_1242_, 0, v___x_1245_);
v___x_1247_ = v___x_1242_;
goto v_reusejp_1246_;
}
else
{
lean_object* v_reuseFailAlloc_1248_; 
v_reuseFailAlloc_1248_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1248_, 0, v___x_1245_);
v___x_1247_ = v_reuseFailAlloc_1248_;
goto v_reusejp_1246_;
}
v_reusejp_1246_:
{
return v___x_1247_;
}
}
}
}
else
{
lean_object* v_a_1251_; lean_object* v___x_1253_; uint8_t v_isShared_1254_; uint8_t v_isSharedCheck_1258_; 
lean_del_object(v___x_1237_);
v_a_1251_ = lean_ctor_get(v___x_1239_, 0);
v_isSharedCheck_1258_ = !lean_is_exclusive(v___x_1239_);
if (v_isSharedCheck_1258_ == 0)
{
v___x_1253_ = v___x_1239_;
v_isShared_1254_ = v_isSharedCheck_1258_;
goto v_resetjp_1252_;
}
else
{
lean_inc(v_a_1251_);
lean_dec(v___x_1239_);
v___x_1253_ = lean_box(0);
v_isShared_1254_ = v_isSharedCheck_1258_;
goto v_resetjp_1252_;
}
v_resetjp_1252_:
{
lean_object* v___x_1256_; 
if (v_isShared_1254_ == 0)
{
v___x_1256_ = v___x_1253_;
goto v_reusejp_1255_;
}
else
{
lean_object* v_reuseFailAlloc_1257_; 
v_reuseFailAlloc_1257_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1257_, 0, v_a_1251_);
v___x_1256_ = v_reuseFailAlloc_1257_;
goto v_reusejp_1255_;
}
v_reusejp_1255_:
{
return v___x_1256_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__4(size_t v_sz_1260_, size_t v_i_1261_, lean_object* v_bs_1262_, lean_object* v___y_1263_, lean_object* v___y_1264_, lean_object* v___y_1265_){
_start:
{
uint8_t v___x_1267_; 
v___x_1267_ = lean_usize_dec_lt(v_i_1261_, v_sz_1260_);
if (v___x_1267_ == 0)
{
lean_object* v___x_1268_; 
v___x_1268_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1268_, 0, v_bs_1262_);
return v___x_1268_;
}
else
{
lean_object* v_v_1269_; lean_object* v___x_1270_; lean_object* v_bs_x27_1271_; lean_object* v___x_1272_; 
v_v_1269_ = lean_array_uget(v_bs_1262_, v_i_1261_);
v___x_1270_ = lean_unsigned_to_nat(0u);
v_bs_x27_1271_ = lean_array_uset(v_bs_1262_, v_i_1261_, v___x_1270_);
v___x_1272_ = l_Lean_IR_ToIR_lowerAlt(v_v_1269_, v___y_1263_, v___y_1264_, v___y_1265_);
if (lean_ptr_tag(v___x_1272_) == 0)
{
lean_object* v_a_1273_; size_t v___x_1274_; size_t v___x_1275_; lean_object* v___x_1276_; 
v_a_1273_ = lean_ctor_get(v___x_1272_, 0);
lean_inc(v_a_1273_);
lean_dec_ref_known(v___x_1272_, 1);
v___x_1274_ = ((size_t)1ULL);
v___x_1275_ = lean_usize_add(v_i_1261_, v___x_1274_);
v___x_1276_ = lean_array_uset(v_bs_x27_1271_, v_i_1261_, v_a_1273_);
v_i_1261_ = v___x_1275_;
v_bs_1262_ = v___x_1276_;
goto _start;
}
else
{
lean_object* v_a_1278_; lean_object* v___x_1280_; uint8_t v_isShared_1281_; uint8_t v_isSharedCheck_1285_; 
lean_dec_ref(v_bs_x27_1271_);
v_a_1278_ = lean_ctor_get(v___x_1272_, 0);
v_isSharedCheck_1285_ = !lean_is_exclusive(v___x_1272_);
if (v_isSharedCheck_1285_ == 0)
{
v___x_1280_ = v___x_1272_;
v_isShared_1281_ = v_isSharedCheck_1285_;
goto v_resetjp_1279_;
}
else
{
lean_inc(v_a_1278_);
lean_dec(v___x_1272_);
v___x_1280_ = lean_box(0);
v_isShared_1281_ = v_isSharedCheck_1285_;
goto v_resetjp_1279_;
}
v_resetjp_1279_:
{
lean_object* v___x_1283_; 
if (v_isShared_1281_ == 0)
{
v___x_1283_ = v___x_1280_;
goto v_reusejp_1282_;
}
else
{
lean_object* v_reuseFailAlloc_1284_; 
v_reuseFailAlloc_1284_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1284_, 0, v_a_1278_);
v___x_1283_ = v_reuseFailAlloc_1284_;
goto v_reusejp_1282_;
}
v_reusejp_1282_:
{
return v___x_1283_;
}
}
}
}
}
}
static lean_object* _init_l_Lean_IR_ToIR_lowerCode___closed__5(void){
_start:
{
lean_object* v___x_1287_; lean_object* v___x_1288_; lean_object* v___x_1289_; lean_object* v___x_1290_; lean_object* v___x_1291_; lean_object* v___x_1292_; 
v___x_1287_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__4));
v___x_1288_ = lean_unsigned_to_nat(53u);
v___x_1289_ = lean_unsigned_to_nat(106u);
v___x_1290_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__1));
v___x_1291_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__0));
v___x_1292_ = l_mkPanicMessageWithDecl(v___x_1291_, v___x_1290_, v___x_1289_, v___x_1288_, v___x_1287_);
return v___x_1292_;
}
}
static lean_object* _init_l_Lean_IR_ToIR_lowerCode___closed__6(void){
_start:
{
lean_object* v___x_1293_; lean_object* v___x_1294_; lean_object* v___x_1295_; lean_object* v___x_1296_; lean_object* v___x_1297_; lean_object* v___x_1298_; 
v___x_1293_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__4));
v___x_1294_ = lean_unsigned_to_nat(44u);
v___x_1295_ = lean_unsigned_to_nat(117u);
v___x_1296_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__1));
v___x_1297_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__0));
v___x_1298_ = l_mkPanicMessageWithDecl(v___x_1297_, v___x_1296_, v___x_1295_, v___x_1294_, v___x_1293_);
return v___x_1298_;
}
}
static lean_object* _init_l_Lean_IR_ToIR_lowerCode___closed__7(void){
_start:
{
lean_object* v___x_1299_; lean_object* v___x_1300_; lean_object* v___x_1301_; lean_object* v___x_1302_; lean_object* v___x_1303_; lean_object* v___x_1304_; 
v___x_1299_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__4));
v___x_1300_ = lean_unsigned_to_nat(44u);
v___x_1301_ = lean_unsigned_to_nat(125u);
v___x_1302_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__1));
v___x_1303_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__0));
v___x_1304_ = l_mkPanicMessageWithDecl(v___x_1303_, v___x_1302_, v___x_1301_, v___x_1300_, v___x_1299_);
return v___x_1304_;
}
}
static lean_object* _init_l_Lean_IR_ToIR_lowerCode___closed__8(void){
_start:
{
lean_object* v___x_1305_; lean_object* v___x_1306_; lean_object* v___x_1307_; lean_object* v___x_1308_; lean_object* v___x_1309_; lean_object* v___x_1310_; 
v___x_1305_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__4));
v___x_1306_ = lean_unsigned_to_nat(34u);
v___x_1307_ = lean_unsigned_to_nat(124u);
v___x_1308_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__1));
v___x_1309_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__0));
v___x_1310_ = l_mkPanicMessageWithDecl(v___x_1309_, v___x_1308_, v___x_1307_, v___x_1306_, v___x_1305_);
return v___x_1310_;
}
}
static lean_object* _init_l_Lean_IR_ToIR_lowerCode___closed__9(void){
_start:
{
lean_object* v___x_1311_; lean_object* v___x_1312_; lean_object* v___x_1313_; lean_object* v___x_1314_; lean_object* v___x_1315_; lean_object* v___x_1316_; 
v___x_1311_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__4));
v___x_1312_ = lean_unsigned_to_nat(44u);
v___x_1313_ = lean_unsigned_to_nat(121u);
v___x_1314_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__1));
v___x_1315_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__0));
v___x_1316_ = l_mkPanicMessageWithDecl(v___x_1315_, v___x_1314_, v___x_1313_, v___x_1312_, v___x_1311_);
return v___x_1316_;
}
}
static lean_object* _init_l_Lean_IR_ToIR_lowerCode___closed__10(void){
_start:
{
lean_object* v___x_1317_; lean_object* v___x_1318_; lean_object* v___x_1319_; lean_object* v___x_1320_; lean_object* v___x_1321_; lean_object* v___x_1322_; 
v___x_1317_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__4));
v___x_1318_ = lean_unsigned_to_nat(34u);
v___x_1319_ = lean_unsigned_to_nat(120u);
v___x_1320_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__1));
v___x_1321_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__0));
v___x_1322_ = l_mkPanicMessageWithDecl(v___x_1321_, v___x_1320_, v___x_1319_, v___x_1318_, v___x_1317_);
return v___x_1322_;
}
}
static lean_object* _init_l_Lean_IR_ToIR_lowerCode___closed__11(void){
_start:
{
lean_object* v___x_1323_; lean_object* v___x_1324_; lean_object* v___x_1325_; lean_object* v___x_1326_; lean_object* v___x_1327_; lean_object* v___x_1328_; 
v___x_1323_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__4));
v___x_1324_ = lean_unsigned_to_nat(41u);
v___x_1325_ = lean_unsigned_to_nat(128u);
v___x_1326_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__1));
v___x_1327_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__0));
v___x_1328_ = l_mkPanicMessageWithDecl(v___x_1327_, v___x_1326_, v___x_1325_, v___x_1324_, v___x_1323_);
return v___x_1328_;
}
}
static lean_object* _init_l_Lean_IR_ToIR_lowerCode___closed__12(void){
_start:
{
lean_object* v___x_1329_; lean_object* v___x_1330_; lean_object* v___x_1331_; lean_object* v___x_1332_; lean_object* v___x_1333_; lean_object* v___x_1334_; 
v___x_1329_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__4));
v___x_1330_ = lean_unsigned_to_nat(41u);
v___x_1331_ = lean_unsigned_to_nat(131u);
v___x_1332_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__1));
v___x_1333_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__0));
v___x_1334_ = l_mkPanicMessageWithDecl(v___x_1333_, v___x_1332_, v___x_1331_, v___x_1330_, v___x_1329_);
return v___x_1334_;
}
}
static lean_object* _init_l_Lean_IR_ToIR_lowerCode___closed__13(void){
_start:
{
lean_object* v___x_1335_; lean_object* v___x_1336_; lean_object* v___x_1337_; lean_object* v___x_1338_; lean_object* v___x_1339_; lean_object* v___x_1340_; 
v___x_1335_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__4));
v___x_1336_ = lean_unsigned_to_nat(41u);
v___x_1337_ = lean_unsigned_to_nat(134u);
v___x_1338_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__1));
v___x_1339_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__0));
v___x_1340_ = l_mkPanicMessageWithDecl(v___x_1339_, v___x_1338_, v___x_1337_, v___x_1336_, v___x_1335_);
return v___x_1340_;
}
}
static lean_object* _init_l_Lean_IR_ToIR_lowerCode___closed__14(void){
_start:
{
lean_object* v___x_1341_; lean_object* v___x_1342_; lean_object* v___x_1343_; lean_object* v___x_1344_; lean_object* v___x_1345_; lean_object* v___x_1346_; 
v___x_1341_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__4));
v___x_1342_ = lean_unsigned_to_nat(41u);
v___x_1343_ = lean_unsigned_to_nat(137u);
v___x_1344_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__1));
v___x_1345_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__0));
v___x_1346_ = l_mkPanicMessageWithDecl(v___x_1345_, v___x_1344_, v___x_1343_, v___x_1342_, v___x_1341_);
return v___x_1346_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerCode(lean_object* v_c_1347_, lean_object* v_a_1348_, lean_object* v_a_1349_, lean_object* v_a_1350_){
_start:
{
switch(lean_ptr_tag(v_c_1347_))
{
case 0:
{
lean_object* v_decl_1352_; lean_object* v_k_1353_; lean_object* v___x_1354_; 
v_decl_1352_ = lean_ctor_get(v_c_1347_, 0);
lean_inc_ref(v_decl_1352_);
v_k_1353_ = lean_ctor_get(v_c_1347_, 1);
lean_inc_ref(v_k_1353_);
lean_dec_ref_known(v_c_1347_, 2);
v___x_1354_ = l_Lean_IR_ToIR_lowerLet(v_decl_1352_, v_k_1353_, v_a_1348_, v_a_1349_, v_a_1350_);
return v___x_1354_;
}
case 1:
{
lean_object* v___x_1355_; lean_object* v___x_1356_; 
lean_dec_ref_known(v_c_1347_, 2);
v___x_1355_ = lean_obj_once(&l_Lean_IR_ToIR_lowerCode___closed__3, &l_Lean_IR_ToIR_lowerCode___closed__3_once, _init_l_Lean_IR_ToIR_lowerCode___closed__3);
v___x_1356_ = l_panic___at___00Lean_IR_ToIR_lowerCode_spec__1(v___x_1355_, v_a_1348_, v_a_1349_, v_a_1350_);
return v___x_1356_;
}
case 2:
{
lean_object* v_decl_1357_; lean_object* v_k_1358_; lean_object* v_fvarId_1359_; lean_object* v_params_1360_; lean_object* v_value_1361_; lean_object* v___x_1362_; 
v_decl_1357_ = lean_ctor_get(v_c_1347_, 0);
lean_inc_ref(v_decl_1357_);
v_k_1358_ = lean_ctor_get(v_c_1347_, 1);
lean_inc_ref(v_k_1358_);
lean_dec_ref_known(v_c_1347_, 2);
v_fvarId_1359_ = lean_ctor_get(v_decl_1357_, 0);
lean_inc(v_fvarId_1359_);
v_params_1360_ = lean_ctor_get(v_decl_1357_, 2);
lean_inc_ref(v_params_1360_);
v_value_1361_ = lean_ctor_get(v_decl_1357_, 4);
lean_inc_ref(v_value_1361_);
lean_dec_ref(v_decl_1357_);
v___x_1362_ = l_Lean_IR_ToIR_bindJoinPoint___redArg(v_fvarId_1359_, v_a_1348_);
if (lean_ptr_tag(v___x_1362_) == 0)
{
lean_object* v_a_1363_; size_t v_sz_1364_; size_t v___x_1365_; lean_object* v___x_1366_; 
v_a_1363_ = lean_ctor_get(v___x_1362_, 0);
lean_inc(v_a_1363_);
lean_dec_ref_known(v___x_1362_, 1);
v_sz_1364_ = lean_array_size(v_params_1360_);
v___x_1365_ = ((size_t)0ULL);
v___x_1366_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__2___redArg(v_sz_1364_, v___x_1365_, v_params_1360_, v_a_1348_);
if (lean_ptr_tag(v___x_1366_) == 0)
{
lean_object* v_a_1367_; lean_object* v___x_1368_; 
v_a_1367_ = lean_ctor_get(v___x_1366_, 0);
lean_inc(v_a_1367_);
lean_dec_ref_known(v___x_1366_, 1);
v___x_1368_ = l_Lean_IR_ToIR_lowerCode(v_value_1361_, v_a_1348_, v_a_1349_, v_a_1350_);
if (lean_ptr_tag(v___x_1368_) == 0)
{
lean_object* v_a_1369_; lean_object* v___x_1370_; 
v_a_1369_ = lean_ctor_get(v___x_1368_, 0);
lean_inc(v_a_1369_);
lean_dec_ref_known(v___x_1368_, 1);
v___x_1370_ = l_Lean_IR_ToIR_lowerCode(v_k_1358_, v_a_1348_, v_a_1349_, v_a_1350_);
if (lean_ptr_tag(v___x_1370_) == 0)
{
lean_object* v_a_1371_; lean_object* v___x_1373_; uint8_t v_isShared_1374_; uint8_t v_isSharedCheck_1379_; 
v_a_1371_ = lean_ctor_get(v___x_1370_, 0);
v_isSharedCheck_1379_ = !lean_is_exclusive(v___x_1370_);
if (v_isSharedCheck_1379_ == 0)
{
v___x_1373_ = v___x_1370_;
v_isShared_1374_ = v_isSharedCheck_1379_;
goto v_resetjp_1372_;
}
else
{
lean_inc(v_a_1371_);
lean_dec(v___x_1370_);
v___x_1373_ = lean_box(0);
v_isShared_1374_ = v_isSharedCheck_1379_;
goto v_resetjp_1372_;
}
v_resetjp_1372_:
{
lean_object* v___x_1375_; lean_object* v___x_1377_; 
v___x_1375_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_1375_, 0, v_a_1363_);
lean_ctor_set(v___x_1375_, 1, v_a_1367_);
lean_ctor_set(v___x_1375_, 2, v_a_1369_);
lean_ctor_set(v___x_1375_, 3, v_a_1371_);
if (v_isShared_1374_ == 0)
{
lean_ctor_set(v___x_1373_, 0, v___x_1375_);
v___x_1377_ = v___x_1373_;
goto v_reusejp_1376_;
}
else
{
lean_object* v_reuseFailAlloc_1378_; 
v_reuseFailAlloc_1378_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1378_, 0, v___x_1375_);
v___x_1377_ = v_reuseFailAlloc_1378_;
goto v_reusejp_1376_;
}
v_reusejp_1376_:
{
return v___x_1377_;
}
}
}
else
{
lean_dec(v_a_1369_);
lean_dec(v_a_1367_);
lean_dec(v_a_1363_);
return v___x_1370_;
}
}
else
{
lean_dec(v_a_1367_);
lean_dec(v_a_1363_);
lean_dec_ref(v_k_1358_);
return v___x_1368_;
}
}
else
{
lean_object* v_a_1380_; lean_object* v___x_1382_; uint8_t v_isShared_1383_; uint8_t v_isSharedCheck_1387_; 
lean_dec(v_a_1363_);
lean_dec_ref(v_value_1361_);
lean_dec_ref(v_k_1358_);
v_a_1380_ = lean_ctor_get(v___x_1366_, 0);
v_isSharedCheck_1387_ = !lean_is_exclusive(v___x_1366_);
if (v_isSharedCheck_1387_ == 0)
{
v___x_1382_ = v___x_1366_;
v_isShared_1383_ = v_isSharedCheck_1387_;
goto v_resetjp_1381_;
}
else
{
lean_inc(v_a_1380_);
lean_dec(v___x_1366_);
v___x_1382_ = lean_box(0);
v_isShared_1383_ = v_isSharedCheck_1387_;
goto v_resetjp_1381_;
}
v_resetjp_1381_:
{
lean_object* v___x_1385_; 
if (v_isShared_1383_ == 0)
{
v___x_1385_ = v___x_1382_;
goto v_reusejp_1384_;
}
else
{
lean_object* v_reuseFailAlloc_1386_; 
v_reuseFailAlloc_1386_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1386_, 0, v_a_1380_);
v___x_1385_ = v_reuseFailAlloc_1386_;
goto v_reusejp_1384_;
}
v_reusejp_1384_:
{
return v___x_1385_;
}
}
}
}
else
{
lean_object* v_a_1388_; lean_object* v___x_1390_; uint8_t v_isShared_1391_; uint8_t v_isSharedCheck_1395_; 
lean_dec_ref(v_value_1361_);
lean_dec_ref(v_params_1360_);
lean_dec_ref(v_k_1358_);
v_a_1388_ = lean_ctor_get(v___x_1362_, 0);
v_isSharedCheck_1395_ = !lean_is_exclusive(v___x_1362_);
if (v_isSharedCheck_1395_ == 0)
{
v___x_1390_ = v___x_1362_;
v_isShared_1391_ = v_isSharedCheck_1395_;
goto v_resetjp_1389_;
}
else
{
lean_inc(v_a_1388_);
lean_dec(v___x_1362_);
v___x_1390_ = lean_box(0);
v_isShared_1391_ = v_isSharedCheck_1395_;
goto v_resetjp_1389_;
}
v_resetjp_1389_:
{
lean_object* v___x_1393_; 
if (v_isShared_1391_ == 0)
{
v___x_1393_ = v___x_1390_;
goto v_reusejp_1392_;
}
else
{
lean_object* v_reuseFailAlloc_1394_; 
v_reuseFailAlloc_1394_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1394_, 0, v_a_1388_);
v___x_1393_ = v_reuseFailAlloc_1394_;
goto v_reusejp_1392_;
}
v_reusejp_1392_:
{
return v___x_1393_;
}
}
}
}
case 3:
{
lean_object* v_fvarId_1396_; lean_object* v_args_1397_; lean_object* v___x_1399_; uint8_t v_isShared_1400_; uint8_t v_isSharedCheck_1433_; 
v_fvarId_1396_ = lean_ctor_get(v_c_1347_, 0);
v_args_1397_ = lean_ctor_get(v_c_1347_, 1);
v_isSharedCheck_1433_ = !lean_is_exclusive(v_c_1347_);
if (v_isSharedCheck_1433_ == 0)
{
v___x_1399_ = v_c_1347_;
v_isShared_1400_ = v_isSharedCheck_1433_;
goto v_resetjp_1398_;
}
else
{
lean_inc(v_args_1397_);
lean_inc(v_fvarId_1396_);
lean_dec(v_c_1347_);
v___x_1399_ = lean_box(0);
v_isShared_1400_ = v_isSharedCheck_1433_;
goto v_resetjp_1398_;
}
v_resetjp_1398_:
{
lean_object* v___x_1401_; 
v___x_1401_ = l_Lean_IR_ToIR_getJoinPointValue___redArg(v_fvarId_1396_, v_a_1348_);
lean_dec(v_fvarId_1396_);
if (lean_ptr_tag(v___x_1401_) == 0)
{
lean_object* v_a_1402_; size_t v_sz_1403_; size_t v___x_1404_; lean_object* v___x_1405_; 
v_a_1402_ = lean_ctor_get(v___x_1401_, 0);
lean_inc(v_a_1402_);
lean_dec_ref_known(v___x_1401_, 1);
v_sz_1403_ = lean_array_size(v_args_1397_);
v___x_1404_ = ((size_t)0ULL);
v___x_1405_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__3___redArg(v_sz_1403_, v___x_1404_, v_args_1397_, v_a_1348_);
if (lean_ptr_tag(v___x_1405_) == 0)
{
lean_object* v_a_1406_; lean_object* v___x_1408_; uint8_t v_isShared_1409_; uint8_t v_isSharedCheck_1416_; 
v_a_1406_ = lean_ctor_get(v___x_1405_, 0);
v_isSharedCheck_1416_ = !lean_is_exclusive(v___x_1405_);
if (v_isSharedCheck_1416_ == 0)
{
v___x_1408_ = v___x_1405_;
v_isShared_1409_ = v_isSharedCheck_1416_;
goto v_resetjp_1407_;
}
else
{
lean_inc(v_a_1406_);
lean_dec(v___x_1405_);
v___x_1408_ = lean_box(0);
v_isShared_1409_ = v_isSharedCheck_1416_;
goto v_resetjp_1407_;
}
v_resetjp_1407_:
{
lean_object* v___x_1411_; 
if (v_isShared_1400_ == 0)
{
lean_ctor_set_tag(v___x_1399_, 11);
lean_ctor_set(v___x_1399_, 1, v_a_1406_);
lean_ctor_set(v___x_1399_, 0, v_a_1402_);
v___x_1411_ = v___x_1399_;
goto v_reusejp_1410_;
}
else
{
lean_object* v_reuseFailAlloc_1415_; 
v_reuseFailAlloc_1415_ = lean_alloc_ctor(11, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1415_, 0, v_a_1402_);
lean_ctor_set(v_reuseFailAlloc_1415_, 1, v_a_1406_);
v___x_1411_ = v_reuseFailAlloc_1415_;
goto v_reusejp_1410_;
}
v_reusejp_1410_:
{
lean_object* v___x_1413_; 
if (v_isShared_1409_ == 0)
{
lean_ctor_set(v___x_1408_, 0, v___x_1411_);
v___x_1413_ = v___x_1408_;
goto v_reusejp_1412_;
}
else
{
lean_object* v_reuseFailAlloc_1414_; 
v_reuseFailAlloc_1414_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1414_, 0, v___x_1411_);
v___x_1413_ = v_reuseFailAlloc_1414_;
goto v_reusejp_1412_;
}
v_reusejp_1412_:
{
return v___x_1413_;
}
}
}
}
else
{
lean_object* v_a_1417_; lean_object* v___x_1419_; uint8_t v_isShared_1420_; uint8_t v_isSharedCheck_1424_; 
lean_dec(v_a_1402_);
lean_del_object(v___x_1399_);
v_a_1417_ = lean_ctor_get(v___x_1405_, 0);
v_isSharedCheck_1424_ = !lean_is_exclusive(v___x_1405_);
if (v_isSharedCheck_1424_ == 0)
{
v___x_1419_ = v___x_1405_;
v_isShared_1420_ = v_isSharedCheck_1424_;
goto v_resetjp_1418_;
}
else
{
lean_inc(v_a_1417_);
lean_dec(v___x_1405_);
v___x_1419_ = lean_box(0);
v_isShared_1420_ = v_isSharedCheck_1424_;
goto v_resetjp_1418_;
}
v_resetjp_1418_:
{
lean_object* v___x_1422_; 
if (v_isShared_1420_ == 0)
{
v___x_1422_ = v___x_1419_;
goto v_reusejp_1421_;
}
else
{
lean_object* v_reuseFailAlloc_1423_; 
v_reuseFailAlloc_1423_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1423_, 0, v_a_1417_);
v___x_1422_ = v_reuseFailAlloc_1423_;
goto v_reusejp_1421_;
}
v_reusejp_1421_:
{
return v___x_1422_;
}
}
}
}
else
{
lean_object* v_a_1425_; lean_object* v___x_1427_; uint8_t v_isShared_1428_; uint8_t v_isSharedCheck_1432_; 
lean_del_object(v___x_1399_);
lean_dec_ref(v_args_1397_);
v_a_1425_ = lean_ctor_get(v___x_1401_, 0);
v_isSharedCheck_1432_ = !lean_is_exclusive(v___x_1401_);
if (v_isSharedCheck_1432_ == 0)
{
v___x_1427_ = v___x_1401_;
v_isShared_1428_ = v_isSharedCheck_1432_;
goto v_resetjp_1426_;
}
else
{
lean_inc(v_a_1425_);
lean_dec(v___x_1401_);
v___x_1427_ = lean_box(0);
v_isShared_1428_ = v_isSharedCheck_1432_;
goto v_resetjp_1426_;
}
v_resetjp_1426_:
{
lean_object* v___x_1430_; 
if (v_isShared_1428_ == 0)
{
v___x_1430_ = v___x_1427_;
goto v_reusejp_1429_;
}
else
{
lean_object* v_reuseFailAlloc_1431_; 
v_reuseFailAlloc_1431_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1431_, 0, v_a_1425_);
v___x_1430_ = v_reuseFailAlloc_1431_;
goto v_reusejp_1429_;
}
v_reusejp_1429_:
{
return v___x_1430_;
}
}
}
}
}
case 4:
{
lean_object* v_cases_1434_; lean_object* v_typeName_1435_; lean_object* v_discr_1436_; lean_object* v_alts_1437_; lean_object* v___x_1439_; uint8_t v_isShared_1440_; uint8_t v_isSharedCheck_1477_; 
v_cases_1434_ = lean_ctor_get(v_c_1347_, 0);
lean_inc_ref(v_cases_1434_);
lean_dec_ref_known(v_c_1347_, 1);
v_typeName_1435_ = lean_ctor_get(v_cases_1434_, 0);
v_discr_1436_ = lean_ctor_get(v_cases_1434_, 2);
v_alts_1437_ = lean_ctor_get(v_cases_1434_, 3);
v_isSharedCheck_1477_ = !lean_is_exclusive(v_cases_1434_);
if (v_isSharedCheck_1477_ == 0)
{
lean_object* v_unused_1478_; 
v_unused_1478_ = lean_ctor_get(v_cases_1434_, 1);
lean_dec(v_unused_1478_);
v___x_1439_ = v_cases_1434_;
v_isShared_1440_ = v_isSharedCheck_1477_;
goto v_resetjp_1438_;
}
else
{
lean_inc(v_alts_1437_);
lean_inc(v_discr_1436_);
lean_inc(v_typeName_1435_);
lean_dec(v_cases_1434_);
v___x_1439_ = lean_box(0);
v_isShared_1440_ = v_isSharedCheck_1477_;
goto v_resetjp_1438_;
}
v_resetjp_1438_:
{
lean_object* v___x_1441_; 
v___x_1441_ = l_Lean_IR_ToIR_getFVarValue___redArg(v_discr_1436_, v_a_1348_);
lean_dec(v_discr_1436_);
if (lean_ptr_tag(v___x_1441_) == 0)
{
lean_object* v_a_1442_; 
v_a_1442_ = lean_ctor_get(v___x_1441_, 0);
lean_inc(v_a_1442_);
lean_dec_ref_known(v___x_1441_, 1);
if (lean_obj_tag(v_a_1442_) == 0)
{
lean_object* v_id_1443_; size_t v_sz_1444_; size_t v___x_1445_; lean_object* v___x_1446_; 
v_id_1443_ = lean_ctor_get(v_a_1442_, 0);
lean_inc(v_id_1443_);
lean_dec_ref_known(v_a_1442_, 1);
v_sz_1444_ = lean_array_size(v_alts_1437_);
v___x_1445_ = ((size_t)0ULL);
v___x_1446_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__4(v_sz_1444_, v___x_1445_, v_alts_1437_, v_a_1348_, v_a_1349_, v_a_1350_);
if (lean_ptr_tag(v___x_1446_) == 0)
{
lean_object* v_a_1447_; lean_object* v___x_1449_; uint8_t v_isShared_1450_; uint8_t v_isSharedCheck_1458_; 
v_a_1447_ = lean_ctor_get(v___x_1446_, 0);
v_isSharedCheck_1458_ = !lean_is_exclusive(v___x_1446_);
if (v_isSharedCheck_1458_ == 0)
{
v___x_1449_ = v___x_1446_;
v_isShared_1450_ = v_isSharedCheck_1458_;
goto v_resetjp_1448_;
}
else
{
lean_inc(v_a_1447_);
lean_dec(v___x_1446_);
v___x_1449_ = lean_box(0);
v_isShared_1450_ = v_isSharedCheck_1458_;
goto v_resetjp_1448_;
}
v_resetjp_1448_:
{
lean_object* v___x_1451_; lean_object* v___x_1453_; 
v___x_1451_ = l_Lean_IR_nameToIRType(v_typeName_1435_);
if (v_isShared_1440_ == 0)
{
lean_ctor_set_tag(v___x_1439_, 9);
lean_ctor_set(v___x_1439_, 3, v_a_1447_);
lean_ctor_set(v___x_1439_, 2, v___x_1451_);
lean_ctor_set(v___x_1439_, 1, v_id_1443_);
v___x_1453_ = v___x_1439_;
goto v_reusejp_1452_;
}
else
{
lean_object* v_reuseFailAlloc_1457_; 
v_reuseFailAlloc_1457_ = lean_alloc_ctor(9, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1457_, 0, v_typeName_1435_);
lean_ctor_set(v_reuseFailAlloc_1457_, 1, v_id_1443_);
lean_ctor_set(v_reuseFailAlloc_1457_, 2, v___x_1451_);
lean_ctor_set(v_reuseFailAlloc_1457_, 3, v_a_1447_);
v___x_1453_ = v_reuseFailAlloc_1457_;
goto v_reusejp_1452_;
}
v_reusejp_1452_:
{
lean_object* v___x_1455_; 
if (v_isShared_1450_ == 0)
{
lean_ctor_set(v___x_1449_, 0, v___x_1453_);
v___x_1455_ = v___x_1449_;
goto v_reusejp_1454_;
}
else
{
lean_object* v_reuseFailAlloc_1456_; 
v_reuseFailAlloc_1456_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1456_, 0, v___x_1453_);
v___x_1455_ = v_reuseFailAlloc_1456_;
goto v_reusejp_1454_;
}
v_reusejp_1454_:
{
return v___x_1455_;
}
}
}
}
else
{
lean_object* v_a_1459_; lean_object* v___x_1461_; uint8_t v_isShared_1462_; uint8_t v_isSharedCheck_1466_; 
lean_dec(v_id_1443_);
lean_del_object(v___x_1439_);
lean_dec(v_typeName_1435_);
v_a_1459_ = lean_ctor_get(v___x_1446_, 0);
v_isSharedCheck_1466_ = !lean_is_exclusive(v___x_1446_);
if (v_isSharedCheck_1466_ == 0)
{
v___x_1461_ = v___x_1446_;
v_isShared_1462_ = v_isSharedCheck_1466_;
goto v_resetjp_1460_;
}
else
{
lean_inc(v_a_1459_);
lean_dec(v___x_1446_);
v___x_1461_ = lean_box(0);
v_isShared_1462_ = v_isSharedCheck_1466_;
goto v_resetjp_1460_;
}
v_resetjp_1460_:
{
lean_object* v___x_1464_; 
if (v_isShared_1462_ == 0)
{
v___x_1464_ = v___x_1461_;
goto v_reusejp_1463_;
}
else
{
lean_object* v_reuseFailAlloc_1465_; 
v_reuseFailAlloc_1465_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1465_, 0, v_a_1459_);
v___x_1464_ = v_reuseFailAlloc_1465_;
goto v_reusejp_1463_;
}
v_reusejp_1463_:
{
return v___x_1464_;
}
}
}
}
else
{
lean_object* v___x_1467_; lean_object* v___x_1468_; 
lean_dec(v_a_1442_);
lean_del_object(v___x_1439_);
lean_dec_ref(v_alts_1437_);
lean_dec(v_typeName_1435_);
v___x_1467_ = lean_obj_once(&l_Lean_IR_ToIR_lowerCode___closed__5, &l_Lean_IR_ToIR_lowerCode___closed__5_once, _init_l_Lean_IR_ToIR_lowerCode___closed__5);
v___x_1468_ = l_panic___at___00Lean_IR_ToIR_lowerCode_spec__1(v___x_1467_, v_a_1348_, v_a_1349_, v_a_1350_);
return v___x_1468_;
}
}
else
{
lean_object* v_a_1469_; lean_object* v___x_1471_; uint8_t v_isShared_1472_; uint8_t v_isSharedCheck_1476_; 
lean_del_object(v___x_1439_);
lean_dec_ref(v_alts_1437_);
lean_dec(v_typeName_1435_);
v_a_1469_ = lean_ctor_get(v___x_1441_, 0);
v_isSharedCheck_1476_ = !lean_is_exclusive(v___x_1441_);
if (v_isSharedCheck_1476_ == 0)
{
v___x_1471_ = v___x_1441_;
v_isShared_1472_ = v_isSharedCheck_1476_;
goto v_resetjp_1470_;
}
else
{
lean_inc(v_a_1469_);
lean_dec(v___x_1441_);
v___x_1471_ = lean_box(0);
v_isShared_1472_ = v_isSharedCheck_1476_;
goto v_resetjp_1470_;
}
v_resetjp_1470_:
{
lean_object* v___x_1474_; 
if (v_isShared_1472_ == 0)
{
v___x_1474_ = v___x_1471_;
goto v_reusejp_1473_;
}
else
{
lean_object* v_reuseFailAlloc_1475_; 
v_reuseFailAlloc_1475_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1475_, 0, v_a_1469_);
v___x_1474_ = v_reuseFailAlloc_1475_;
goto v_reusejp_1473_;
}
v_reusejp_1473_:
{
return v___x_1474_;
}
}
}
}
}
case 5:
{
lean_object* v_fvarId_1479_; lean_object* v___x_1481_; uint8_t v_isShared_1482_; uint8_t v_isSharedCheck_1503_; 
v_fvarId_1479_ = lean_ctor_get(v_c_1347_, 0);
v_isSharedCheck_1503_ = !lean_is_exclusive(v_c_1347_);
if (v_isSharedCheck_1503_ == 0)
{
v___x_1481_ = v_c_1347_;
v_isShared_1482_ = v_isSharedCheck_1503_;
goto v_resetjp_1480_;
}
else
{
lean_inc(v_fvarId_1479_);
lean_dec(v_c_1347_);
v___x_1481_ = lean_box(0);
v_isShared_1482_ = v_isSharedCheck_1503_;
goto v_resetjp_1480_;
}
v_resetjp_1480_:
{
lean_object* v___x_1483_; 
v___x_1483_ = l_Lean_IR_ToIR_getFVarValue___redArg(v_fvarId_1479_, v_a_1348_);
lean_dec(v_fvarId_1479_);
if (lean_ptr_tag(v___x_1483_) == 0)
{
lean_object* v_a_1484_; lean_object* v___x_1486_; uint8_t v_isShared_1487_; uint8_t v_isSharedCheck_1494_; 
v_a_1484_ = lean_ctor_get(v___x_1483_, 0);
v_isSharedCheck_1494_ = !lean_is_exclusive(v___x_1483_);
if (v_isSharedCheck_1494_ == 0)
{
v___x_1486_ = v___x_1483_;
v_isShared_1487_ = v_isSharedCheck_1494_;
goto v_resetjp_1485_;
}
else
{
lean_inc(v_a_1484_);
lean_dec(v___x_1483_);
v___x_1486_ = lean_box(0);
v_isShared_1487_ = v_isSharedCheck_1494_;
goto v_resetjp_1485_;
}
v_resetjp_1485_:
{
lean_object* v___x_1489_; 
if (v_isShared_1482_ == 0)
{
lean_ctor_set_tag(v___x_1481_, 10);
lean_ctor_set(v___x_1481_, 0, v_a_1484_);
v___x_1489_ = v___x_1481_;
goto v_reusejp_1488_;
}
else
{
lean_object* v_reuseFailAlloc_1493_; 
v_reuseFailAlloc_1493_ = lean_alloc_ctor(10, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1493_, 0, v_a_1484_);
v___x_1489_ = v_reuseFailAlloc_1493_;
goto v_reusejp_1488_;
}
v_reusejp_1488_:
{
lean_object* v___x_1491_; 
if (v_isShared_1487_ == 0)
{
lean_ctor_set(v___x_1486_, 0, v___x_1489_);
v___x_1491_ = v___x_1486_;
goto v_reusejp_1490_;
}
else
{
lean_object* v_reuseFailAlloc_1492_; 
v_reuseFailAlloc_1492_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1492_, 0, v___x_1489_);
v___x_1491_ = v_reuseFailAlloc_1492_;
goto v_reusejp_1490_;
}
v_reusejp_1490_:
{
return v___x_1491_;
}
}
}
}
else
{
lean_object* v_a_1495_; lean_object* v___x_1497_; uint8_t v_isShared_1498_; uint8_t v_isSharedCheck_1502_; 
lean_del_object(v___x_1481_);
v_a_1495_ = lean_ctor_get(v___x_1483_, 0);
v_isSharedCheck_1502_ = !lean_is_exclusive(v___x_1483_);
if (v_isSharedCheck_1502_ == 0)
{
v___x_1497_ = v___x_1483_;
v_isShared_1498_ = v_isSharedCheck_1502_;
goto v_resetjp_1496_;
}
else
{
lean_inc(v_a_1495_);
lean_dec(v___x_1483_);
v___x_1497_ = lean_box(0);
v_isShared_1498_ = v_isSharedCheck_1502_;
goto v_resetjp_1496_;
}
v_resetjp_1496_:
{
lean_object* v___x_1500_; 
if (v_isShared_1498_ == 0)
{
v___x_1500_ = v___x_1497_;
goto v_reusejp_1499_;
}
else
{
lean_object* v_reuseFailAlloc_1501_; 
v_reuseFailAlloc_1501_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1501_, 0, v_a_1495_);
v___x_1500_ = v_reuseFailAlloc_1501_;
goto v_reusejp_1499_;
}
v_reusejp_1499_:
{
return v___x_1500_;
}
}
}
}
}
case 6:
{
lean_object* v___x_1505_; uint8_t v_isShared_1506_; uint8_t v_isSharedCheck_1511_; 
v_isSharedCheck_1511_ = !lean_is_exclusive(v_c_1347_);
if (v_isSharedCheck_1511_ == 0)
{
lean_object* v_unused_1512_; 
v_unused_1512_ = lean_ctor_get(v_c_1347_, 0);
lean_dec(v_unused_1512_);
v___x_1505_ = v_c_1347_;
v_isShared_1506_ = v_isSharedCheck_1511_;
goto v_resetjp_1504_;
}
else
{
lean_dec(v_c_1347_);
v___x_1505_ = lean_box(0);
v_isShared_1506_ = v_isSharedCheck_1511_;
goto v_resetjp_1504_;
}
v_resetjp_1504_:
{
lean_object* v___x_1507_; lean_object* v___x_1509_; 
v___x_1507_ = lean_box(12);
if (v_isShared_1506_ == 0)
{
lean_ctor_set_tag(v___x_1505_, 0);
lean_ctor_set(v___x_1505_, 0, v___x_1507_);
v___x_1509_ = v___x_1505_;
goto v_reusejp_1508_;
}
else
{
lean_object* v_reuseFailAlloc_1510_; 
v_reuseFailAlloc_1510_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1510_, 0, v___x_1507_);
v___x_1509_ = v_reuseFailAlloc_1510_;
goto v_reusejp_1508_;
}
v_reusejp_1508_:
{
return v___x_1509_;
}
}
}
case 7:
{
lean_object* v_fvarId_1513_; lean_object* v_i_1514_; lean_object* v_y_1515_; lean_object* v_k_1516_; lean_object* v___x_1518_; uint8_t v_isShared_1519_; uint8_t v_isSharedCheck_1555_; 
v_fvarId_1513_ = lean_ctor_get(v_c_1347_, 0);
v_i_1514_ = lean_ctor_get(v_c_1347_, 1);
v_y_1515_ = lean_ctor_get(v_c_1347_, 2);
v_k_1516_ = lean_ctor_get(v_c_1347_, 3);
v_isSharedCheck_1555_ = !lean_is_exclusive(v_c_1347_);
if (v_isSharedCheck_1555_ == 0)
{
v___x_1518_ = v_c_1347_;
v_isShared_1519_ = v_isSharedCheck_1555_;
goto v_resetjp_1517_;
}
else
{
lean_inc(v_k_1516_);
lean_inc(v_y_1515_);
lean_inc(v_i_1514_);
lean_inc(v_fvarId_1513_);
lean_dec(v_c_1347_);
v___x_1518_ = lean_box(0);
v_isShared_1519_ = v_isSharedCheck_1555_;
goto v_resetjp_1517_;
}
v_resetjp_1517_:
{
lean_object* v___x_1520_; 
v___x_1520_ = l_Lean_IR_ToIR_lowerArg___redArg(v_y_1515_, v_a_1348_);
lean_dec(v_y_1515_);
if (lean_ptr_tag(v___x_1520_) == 0)
{
lean_object* v_a_1521_; lean_object* v___x_1522_; 
v_a_1521_ = lean_ctor_get(v___x_1520_, 0);
lean_inc(v_a_1521_);
lean_dec_ref_known(v___x_1520_, 1);
v___x_1522_ = l_Lean_IR_ToIR_getFVarValue___redArg(v_fvarId_1513_, v_a_1348_);
lean_dec(v_fvarId_1513_);
if (lean_ptr_tag(v___x_1522_) == 0)
{
lean_object* v_a_1523_; 
v_a_1523_ = lean_ctor_get(v___x_1522_, 0);
lean_inc(v_a_1523_);
lean_dec_ref_known(v___x_1522_, 1);
if (lean_obj_tag(v_a_1523_) == 0)
{
lean_object* v_id_1524_; lean_object* v___x_1525_; 
v_id_1524_ = lean_ctor_get(v_a_1523_, 0);
lean_inc(v_id_1524_);
lean_dec_ref_known(v_a_1523_, 1);
v___x_1525_ = l_Lean_IR_ToIR_lowerCode(v_k_1516_, v_a_1348_, v_a_1349_, v_a_1350_);
if (lean_ptr_tag(v___x_1525_) == 0)
{
lean_object* v_a_1526_; lean_object* v___x_1528_; uint8_t v_isShared_1529_; uint8_t v_isSharedCheck_1536_; 
v_a_1526_ = lean_ctor_get(v___x_1525_, 0);
v_isSharedCheck_1536_ = !lean_is_exclusive(v___x_1525_);
if (v_isSharedCheck_1536_ == 0)
{
v___x_1528_ = v___x_1525_;
v_isShared_1529_ = v_isSharedCheck_1536_;
goto v_resetjp_1527_;
}
else
{
lean_inc(v_a_1526_);
lean_dec(v___x_1525_);
v___x_1528_ = lean_box(0);
v_isShared_1529_ = v_isSharedCheck_1536_;
goto v_resetjp_1527_;
}
v_resetjp_1527_:
{
lean_object* v___x_1531_; 
if (v_isShared_1519_ == 0)
{
lean_ctor_set_tag(v___x_1518_, 2);
lean_ctor_set(v___x_1518_, 3, v_a_1526_);
lean_ctor_set(v___x_1518_, 2, v_a_1521_);
lean_ctor_set(v___x_1518_, 0, v_id_1524_);
v___x_1531_ = v___x_1518_;
goto v_reusejp_1530_;
}
else
{
lean_object* v_reuseFailAlloc_1535_; 
v_reuseFailAlloc_1535_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1535_, 0, v_id_1524_);
lean_ctor_set(v_reuseFailAlloc_1535_, 1, v_i_1514_);
lean_ctor_set(v_reuseFailAlloc_1535_, 2, v_a_1521_);
lean_ctor_set(v_reuseFailAlloc_1535_, 3, v_a_1526_);
v___x_1531_ = v_reuseFailAlloc_1535_;
goto v_reusejp_1530_;
}
v_reusejp_1530_:
{
lean_object* v___x_1533_; 
if (v_isShared_1529_ == 0)
{
lean_ctor_set(v___x_1528_, 0, v___x_1531_);
v___x_1533_ = v___x_1528_;
goto v_reusejp_1532_;
}
else
{
lean_object* v_reuseFailAlloc_1534_; 
v_reuseFailAlloc_1534_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1534_, 0, v___x_1531_);
v___x_1533_ = v_reuseFailAlloc_1534_;
goto v_reusejp_1532_;
}
v_reusejp_1532_:
{
return v___x_1533_;
}
}
}
}
else
{
lean_dec(v_id_1524_);
lean_dec(v_a_1521_);
lean_del_object(v___x_1518_);
lean_dec(v_i_1514_);
return v___x_1525_;
}
}
else
{
lean_object* v___x_1537_; lean_object* v___x_1538_; 
lean_dec(v_a_1523_);
lean_dec(v_a_1521_);
lean_del_object(v___x_1518_);
lean_dec_ref(v_k_1516_);
lean_dec(v_i_1514_);
v___x_1537_ = lean_obj_once(&l_Lean_IR_ToIR_lowerCode___closed__6, &l_Lean_IR_ToIR_lowerCode___closed__6_once, _init_l_Lean_IR_ToIR_lowerCode___closed__6);
v___x_1538_ = l_panic___at___00Lean_IR_ToIR_lowerCode_spec__1(v___x_1537_, v_a_1348_, v_a_1349_, v_a_1350_);
return v___x_1538_;
}
}
else
{
lean_object* v_a_1539_; lean_object* v___x_1541_; uint8_t v_isShared_1542_; uint8_t v_isSharedCheck_1546_; 
lean_dec(v_a_1521_);
lean_del_object(v___x_1518_);
lean_dec_ref(v_k_1516_);
lean_dec(v_i_1514_);
v_a_1539_ = lean_ctor_get(v___x_1522_, 0);
v_isSharedCheck_1546_ = !lean_is_exclusive(v___x_1522_);
if (v_isSharedCheck_1546_ == 0)
{
v___x_1541_ = v___x_1522_;
v_isShared_1542_ = v_isSharedCheck_1546_;
goto v_resetjp_1540_;
}
else
{
lean_inc(v_a_1539_);
lean_dec(v___x_1522_);
v___x_1541_ = lean_box(0);
v_isShared_1542_ = v_isSharedCheck_1546_;
goto v_resetjp_1540_;
}
v_resetjp_1540_:
{
lean_object* v___x_1544_; 
if (v_isShared_1542_ == 0)
{
v___x_1544_ = v___x_1541_;
goto v_reusejp_1543_;
}
else
{
lean_object* v_reuseFailAlloc_1545_; 
v_reuseFailAlloc_1545_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1545_, 0, v_a_1539_);
v___x_1544_ = v_reuseFailAlloc_1545_;
goto v_reusejp_1543_;
}
v_reusejp_1543_:
{
return v___x_1544_;
}
}
}
}
else
{
lean_object* v_a_1547_; lean_object* v___x_1549_; uint8_t v_isShared_1550_; uint8_t v_isSharedCheck_1554_; 
lean_del_object(v___x_1518_);
lean_dec_ref(v_k_1516_);
lean_dec(v_i_1514_);
lean_dec(v_fvarId_1513_);
v_a_1547_ = lean_ctor_get(v___x_1520_, 0);
v_isSharedCheck_1554_ = !lean_is_exclusive(v___x_1520_);
if (v_isSharedCheck_1554_ == 0)
{
v___x_1549_ = v___x_1520_;
v_isShared_1550_ = v_isSharedCheck_1554_;
goto v_resetjp_1548_;
}
else
{
lean_inc(v_a_1547_);
lean_dec(v___x_1520_);
v___x_1549_ = lean_box(0);
v_isShared_1550_ = v_isSharedCheck_1554_;
goto v_resetjp_1548_;
}
v_resetjp_1548_:
{
lean_object* v___x_1552_; 
if (v_isShared_1550_ == 0)
{
v___x_1552_ = v___x_1549_;
goto v_reusejp_1551_;
}
else
{
lean_object* v_reuseFailAlloc_1553_; 
v_reuseFailAlloc_1553_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1553_, 0, v_a_1547_);
v___x_1552_ = v_reuseFailAlloc_1553_;
goto v_reusejp_1551_;
}
v_reusejp_1551_:
{
return v___x_1552_;
}
}
}
}
}
case 8:
{
lean_object* v_fvarId_1556_; lean_object* v_i_1557_; lean_object* v_y_1558_; lean_object* v_k_1559_; lean_object* v___x_1561_; uint8_t v_isShared_1562_; uint8_t v_isSharedCheck_1601_; 
v_fvarId_1556_ = lean_ctor_get(v_c_1347_, 0);
v_i_1557_ = lean_ctor_get(v_c_1347_, 1);
v_y_1558_ = lean_ctor_get(v_c_1347_, 2);
v_k_1559_ = lean_ctor_get(v_c_1347_, 3);
v_isSharedCheck_1601_ = !lean_is_exclusive(v_c_1347_);
if (v_isSharedCheck_1601_ == 0)
{
v___x_1561_ = v_c_1347_;
v_isShared_1562_ = v_isSharedCheck_1601_;
goto v_resetjp_1560_;
}
else
{
lean_inc(v_k_1559_);
lean_inc(v_y_1558_);
lean_inc(v_i_1557_);
lean_inc(v_fvarId_1556_);
lean_dec(v_c_1347_);
v___x_1561_ = lean_box(0);
v_isShared_1562_ = v_isSharedCheck_1601_;
goto v_resetjp_1560_;
}
v_resetjp_1560_:
{
lean_object* v___x_1563_; 
v___x_1563_ = l_Lean_IR_ToIR_getFVarValue___redArg(v_y_1558_, v_a_1348_);
lean_dec(v_y_1558_);
if (lean_ptr_tag(v___x_1563_) == 0)
{
lean_object* v_a_1564_; 
v_a_1564_ = lean_ctor_get(v___x_1563_, 0);
lean_inc(v_a_1564_);
lean_dec_ref_known(v___x_1563_, 1);
if (lean_obj_tag(v_a_1564_) == 0)
{
lean_object* v_id_1565_; lean_object* v___x_1566_; 
v_id_1565_ = lean_ctor_get(v_a_1564_, 0);
lean_inc(v_id_1565_);
lean_dec_ref_known(v_a_1564_, 1);
v___x_1566_ = l_Lean_IR_ToIR_getFVarValue___redArg(v_fvarId_1556_, v_a_1348_);
lean_dec(v_fvarId_1556_);
if (lean_ptr_tag(v___x_1566_) == 0)
{
lean_object* v_a_1567_; 
v_a_1567_ = lean_ctor_get(v___x_1566_, 0);
lean_inc(v_a_1567_);
lean_dec_ref_known(v___x_1566_, 1);
if (lean_obj_tag(v_a_1567_) == 0)
{
lean_object* v_id_1568_; lean_object* v___x_1569_; 
v_id_1568_ = lean_ctor_get(v_a_1567_, 0);
lean_inc(v_id_1568_);
lean_dec_ref_known(v_a_1567_, 1);
v___x_1569_ = l_Lean_IR_ToIR_lowerCode(v_k_1559_, v_a_1348_, v_a_1349_, v_a_1350_);
if (lean_ptr_tag(v___x_1569_) == 0)
{
lean_object* v_a_1570_; lean_object* v___x_1572_; uint8_t v_isShared_1573_; uint8_t v_isSharedCheck_1580_; 
v_a_1570_ = lean_ctor_get(v___x_1569_, 0);
v_isSharedCheck_1580_ = !lean_is_exclusive(v___x_1569_);
if (v_isSharedCheck_1580_ == 0)
{
v___x_1572_ = v___x_1569_;
v_isShared_1573_ = v_isSharedCheck_1580_;
goto v_resetjp_1571_;
}
else
{
lean_inc(v_a_1570_);
lean_dec(v___x_1569_);
v___x_1572_ = lean_box(0);
v_isShared_1573_ = v_isSharedCheck_1580_;
goto v_resetjp_1571_;
}
v_resetjp_1571_:
{
lean_object* v___x_1575_; 
if (v_isShared_1562_ == 0)
{
lean_ctor_set_tag(v___x_1561_, 4);
lean_ctor_set(v___x_1561_, 3, v_a_1570_);
lean_ctor_set(v___x_1561_, 2, v_id_1565_);
lean_ctor_set(v___x_1561_, 0, v_id_1568_);
v___x_1575_ = v___x_1561_;
goto v_reusejp_1574_;
}
else
{
lean_object* v_reuseFailAlloc_1579_; 
v_reuseFailAlloc_1579_ = lean_alloc_ctor(4, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1579_, 0, v_id_1568_);
lean_ctor_set(v_reuseFailAlloc_1579_, 1, v_i_1557_);
lean_ctor_set(v_reuseFailAlloc_1579_, 2, v_id_1565_);
lean_ctor_set(v_reuseFailAlloc_1579_, 3, v_a_1570_);
v___x_1575_ = v_reuseFailAlloc_1579_;
goto v_reusejp_1574_;
}
v_reusejp_1574_:
{
lean_object* v___x_1577_; 
if (v_isShared_1573_ == 0)
{
lean_ctor_set(v___x_1572_, 0, v___x_1575_);
v___x_1577_ = v___x_1572_;
goto v_reusejp_1576_;
}
else
{
lean_object* v_reuseFailAlloc_1578_; 
v_reuseFailAlloc_1578_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1578_, 0, v___x_1575_);
v___x_1577_ = v_reuseFailAlloc_1578_;
goto v_reusejp_1576_;
}
v_reusejp_1576_:
{
return v___x_1577_;
}
}
}
}
else
{
lean_dec(v_id_1568_);
lean_dec(v_id_1565_);
lean_del_object(v___x_1561_);
lean_dec(v_i_1557_);
return v___x_1569_;
}
}
else
{
lean_object* v___x_1581_; lean_object* v___x_1582_; 
lean_dec(v_a_1567_);
lean_dec(v_id_1565_);
lean_del_object(v___x_1561_);
lean_dec_ref(v_k_1559_);
lean_dec(v_i_1557_);
v___x_1581_ = lean_obj_once(&l_Lean_IR_ToIR_lowerCode___closed__7, &l_Lean_IR_ToIR_lowerCode___closed__7_once, _init_l_Lean_IR_ToIR_lowerCode___closed__7);
v___x_1582_ = l_panic___at___00Lean_IR_ToIR_lowerCode_spec__1(v___x_1581_, v_a_1348_, v_a_1349_, v_a_1350_);
return v___x_1582_;
}
}
else
{
lean_object* v_a_1583_; lean_object* v___x_1585_; uint8_t v_isShared_1586_; uint8_t v_isSharedCheck_1590_; 
lean_dec(v_id_1565_);
lean_del_object(v___x_1561_);
lean_dec_ref(v_k_1559_);
lean_dec(v_i_1557_);
v_a_1583_ = lean_ctor_get(v___x_1566_, 0);
v_isSharedCheck_1590_ = !lean_is_exclusive(v___x_1566_);
if (v_isSharedCheck_1590_ == 0)
{
v___x_1585_ = v___x_1566_;
v_isShared_1586_ = v_isSharedCheck_1590_;
goto v_resetjp_1584_;
}
else
{
lean_inc(v_a_1583_);
lean_dec(v___x_1566_);
v___x_1585_ = lean_box(0);
v_isShared_1586_ = v_isSharedCheck_1590_;
goto v_resetjp_1584_;
}
v_resetjp_1584_:
{
lean_object* v___x_1588_; 
if (v_isShared_1586_ == 0)
{
v___x_1588_ = v___x_1585_;
goto v_reusejp_1587_;
}
else
{
lean_object* v_reuseFailAlloc_1589_; 
v_reuseFailAlloc_1589_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1589_, 0, v_a_1583_);
v___x_1588_ = v_reuseFailAlloc_1589_;
goto v_reusejp_1587_;
}
v_reusejp_1587_:
{
return v___x_1588_;
}
}
}
}
else
{
lean_object* v___x_1591_; lean_object* v___x_1592_; 
lean_dec(v_a_1564_);
lean_del_object(v___x_1561_);
lean_dec_ref(v_k_1559_);
lean_dec(v_i_1557_);
lean_dec(v_fvarId_1556_);
v___x_1591_ = lean_obj_once(&l_Lean_IR_ToIR_lowerCode___closed__8, &l_Lean_IR_ToIR_lowerCode___closed__8_once, _init_l_Lean_IR_ToIR_lowerCode___closed__8);
v___x_1592_ = l_panic___at___00Lean_IR_ToIR_lowerCode_spec__1(v___x_1591_, v_a_1348_, v_a_1349_, v_a_1350_);
return v___x_1592_;
}
}
else
{
lean_object* v_a_1593_; lean_object* v___x_1595_; uint8_t v_isShared_1596_; uint8_t v_isSharedCheck_1600_; 
lean_del_object(v___x_1561_);
lean_dec_ref(v_k_1559_);
lean_dec(v_i_1557_);
lean_dec(v_fvarId_1556_);
v_a_1593_ = lean_ctor_get(v___x_1563_, 0);
v_isSharedCheck_1600_ = !lean_is_exclusive(v___x_1563_);
if (v_isSharedCheck_1600_ == 0)
{
v___x_1595_ = v___x_1563_;
v_isShared_1596_ = v_isSharedCheck_1600_;
goto v_resetjp_1594_;
}
else
{
lean_inc(v_a_1593_);
lean_dec(v___x_1563_);
v___x_1595_ = lean_box(0);
v_isShared_1596_ = v_isSharedCheck_1600_;
goto v_resetjp_1594_;
}
v_resetjp_1594_:
{
lean_object* v___x_1598_; 
if (v_isShared_1596_ == 0)
{
v___x_1598_ = v___x_1595_;
goto v_reusejp_1597_;
}
else
{
lean_object* v_reuseFailAlloc_1599_; 
v_reuseFailAlloc_1599_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1599_, 0, v_a_1593_);
v___x_1598_ = v_reuseFailAlloc_1599_;
goto v_reusejp_1597_;
}
v_reusejp_1597_:
{
return v___x_1598_;
}
}
}
}
}
case 9:
{
lean_object* v_fvarId_1602_; lean_object* v_i_1603_; lean_object* v_offset_1604_; lean_object* v_y_1605_; lean_object* v_ty_1606_; lean_object* v_k_1607_; lean_object* v___x_1609_; uint8_t v_isShared_1610_; uint8_t v_isSharedCheck_1650_; 
v_fvarId_1602_ = lean_ctor_get(v_c_1347_, 0);
v_i_1603_ = lean_ctor_get(v_c_1347_, 1);
v_offset_1604_ = lean_ctor_get(v_c_1347_, 2);
v_y_1605_ = lean_ctor_get(v_c_1347_, 3);
v_ty_1606_ = lean_ctor_get(v_c_1347_, 4);
v_k_1607_ = lean_ctor_get(v_c_1347_, 5);
v_isSharedCheck_1650_ = !lean_is_exclusive(v_c_1347_);
if (v_isSharedCheck_1650_ == 0)
{
v___x_1609_ = v_c_1347_;
v_isShared_1610_ = v_isSharedCheck_1650_;
goto v_resetjp_1608_;
}
else
{
lean_inc(v_k_1607_);
lean_inc(v_ty_1606_);
lean_inc(v_y_1605_);
lean_inc(v_offset_1604_);
lean_inc(v_i_1603_);
lean_inc(v_fvarId_1602_);
lean_dec(v_c_1347_);
v___x_1609_ = lean_box(0);
v_isShared_1610_ = v_isSharedCheck_1650_;
goto v_resetjp_1608_;
}
v_resetjp_1608_:
{
lean_object* v___x_1611_; 
v___x_1611_ = l_Lean_IR_ToIR_getFVarValue___redArg(v_y_1605_, v_a_1348_);
lean_dec(v_y_1605_);
if (lean_ptr_tag(v___x_1611_) == 0)
{
lean_object* v_a_1612_; 
v_a_1612_ = lean_ctor_get(v___x_1611_, 0);
lean_inc(v_a_1612_);
lean_dec_ref_known(v___x_1611_, 1);
if (lean_obj_tag(v_a_1612_) == 0)
{
lean_object* v_id_1613_; lean_object* v___x_1614_; 
v_id_1613_ = lean_ctor_get(v_a_1612_, 0);
lean_inc(v_id_1613_);
lean_dec_ref_known(v_a_1612_, 1);
v___x_1614_ = l_Lean_IR_ToIR_getFVarValue___redArg(v_fvarId_1602_, v_a_1348_);
lean_dec(v_fvarId_1602_);
if (lean_ptr_tag(v___x_1614_) == 0)
{
lean_object* v_a_1615_; 
v_a_1615_ = lean_ctor_get(v___x_1614_, 0);
lean_inc(v_a_1615_);
lean_dec_ref_known(v___x_1614_, 1);
if (lean_obj_tag(v_a_1615_) == 0)
{
lean_object* v_id_1616_; lean_object* v___x_1617_; 
v_id_1616_ = lean_ctor_get(v_a_1615_, 0);
lean_inc(v_id_1616_);
lean_dec_ref_known(v_a_1615_, 1);
v___x_1617_ = l_Lean_IR_ToIR_lowerCode(v_k_1607_, v_a_1348_, v_a_1349_, v_a_1350_);
if (lean_ptr_tag(v___x_1617_) == 0)
{
lean_object* v_a_1618_; lean_object* v___x_1620_; uint8_t v_isShared_1621_; uint8_t v_isSharedCheck_1629_; 
v_a_1618_ = lean_ctor_get(v___x_1617_, 0);
v_isSharedCheck_1629_ = !lean_is_exclusive(v___x_1617_);
if (v_isSharedCheck_1629_ == 0)
{
v___x_1620_ = v___x_1617_;
v_isShared_1621_ = v_isSharedCheck_1629_;
goto v_resetjp_1619_;
}
else
{
lean_inc(v_a_1618_);
lean_dec(v___x_1617_);
v___x_1620_ = lean_box(0);
v_isShared_1621_ = v_isSharedCheck_1629_;
goto v_resetjp_1619_;
}
v_resetjp_1619_:
{
lean_object* v___x_1622_; lean_object* v___x_1624_; 
v___x_1622_ = l_Lean_IR_toIRType(v_ty_1606_);
lean_dec_ref(v_ty_1606_);
if (v_isShared_1610_ == 0)
{
lean_ctor_set_tag(v___x_1609_, 5);
lean_ctor_set(v___x_1609_, 5, v_a_1618_);
lean_ctor_set(v___x_1609_, 4, v___x_1622_);
lean_ctor_set(v___x_1609_, 3, v_id_1613_);
lean_ctor_set(v___x_1609_, 0, v_id_1616_);
v___x_1624_ = v___x_1609_;
goto v_reusejp_1623_;
}
else
{
lean_object* v_reuseFailAlloc_1628_; 
v_reuseFailAlloc_1628_ = lean_alloc_ctor(5, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1628_, 0, v_id_1616_);
lean_ctor_set(v_reuseFailAlloc_1628_, 1, v_i_1603_);
lean_ctor_set(v_reuseFailAlloc_1628_, 2, v_offset_1604_);
lean_ctor_set(v_reuseFailAlloc_1628_, 3, v_id_1613_);
lean_ctor_set(v_reuseFailAlloc_1628_, 4, v___x_1622_);
lean_ctor_set(v_reuseFailAlloc_1628_, 5, v_a_1618_);
v___x_1624_ = v_reuseFailAlloc_1628_;
goto v_reusejp_1623_;
}
v_reusejp_1623_:
{
lean_object* v___x_1626_; 
if (v_isShared_1621_ == 0)
{
lean_ctor_set(v___x_1620_, 0, v___x_1624_);
v___x_1626_ = v___x_1620_;
goto v_reusejp_1625_;
}
else
{
lean_object* v_reuseFailAlloc_1627_; 
v_reuseFailAlloc_1627_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1627_, 0, v___x_1624_);
v___x_1626_ = v_reuseFailAlloc_1627_;
goto v_reusejp_1625_;
}
v_reusejp_1625_:
{
return v___x_1626_;
}
}
}
}
else
{
lean_dec(v_id_1616_);
lean_dec(v_id_1613_);
lean_del_object(v___x_1609_);
lean_dec_ref(v_ty_1606_);
lean_dec(v_offset_1604_);
lean_dec(v_i_1603_);
return v___x_1617_;
}
}
else
{
lean_object* v___x_1630_; lean_object* v___x_1631_; 
lean_dec(v_a_1615_);
lean_dec(v_id_1613_);
lean_del_object(v___x_1609_);
lean_dec_ref(v_k_1607_);
lean_dec_ref(v_ty_1606_);
lean_dec(v_offset_1604_);
lean_dec(v_i_1603_);
v___x_1630_ = lean_obj_once(&l_Lean_IR_ToIR_lowerCode___closed__9, &l_Lean_IR_ToIR_lowerCode___closed__9_once, _init_l_Lean_IR_ToIR_lowerCode___closed__9);
v___x_1631_ = l_panic___at___00Lean_IR_ToIR_lowerCode_spec__1(v___x_1630_, v_a_1348_, v_a_1349_, v_a_1350_);
return v___x_1631_;
}
}
else
{
lean_object* v_a_1632_; lean_object* v___x_1634_; uint8_t v_isShared_1635_; uint8_t v_isSharedCheck_1639_; 
lean_dec(v_id_1613_);
lean_del_object(v___x_1609_);
lean_dec_ref(v_k_1607_);
lean_dec_ref(v_ty_1606_);
lean_dec(v_offset_1604_);
lean_dec(v_i_1603_);
v_a_1632_ = lean_ctor_get(v___x_1614_, 0);
v_isSharedCheck_1639_ = !lean_is_exclusive(v___x_1614_);
if (v_isSharedCheck_1639_ == 0)
{
v___x_1634_ = v___x_1614_;
v_isShared_1635_ = v_isSharedCheck_1639_;
goto v_resetjp_1633_;
}
else
{
lean_inc(v_a_1632_);
lean_dec(v___x_1614_);
v___x_1634_ = lean_box(0);
v_isShared_1635_ = v_isSharedCheck_1639_;
goto v_resetjp_1633_;
}
v_resetjp_1633_:
{
lean_object* v___x_1637_; 
if (v_isShared_1635_ == 0)
{
v___x_1637_ = v___x_1634_;
goto v_reusejp_1636_;
}
else
{
lean_object* v_reuseFailAlloc_1638_; 
v_reuseFailAlloc_1638_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1638_, 0, v_a_1632_);
v___x_1637_ = v_reuseFailAlloc_1638_;
goto v_reusejp_1636_;
}
v_reusejp_1636_:
{
return v___x_1637_;
}
}
}
}
else
{
lean_object* v___x_1640_; lean_object* v___x_1641_; 
lean_dec(v_a_1612_);
lean_del_object(v___x_1609_);
lean_dec_ref(v_k_1607_);
lean_dec_ref(v_ty_1606_);
lean_dec(v_offset_1604_);
lean_dec(v_i_1603_);
lean_dec(v_fvarId_1602_);
v___x_1640_ = lean_obj_once(&l_Lean_IR_ToIR_lowerCode___closed__10, &l_Lean_IR_ToIR_lowerCode___closed__10_once, _init_l_Lean_IR_ToIR_lowerCode___closed__10);
v___x_1641_ = l_panic___at___00Lean_IR_ToIR_lowerCode_spec__1(v___x_1640_, v_a_1348_, v_a_1349_, v_a_1350_);
return v___x_1641_;
}
}
else
{
lean_object* v_a_1642_; lean_object* v___x_1644_; uint8_t v_isShared_1645_; uint8_t v_isSharedCheck_1649_; 
lean_del_object(v___x_1609_);
lean_dec_ref(v_k_1607_);
lean_dec_ref(v_ty_1606_);
lean_dec(v_offset_1604_);
lean_dec(v_i_1603_);
lean_dec(v_fvarId_1602_);
v_a_1642_ = lean_ctor_get(v___x_1611_, 0);
v_isSharedCheck_1649_ = !lean_is_exclusive(v___x_1611_);
if (v_isSharedCheck_1649_ == 0)
{
v___x_1644_ = v___x_1611_;
v_isShared_1645_ = v_isSharedCheck_1649_;
goto v_resetjp_1643_;
}
else
{
lean_inc(v_a_1642_);
lean_dec(v___x_1611_);
v___x_1644_ = lean_box(0);
v_isShared_1645_ = v_isSharedCheck_1649_;
goto v_resetjp_1643_;
}
v_resetjp_1643_:
{
lean_object* v___x_1647_; 
if (v_isShared_1645_ == 0)
{
v___x_1647_ = v___x_1644_;
goto v_reusejp_1646_;
}
else
{
lean_object* v_reuseFailAlloc_1648_; 
v_reuseFailAlloc_1648_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1648_, 0, v_a_1642_);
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
case 10:
{
lean_object* v_fvarId_1651_; lean_object* v_cidx_1652_; lean_object* v_k_1653_; lean_object* v___x_1655_; uint8_t v_isShared_1656_; uint8_t v_isSharedCheck_1682_; 
v_fvarId_1651_ = lean_ctor_get(v_c_1347_, 0);
v_cidx_1652_ = lean_ctor_get(v_c_1347_, 1);
v_k_1653_ = lean_ctor_get(v_c_1347_, 2);
v_isSharedCheck_1682_ = !lean_is_exclusive(v_c_1347_);
if (v_isSharedCheck_1682_ == 0)
{
v___x_1655_ = v_c_1347_;
v_isShared_1656_ = v_isSharedCheck_1682_;
goto v_resetjp_1654_;
}
else
{
lean_inc(v_k_1653_);
lean_inc(v_cidx_1652_);
lean_inc(v_fvarId_1651_);
lean_dec(v_c_1347_);
v___x_1655_ = lean_box(0);
v_isShared_1656_ = v_isSharedCheck_1682_;
goto v_resetjp_1654_;
}
v_resetjp_1654_:
{
lean_object* v___x_1657_; 
v___x_1657_ = l_Lean_IR_ToIR_getFVarValue___redArg(v_fvarId_1651_, v_a_1348_);
lean_dec(v_fvarId_1651_);
if (lean_ptr_tag(v___x_1657_) == 0)
{
lean_object* v_a_1658_; 
v_a_1658_ = lean_ctor_get(v___x_1657_, 0);
lean_inc(v_a_1658_);
lean_dec_ref_known(v___x_1657_, 1);
if (lean_obj_tag(v_a_1658_) == 0)
{
lean_object* v_id_1659_; lean_object* v___x_1660_; 
v_id_1659_ = lean_ctor_get(v_a_1658_, 0);
lean_inc(v_id_1659_);
lean_dec_ref_known(v_a_1658_, 1);
v___x_1660_ = l_Lean_IR_ToIR_lowerCode(v_k_1653_, v_a_1348_, v_a_1349_, v_a_1350_);
if (lean_ptr_tag(v___x_1660_) == 0)
{
lean_object* v_a_1661_; lean_object* v___x_1663_; uint8_t v_isShared_1664_; uint8_t v_isSharedCheck_1671_; 
v_a_1661_ = lean_ctor_get(v___x_1660_, 0);
v_isSharedCheck_1671_ = !lean_is_exclusive(v___x_1660_);
if (v_isSharedCheck_1671_ == 0)
{
v___x_1663_ = v___x_1660_;
v_isShared_1664_ = v_isSharedCheck_1671_;
goto v_resetjp_1662_;
}
else
{
lean_inc(v_a_1661_);
lean_dec(v___x_1660_);
v___x_1663_ = lean_box(0);
v_isShared_1664_ = v_isSharedCheck_1671_;
goto v_resetjp_1662_;
}
v_resetjp_1662_:
{
lean_object* v___x_1666_; 
if (v_isShared_1656_ == 0)
{
lean_ctor_set_tag(v___x_1655_, 3);
lean_ctor_set(v___x_1655_, 2, v_a_1661_);
lean_ctor_set(v___x_1655_, 0, v_id_1659_);
v___x_1666_ = v___x_1655_;
goto v_reusejp_1665_;
}
else
{
lean_object* v_reuseFailAlloc_1670_; 
v_reuseFailAlloc_1670_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1670_, 0, v_id_1659_);
lean_ctor_set(v_reuseFailAlloc_1670_, 1, v_cidx_1652_);
lean_ctor_set(v_reuseFailAlloc_1670_, 2, v_a_1661_);
v___x_1666_ = v_reuseFailAlloc_1670_;
goto v_reusejp_1665_;
}
v_reusejp_1665_:
{
lean_object* v___x_1668_; 
if (v_isShared_1664_ == 0)
{
lean_ctor_set(v___x_1663_, 0, v___x_1666_);
v___x_1668_ = v___x_1663_;
goto v_reusejp_1667_;
}
else
{
lean_object* v_reuseFailAlloc_1669_; 
v_reuseFailAlloc_1669_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1669_, 0, v___x_1666_);
v___x_1668_ = v_reuseFailAlloc_1669_;
goto v_reusejp_1667_;
}
v_reusejp_1667_:
{
return v___x_1668_;
}
}
}
}
else
{
lean_dec(v_id_1659_);
lean_del_object(v___x_1655_);
lean_dec(v_cidx_1652_);
return v___x_1660_;
}
}
else
{
lean_object* v___x_1672_; lean_object* v___x_1673_; 
lean_dec(v_a_1658_);
lean_del_object(v___x_1655_);
lean_dec_ref(v_k_1653_);
lean_dec(v_cidx_1652_);
v___x_1672_ = lean_obj_once(&l_Lean_IR_ToIR_lowerCode___closed__11, &l_Lean_IR_ToIR_lowerCode___closed__11_once, _init_l_Lean_IR_ToIR_lowerCode___closed__11);
v___x_1673_ = l_panic___at___00Lean_IR_ToIR_lowerCode_spec__1(v___x_1672_, v_a_1348_, v_a_1349_, v_a_1350_);
return v___x_1673_;
}
}
else
{
lean_object* v_a_1674_; lean_object* v___x_1676_; uint8_t v_isShared_1677_; uint8_t v_isSharedCheck_1681_; 
lean_del_object(v___x_1655_);
lean_dec_ref(v_k_1653_);
lean_dec(v_cidx_1652_);
v_a_1674_ = lean_ctor_get(v___x_1657_, 0);
v_isSharedCheck_1681_ = !lean_is_exclusive(v___x_1657_);
if (v_isSharedCheck_1681_ == 0)
{
v___x_1676_ = v___x_1657_;
v_isShared_1677_ = v_isSharedCheck_1681_;
goto v_resetjp_1675_;
}
else
{
lean_inc(v_a_1674_);
lean_dec(v___x_1657_);
v___x_1676_ = lean_box(0);
v_isShared_1677_ = v_isSharedCheck_1681_;
goto v_resetjp_1675_;
}
v_resetjp_1675_:
{
lean_object* v___x_1679_; 
if (v_isShared_1677_ == 0)
{
v___x_1679_ = v___x_1676_;
goto v_reusejp_1678_;
}
else
{
lean_object* v_reuseFailAlloc_1680_; 
v_reuseFailAlloc_1680_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1680_, 0, v_a_1674_);
v___x_1679_ = v_reuseFailAlloc_1680_;
goto v_reusejp_1678_;
}
v_reusejp_1678_:
{
return v___x_1679_;
}
}
}
}
}
case 11:
{
lean_object* v_fvarId_1683_; lean_object* v_n_1684_; uint8_t v_check_1685_; uint8_t v_persistent_1686_; lean_object* v_k_1687_; lean_object* v___x_1689_; uint8_t v_isShared_1690_; uint8_t v_isSharedCheck_1716_; 
v_fvarId_1683_ = lean_ctor_get(v_c_1347_, 0);
v_n_1684_ = lean_ctor_get(v_c_1347_, 1);
v_check_1685_ = lean_ctor_get_uint8(v_c_1347_, sizeof(void*)*3);
v_persistent_1686_ = lean_ctor_get_uint8(v_c_1347_, sizeof(void*)*3 + 1);
v_k_1687_ = lean_ctor_get(v_c_1347_, 2);
v_isSharedCheck_1716_ = !lean_is_exclusive(v_c_1347_);
if (v_isSharedCheck_1716_ == 0)
{
v___x_1689_ = v_c_1347_;
v_isShared_1690_ = v_isSharedCheck_1716_;
goto v_resetjp_1688_;
}
else
{
lean_inc(v_k_1687_);
lean_inc(v_n_1684_);
lean_inc(v_fvarId_1683_);
lean_dec(v_c_1347_);
v___x_1689_ = lean_box(0);
v_isShared_1690_ = v_isSharedCheck_1716_;
goto v_resetjp_1688_;
}
v_resetjp_1688_:
{
lean_object* v___x_1691_; 
v___x_1691_ = l_Lean_IR_ToIR_getFVarValue___redArg(v_fvarId_1683_, v_a_1348_);
lean_dec(v_fvarId_1683_);
if (lean_ptr_tag(v___x_1691_) == 0)
{
lean_object* v_a_1692_; 
v_a_1692_ = lean_ctor_get(v___x_1691_, 0);
lean_inc(v_a_1692_);
lean_dec_ref_known(v___x_1691_, 1);
if (lean_obj_tag(v_a_1692_) == 0)
{
lean_object* v_id_1693_; lean_object* v___x_1694_; 
v_id_1693_ = lean_ctor_get(v_a_1692_, 0);
lean_inc(v_id_1693_);
lean_dec_ref_known(v_a_1692_, 1);
v___x_1694_ = l_Lean_IR_ToIR_lowerCode(v_k_1687_, v_a_1348_, v_a_1349_, v_a_1350_);
if (lean_ptr_tag(v___x_1694_) == 0)
{
lean_object* v_a_1695_; lean_object* v___x_1697_; uint8_t v_isShared_1698_; uint8_t v_isSharedCheck_1705_; 
v_a_1695_ = lean_ctor_get(v___x_1694_, 0);
v_isSharedCheck_1705_ = !lean_is_exclusive(v___x_1694_);
if (v_isSharedCheck_1705_ == 0)
{
v___x_1697_ = v___x_1694_;
v_isShared_1698_ = v_isSharedCheck_1705_;
goto v_resetjp_1696_;
}
else
{
lean_inc(v_a_1695_);
lean_dec(v___x_1694_);
v___x_1697_ = lean_box(0);
v_isShared_1698_ = v_isSharedCheck_1705_;
goto v_resetjp_1696_;
}
v_resetjp_1696_:
{
lean_object* v___x_1700_; 
if (v_isShared_1690_ == 0)
{
lean_ctor_set_tag(v___x_1689_, 6);
lean_ctor_set(v___x_1689_, 2, v_a_1695_);
lean_ctor_set(v___x_1689_, 0, v_id_1693_);
v___x_1700_ = v___x_1689_;
goto v_reusejp_1699_;
}
else
{
lean_object* v_reuseFailAlloc_1704_; 
v_reuseFailAlloc_1704_ = lean_alloc_ctor(6, 3, 2);
lean_ctor_set(v_reuseFailAlloc_1704_, 0, v_id_1693_);
lean_ctor_set(v_reuseFailAlloc_1704_, 1, v_n_1684_);
lean_ctor_set(v_reuseFailAlloc_1704_, 2, v_a_1695_);
lean_ctor_set_uint8(v_reuseFailAlloc_1704_, sizeof(void*)*3, v_check_1685_);
lean_ctor_set_uint8(v_reuseFailAlloc_1704_, sizeof(void*)*3 + 1, v_persistent_1686_);
v___x_1700_ = v_reuseFailAlloc_1704_;
goto v_reusejp_1699_;
}
v_reusejp_1699_:
{
lean_object* v___x_1702_; 
if (v_isShared_1698_ == 0)
{
lean_ctor_set(v___x_1697_, 0, v___x_1700_);
v___x_1702_ = v___x_1697_;
goto v_reusejp_1701_;
}
else
{
lean_object* v_reuseFailAlloc_1703_; 
v_reuseFailAlloc_1703_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1703_, 0, v___x_1700_);
v___x_1702_ = v_reuseFailAlloc_1703_;
goto v_reusejp_1701_;
}
v_reusejp_1701_:
{
return v___x_1702_;
}
}
}
}
else
{
lean_dec(v_id_1693_);
lean_del_object(v___x_1689_);
lean_dec(v_n_1684_);
return v___x_1694_;
}
}
else
{
lean_object* v___x_1706_; lean_object* v___x_1707_; 
lean_dec(v_a_1692_);
lean_del_object(v___x_1689_);
lean_dec_ref(v_k_1687_);
lean_dec(v_n_1684_);
v___x_1706_ = lean_obj_once(&l_Lean_IR_ToIR_lowerCode___closed__12, &l_Lean_IR_ToIR_lowerCode___closed__12_once, _init_l_Lean_IR_ToIR_lowerCode___closed__12);
v___x_1707_ = l_panic___at___00Lean_IR_ToIR_lowerCode_spec__1(v___x_1706_, v_a_1348_, v_a_1349_, v_a_1350_);
return v___x_1707_;
}
}
else
{
lean_object* v_a_1708_; lean_object* v___x_1710_; uint8_t v_isShared_1711_; uint8_t v_isSharedCheck_1715_; 
lean_del_object(v___x_1689_);
lean_dec_ref(v_k_1687_);
lean_dec(v_n_1684_);
v_a_1708_ = lean_ctor_get(v___x_1691_, 0);
v_isSharedCheck_1715_ = !lean_is_exclusive(v___x_1691_);
if (v_isSharedCheck_1715_ == 0)
{
v___x_1710_ = v___x_1691_;
v_isShared_1711_ = v_isSharedCheck_1715_;
goto v_resetjp_1709_;
}
else
{
lean_inc(v_a_1708_);
lean_dec(v___x_1691_);
v___x_1710_ = lean_box(0);
v_isShared_1711_ = v_isSharedCheck_1715_;
goto v_resetjp_1709_;
}
v_resetjp_1709_:
{
lean_object* v___x_1713_; 
if (v_isShared_1711_ == 0)
{
v___x_1713_ = v___x_1710_;
goto v_reusejp_1712_;
}
else
{
lean_object* v_reuseFailAlloc_1714_; 
v_reuseFailAlloc_1714_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1714_, 0, v_a_1708_);
v___x_1713_ = v_reuseFailAlloc_1714_;
goto v_reusejp_1712_;
}
v_reusejp_1712_:
{
return v___x_1713_;
}
}
}
}
}
case 12:
{
lean_object* v_fvarId_1717_; lean_object* v_n_1718_; uint8_t v_check_1719_; uint8_t v_persistent_1720_; lean_object* v_k_1721_; lean_object* v___x_1722_; 
v_fvarId_1717_ = lean_ctor_get(v_c_1347_, 0);
lean_inc(v_fvarId_1717_);
v_n_1718_ = lean_ctor_get(v_c_1347_, 1);
lean_inc(v_n_1718_);
v_check_1719_ = lean_ctor_get_uint8(v_c_1347_, sizeof(void*)*4);
v_persistent_1720_ = lean_ctor_get_uint8(v_c_1347_, sizeof(void*)*4 + 1);
v_k_1721_ = lean_ctor_get(v_c_1347_, 3);
lean_inc_ref(v_k_1721_);
lean_dec_ref_known(v_c_1347_, 4);
v___x_1722_ = l_Lean_IR_ToIR_getFVarValue___redArg(v_fvarId_1717_, v_a_1348_);
lean_dec(v_fvarId_1717_);
if (lean_ptr_tag(v___x_1722_) == 0)
{
lean_object* v_a_1723_; 
v_a_1723_ = lean_ctor_get(v___x_1722_, 0);
lean_inc(v_a_1723_);
lean_dec_ref_known(v___x_1722_, 1);
if (lean_obj_tag(v_a_1723_) == 0)
{
lean_object* v_id_1724_; lean_object* v___x_1725_; 
v_id_1724_ = lean_ctor_get(v_a_1723_, 0);
lean_inc(v_id_1724_);
lean_dec_ref_known(v_a_1723_, 1);
v___x_1725_ = l_Lean_IR_ToIR_lowerCode(v_k_1721_, v_a_1348_, v_a_1349_, v_a_1350_);
if (lean_ptr_tag(v___x_1725_) == 0)
{
lean_object* v_a_1726_; lean_object* v___x_1728_; uint8_t v_isShared_1729_; uint8_t v_isSharedCheck_1734_; 
v_a_1726_ = lean_ctor_get(v___x_1725_, 0);
v_isSharedCheck_1734_ = !lean_is_exclusive(v___x_1725_);
if (v_isSharedCheck_1734_ == 0)
{
v___x_1728_ = v___x_1725_;
v_isShared_1729_ = v_isSharedCheck_1734_;
goto v_resetjp_1727_;
}
else
{
lean_inc(v_a_1726_);
lean_dec(v___x_1725_);
v___x_1728_ = lean_box(0);
v_isShared_1729_ = v_isSharedCheck_1734_;
goto v_resetjp_1727_;
}
v_resetjp_1727_:
{
lean_object* v___x_1730_; lean_object* v___x_1732_; 
v___x_1730_ = lean_alloc_ctor(7, 3, 2);
lean_ctor_set(v___x_1730_, 0, v_id_1724_);
lean_ctor_set(v___x_1730_, 1, v_n_1718_);
lean_ctor_set(v___x_1730_, 2, v_a_1726_);
lean_ctor_set_uint8(v___x_1730_, sizeof(void*)*3, v_check_1719_);
lean_ctor_set_uint8(v___x_1730_, sizeof(void*)*3 + 1, v_persistent_1720_);
if (v_isShared_1729_ == 0)
{
lean_ctor_set(v___x_1728_, 0, v___x_1730_);
v___x_1732_ = v___x_1728_;
goto v_reusejp_1731_;
}
else
{
lean_object* v_reuseFailAlloc_1733_; 
v_reuseFailAlloc_1733_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1733_, 0, v___x_1730_);
v___x_1732_ = v_reuseFailAlloc_1733_;
goto v_reusejp_1731_;
}
v_reusejp_1731_:
{
return v___x_1732_;
}
}
}
else
{
lean_dec(v_id_1724_);
lean_dec(v_n_1718_);
return v___x_1725_;
}
}
else
{
lean_object* v___x_1735_; lean_object* v___x_1736_; 
lean_dec(v_a_1723_);
lean_dec_ref(v_k_1721_);
lean_dec(v_n_1718_);
v___x_1735_ = lean_obj_once(&l_Lean_IR_ToIR_lowerCode___closed__13, &l_Lean_IR_ToIR_lowerCode___closed__13_once, _init_l_Lean_IR_ToIR_lowerCode___closed__13);
v___x_1736_ = l_panic___at___00Lean_IR_ToIR_lowerCode_spec__1(v___x_1735_, v_a_1348_, v_a_1349_, v_a_1350_);
return v___x_1736_;
}
}
else
{
lean_object* v_a_1737_; lean_object* v___x_1739_; uint8_t v_isShared_1740_; uint8_t v_isSharedCheck_1744_; 
lean_dec_ref(v_k_1721_);
lean_dec(v_n_1718_);
v_a_1737_ = lean_ctor_get(v___x_1722_, 0);
v_isSharedCheck_1744_ = !lean_is_exclusive(v___x_1722_);
if (v_isSharedCheck_1744_ == 0)
{
v___x_1739_ = v___x_1722_;
v_isShared_1740_ = v_isSharedCheck_1744_;
goto v_resetjp_1738_;
}
else
{
lean_inc(v_a_1737_);
lean_dec(v___x_1722_);
v___x_1739_ = lean_box(0);
v_isShared_1740_ = v_isSharedCheck_1744_;
goto v_resetjp_1738_;
}
v_resetjp_1738_:
{
lean_object* v___x_1742_; 
if (v_isShared_1740_ == 0)
{
v___x_1742_ = v___x_1739_;
goto v_reusejp_1741_;
}
else
{
lean_object* v_reuseFailAlloc_1743_; 
v_reuseFailAlloc_1743_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1743_, 0, v_a_1737_);
v___x_1742_ = v_reuseFailAlloc_1743_;
goto v_reusejp_1741_;
}
v_reusejp_1741_:
{
return v___x_1742_;
}
}
}
}
case 13:
{
lean_object* v_fvarId_1745_; lean_object* v_k_1746_; lean_object* v___x_1748_; uint8_t v_isShared_1749_; uint8_t v_isSharedCheck_1775_; 
v_fvarId_1745_ = lean_ctor_get(v_c_1347_, 0);
v_k_1746_ = lean_ctor_get(v_c_1347_, 1);
v_isSharedCheck_1775_ = !lean_is_exclusive(v_c_1347_);
if (v_isSharedCheck_1775_ == 0)
{
v___x_1748_ = v_c_1347_;
v_isShared_1749_ = v_isSharedCheck_1775_;
goto v_resetjp_1747_;
}
else
{
lean_inc(v_k_1746_);
lean_inc(v_fvarId_1745_);
lean_dec(v_c_1347_);
v___x_1748_ = lean_box(0);
v_isShared_1749_ = v_isSharedCheck_1775_;
goto v_resetjp_1747_;
}
v_resetjp_1747_:
{
lean_object* v___x_1750_; 
v___x_1750_ = l_Lean_IR_ToIR_getFVarValue___redArg(v_fvarId_1745_, v_a_1348_);
lean_dec(v_fvarId_1745_);
if (lean_ptr_tag(v___x_1750_) == 0)
{
lean_object* v_a_1751_; 
v_a_1751_ = lean_ctor_get(v___x_1750_, 0);
lean_inc(v_a_1751_);
lean_dec_ref_known(v___x_1750_, 1);
if (lean_obj_tag(v_a_1751_) == 0)
{
lean_object* v_id_1752_; lean_object* v___x_1753_; 
v_id_1752_ = lean_ctor_get(v_a_1751_, 0);
lean_inc(v_id_1752_);
lean_dec_ref_known(v_a_1751_, 1);
v___x_1753_ = l_Lean_IR_ToIR_lowerCode(v_k_1746_, v_a_1348_, v_a_1349_, v_a_1350_);
if (lean_ptr_tag(v___x_1753_) == 0)
{
lean_object* v_a_1754_; lean_object* v___x_1756_; uint8_t v_isShared_1757_; uint8_t v_isSharedCheck_1764_; 
v_a_1754_ = lean_ctor_get(v___x_1753_, 0);
v_isSharedCheck_1764_ = !lean_is_exclusive(v___x_1753_);
if (v_isSharedCheck_1764_ == 0)
{
v___x_1756_ = v___x_1753_;
v_isShared_1757_ = v_isSharedCheck_1764_;
goto v_resetjp_1755_;
}
else
{
lean_inc(v_a_1754_);
lean_dec(v___x_1753_);
v___x_1756_ = lean_box(0);
v_isShared_1757_ = v_isSharedCheck_1764_;
goto v_resetjp_1755_;
}
v_resetjp_1755_:
{
lean_object* v___x_1759_; 
if (v_isShared_1749_ == 0)
{
lean_ctor_set_tag(v___x_1748_, 8);
lean_ctor_set(v___x_1748_, 1, v_a_1754_);
lean_ctor_set(v___x_1748_, 0, v_id_1752_);
v___x_1759_ = v___x_1748_;
goto v_reusejp_1758_;
}
else
{
lean_object* v_reuseFailAlloc_1763_; 
v_reuseFailAlloc_1763_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1763_, 0, v_id_1752_);
lean_ctor_set(v_reuseFailAlloc_1763_, 1, v_a_1754_);
v___x_1759_ = v_reuseFailAlloc_1763_;
goto v_reusejp_1758_;
}
v_reusejp_1758_:
{
lean_object* v___x_1761_; 
if (v_isShared_1757_ == 0)
{
lean_ctor_set(v___x_1756_, 0, v___x_1759_);
v___x_1761_ = v___x_1756_;
goto v_reusejp_1760_;
}
else
{
lean_object* v_reuseFailAlloc_1762_; 
v_reuseFailAlloc_1762_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1762_, 0, v___x_1759_);
v___x_1761_ = v_reuseFailAlloc_1762_;
goto v_reusejp_1760_;
}
v_reusejp_1760_:
{
return v___x_1761_;
}
}
}
}
else
{
lean_dec(v_id_1752_);
lean_del_object(v___x_1748_);
return v___x_1753_;
}
}
else
{
lean_object* v___x_1765_; lean_object* v___x_1766_; 
lean_dec(v_a_1751_);
lean_del_object(v___x_1748_);
lean_dec_ref(v_k_1746_);
v___x_1765_ = lean_obj_once(&l_Lean_IR_ToIR_lowerCode___closed__14, &l_Lean_IR_ToIR_lowerCode___closed__14_once, _init_l_Lean_IR_ToIR_lowerCode___closed__14);
v___x_1766_ = l_panic___at___00Lean_IR_ToIR_lowerCode_spec__1(v___x_1765_, v_a_1348_, v_a_1349_, v_a_1350_);
return v___x_1766_;
}
}
else
{
lean_object* v_a_1767_; lean_object* v___x_1769_; uint8_t v_isShared_1770_; uint8_t v_isSharedCheck_1774_; 
lean_del_object(v___x_1748_);
lean_dec_ref(v_k_1746_);
v_a_1767_ = lean_ctor_get(v___x_1750_, 0);
v_isSharedCheck_1774_ = !lean_is_exclusive(v___x_1750_);
if (v_isSharedCheck_1774_ == 0)
{
v___x_1769_ = v___x_1750_;
v_isShared_1770_ = v_isSharedCheck_1774_;
goto v_resetjp_1768_;
}
else
{
lean_inc(v_a_1767_);
lean_dec(v___x_1750_);
v___x_1769_ = lean_box(0);
v_isShared_1770_ = v_isSharedCheck_1774_;
goto v_resetjp_1768_;
}
v_resetjp_1768_:
{
lean_object* v___x_1772_; 
if (v_isShared_1770_ == 0)
{
v___x_1772_ = v___x_1769_;
goto v_reusejp_1771_;
}
else
{
lean_object* v_reuseFailAlloc_1773_; 
v_reuseFailAlloc_1773_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1773_, 0, v_a_1767_);
v___x_1772_ = v_reuseFailAlloc_1773_;
goto v_reusejp_1771_;
}
v_reusejp_1771_:
{
return v___x_1772_;
}
}
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_mkErased___redArg(lean_object* v_decl_1776_, lean_object* v_k_1777_, lean_object* v_a_1778_, lean_object* v_a_1779_, lean_object* v_a_1780_){
_start:
{
lean_object* v_fvarId_1782_; lean_object* v___x_1783_; 
v_fvarId_1782_ = lean_ctor_get(v_decl_1776_, 0);
lean_inc(v_fvarId_1782_);
lean_dec_ref(v_decl_1776_);
v___x_1783_ = l_Lean_IR_ToIR_bindErased___redArg(v_fvarId_1782_, v_a_1778_);
if (lean_ptr_tag(v___x_1783_) == 0)
{
lean_object* v___x_1784_; 
lean_dec_ref_known(v___x_1783_, 1);
v___x_1784_ = l_Lean_IR_ToIR_lowerCode(v_k_1777_, v_a_1778_, v_a_1779_, v_a_1780_);
return v___x_1784_;
}
else
{
lean_object* v_a_1785_; lean_object* v___x_1787_; uint8_t v_isShared_1788_; uint8_t v_isSharedCheck_1792_; 
lean_dec_ref(v_k_1777_);
v_a_1785_ = lean_ctor_get(v___x_1783_, 0);
v_isSharedCheck_1792_ = !lean_is_exclusive(v___x_1783_);
if (v_isSharedCheck_1792_ == 0)
{
v___x_1787_ = v___x_1783_;
v_isShared_1788_ = v_isSharedCheck_1792_;
goto v_resetjp_1786_;
}
else
{
lean_inc(v_a_1785_);
lean_dec(v___x_1783_);
v___x_1787_ = lean_box(0);
v_isShared_1788_ = v_isSharedCheck_1792_;
goto v_resetjp_1786_;
}
v_resetjp_1786_:
{
lean_object* v___x_1790_; 
if (v_isShared_1788_ == 0)
{
v___x_1790_ = v___x_1787_;
goto v_reusejp_1789_;
}
else
{
lean_object* v_reuseFailAlloc_1791_; 
v_reuseFailAlloc_1791_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1791_, 0, v_a_1785_);
v___x_1790_ = v_reuseFailAlloc_1791_;
goto v_reusejp_1789_;
}
v_reusejp_1789_:
{
return v___x_1790_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_mkErased___redArg___boxed(lean_object* v_decl_1793_, lean_object* v_k_1794_, lean_object* v_a_1795_, lean_object* v_a_1796_, lean_object* v_a_1797_, lean_object* v_a_1798_){
_start:
{
lean_object* v_res_1799_; 
v_res_1799_ = l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_mkErased___redArg(v_decl_1793_, v_k_1794_, v_a_1795_, v_a_1796_, v_a_1797_);
lean_dec(v_a_1797_);
lean_dec_ref(v_a_1796_);
lean_dec(v_a_1795_);
return v_res_1799_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_withGetFVarValue___boxed(lean_object* v_decl_1800_, lean_object* v_k_1801_, lean_object* v_fvarId_1802_, lean_object* v_f_1803_, lean_object* v_a_1804_, lean_object* v_a_1805_, lean_object* v_a_1806_, lean_object* v_a_1807_){
_start:
{
lean_object* v_res_1808_; 
v_res_1808_ = l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_withGetFVarValue(v_decl_1800_, v_k_1801_, v_fvarId_1802_, v_f_1803_, v_a_1804_, v_a_1805_, v_a_1806_);
lean_dec(v_a_1806_);
lean_dec_ref(v_a_1805_);
lean_dec(v_a_1804_);
lean_dec(v_fvarId_1802_);
return v_res_1808_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__4___boxed(lean_object* v_sz_1809_, lean_object* v_i_1810_, lean_object* v_bs_1811_, lean_object* v___y_1812_, lean_object* v___y_1813_, lean_object* v___y_1814_, lean_object* v___y_1815_){
_start:
{
size_t v_sz_boxed_1816_; size_t v_i_boxed_1817_; lean_object* v_res_1818_; 
v_sz_boxed_1816_ = lean_unbox_usize(v_sz_1809_);
lean_dec(v_sz_1809_);
v_i_boxed_1817_ = lean_unbox_usize(v_i_1810_);
lean_dec(v_i_1810_);
v_res_1818_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__4(v_sz_boxed_1816_, v_i_boxed_1817_, v_bs_1811_, v___y_1812_, v___y_1813_, v___y_1814_);
lean_dec(v___y_1814_);
lean_dec_ref(v___y_1813_);
lean_dec(v___y_1812_);
return v_res_1818_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerAlt___boxed(lean_object* v_a_1819_, lean_object* v_a_1820_, lean_object* v_a_1821_, lean_object* v_a_1822_, lean_object* v_a_1823_){
_start:
{
lean_object* v_res_1824_; 
v_res_1824_ = l_Lean_IR_ToIR_lowerAlt(v_a_1819_, v_a_1820_, v_a_1821_, v_a_1822_);
lean_dec(v_a_1822_);
lean_dec_ref(v_a_1821_);
lean_dec(v_a_1820_);
return v_res_1824_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___boxed(lean_object* v_decl_1825_, lean_object* v_k_1826_, lean_object* v_a_1827_, lean_object* v_a_1828_, lean_object* v_a_1829_, lean_object* v_a_1830_){
_start:
{
lean_object* v_res_1831_; 
v_res_1831_ = l_Lean_IR_ToIR_lowerLet(v_decl_1825_, v_k_1826_, v_a_1827_, v_a_1828_, v_a_1829_);
lean_dec(v_a_1829_);
lean_dec_ref(v_a_1828_);
lean_dec(v_a_1827_);
return v_res_1831_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerCode___boxed(lean_object* v_c_1832_, lean_object* v_a_1833_, lean_object* v_a_1834_, lean_object* v_a_1835_, lean_object* v_a_1836_){
_start:
{
lean_object* v_res_1837_; 
v_res_1837_ = l_Lean_IR_ToIR_lowerCode(v_c_1832_, v_a_1833_, v_a_1834_, v_a_1835_);
lean_dec(v_a_1835_);
lean_dec_ref(v_a_1834_);
lean_dec(v_a_1833_);
return v_res_1837_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_mkErased(lean_object* v_decl_1838_, lean_object* v_k_1839_, lean_object* v_x_1840_, lean_object* v_a_1841_, lean_object* v_a_1842_, lean_object* v_a_1843_){
_start:
{
lean_object* v___x_1845_; 
v___x_1845_ = l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_mkErased___redArg(v_decl_1838_, v_k_1839_, v_a_1841_, v_a_1842_, v_a_1843_);
return v___x_1845_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_mkErased___boxed(lean_object* v_decl_1846_, lean_object* v_k_1847_, lean_object* v_x_1848_, lean_object* v_a_1849_, lean_object* v_a_1850_, lean_object* v_a_1851_, lean_object* v_a_1852_){
_start:
{
lean_object* v_res_1853_; 
v_res_1853_ = l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_mkErased(v_decl_1846_, v_k_1847_, v_x_1848_, v_a_1849_, v_a_1850_, v_a_1851_);
lean_dec(v_a_1851_);
lean_dec_ref(v_a_1850_);
lean_dec(v_a_1849_);
return v_res_1853_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__2(size_t v_sz_1854_, size_t v_i_1855_, lean_object* v_bs_1856_, lean_object* v___y_1857_, lean_object* v___y_1858_, lean_object* v___y_1859_){
_start:
{
lean_object* v___x_1861_; 
v___x_1861_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__2___redArg(v_sz_1854_, v_i_1855_, v_bs_1856_, v___y_1857_);
return v___x_1861_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__2___boxed(lean_object* v_sz_1862_, lean_object* v_i_1863_, lean_object* v_bs_1864_, lean_object* v___y_1865_, lean_object* v___y_1866_, lean_object* v___y_1867_, lean_object* v___y_1868_){
_start:
{
size_t v_sz_boxed_1869_; size_t v_i_boxed_1870_; lean_object* v_res_1871_; 
v_sz_boxed_1869_ = lean_unbox_usize(v_sz_1862_);
lean_dec(v_sz_1862_);
v_i_boxed_1870_ = lean_unbox_usize(v_i_1863_);
lean_dec(v_i_1863_);
v_res_1871_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__2(v_sz_boxed_1869_, v_i_boxed_1870_, v_bs_1864_, v___y_1865_, v___y_1866_, v___y_1867_);
lean_dec(v___y_1867_);
lean_dec_ref(v___y_1866_);
lean_dec(v___y_1865_);
return v_res_1871_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__3(size_t v_sz_1872_, size_t v_i_1873_, lean_object* v_bs_1874_, lean_object* v___y_1875_, lean_object* v___y_1876_, lean_object* v___y_1877_){
_start:
{
lean_object* v___x_1879_; 
v___x_1879_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__3___redArg(v_sz_1872_, v_i_1873_, v_bs_1874_, v___y_1875_);
return v___x_1879_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__3___boxed(lean_object* v_sz_1880_, lean_object* v_i_1881_, lean_object* v_bs_1882_, lean_object* v___y_1883_, lean_object* v___y_1884_, lean_object* v___y_1885_, lean_object* v___y_1886_){
_start:
{
size_t v_sz_boxed_1887_; size_t v_i_boxed_1888_; lean_object* v_res_1889_; 
v_sz_boxed_1887_ = lean_unbox_usize(v_sz_1880_);
lean_dec(v_sz_1880_);
v_i_boxed_1888_ = lean_unbox_usize(v_i_1881_);
lean_dec(v_i_1881_);
v_res_1889_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__3(v_sz_boxed_1887_, v_i_boxed_1888_, v_bs_1882_, v___y_1883_, v___y_1884_, v___y_1885_);
lean_dec(v___y_1885_);
lean_dec_ref(v___y_1884_);
lean_dec(v___y_1883_);
return v_res_1889_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerDecl(lean_object* v_d_1890_, lean_object* v_a_1891_, lean_object* v_a_1892_, lean_object* v_a_1893_){
_start:
{
lean_object* v_toSignature_1895_; lean_object* v_value_1896_; lean_object* v_name_1897_; lean_object* v_type_1898_; lean_object* v_params_1899_; size_t v_sz_1900_; size_t v___x_1901_; lean_object* v___x_1902_; 
v_toSignature_1895_ = lean_ctor_get(v_d_1890_, 0);
lean_inc_ref(v_toSignature_1895_);
v_value_1896_ = lean_ctor_get(v_d_1890_, 1);
lean_inc_ref(v_value_1896_);
lean_dec_ref(v_d_1890_);
v_name_1897_ = lean_ctor_get(v_toSignature_1895_, 0);
lean_inc(v_name_1897_);
v_type_1898_ = lean_ctor_get(v_toSignature_1895_, 2);
lean_inc_ref(v_type_1898_);
v_params_1899_ = lean_ctor_get(v_toSignature_1895_, 3);
lean_inc_ref(v_params_1899_);
lean_dec_ref(v_toSignature_1895_);
v_sz_1900_ = lean_array_size(v_params_1899_);
v___x_1901_ = ((size_t)0ULL);
v___x_1902_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__2___redArg(v_sz_1900_, v___x_1901_, v_params_1899_, v_a_1891_);
if (lean_ptr_tag(v___x_1902_) == 0)
{
lean_object* v_a_1903_; lean_object* v___x_1905_; uint8_t v_isShared_1906_; uint8_t v_isSharedCheck_1967_; 
v_a_1903_ = lean_ctor_get(v___x_1902_, 0);
v_isSharedCheck_1967_ = !lean_is_exclusive(v___x_1902_);
if (v_isSharedCheck_1967_ == 0)
{
v___x_1905_ = v___x_1902_;
v_isShared_1906_ = v_isSharedCheck_1967_;
goto v_resetjp_1904_;
}
else
{
lean_inc(v_a_1903_);
lean_dec(v___x_1902_);
v___x_1905_ = lean_box(0);
v_isShared_1906_ = v_isSharedCheck_1967_;
goto v_resetjp_1904_;
}
v_resetjp_1904_:
{
lean_object* v___x_1907_; 
v___x_1907_ = l_Lean_IR_toIRType(v_type_1898_);
lean_dec_ref(v_type_1898_);
if (lean_ptr_tag(v_value_1896_) == 0)
{
lean_object* v_code_1908_; lean_object* v___x_1910_; uint8_t v_isShared_1911_; uint8_t v_isSharedCheck_1942_; 
lean_del_object(v___x_1905_);
v_code_1908_ = lean_ctor_get(v_value_1896_, 0);
v_isSharedCheck_1942_ = !lean_is_exclusive(v_value_1896_);
if (v_isSharedCheck_1942_ == 0)
{
v___x_1910_ = v_value_1896_;
v_isShared_1911_ = v_isSharedCheck_1942_;
goto v_resetjp_1909_;
}
else
{
lean_inc(v_code_1908_);
lean_dec(v_value_1896_);
v___x_1910_ = lean_box(0);
v_isShared_1911_ = v_isSharedCheck_1942_;
goto v_resetjp_1909_;
}
v_resetjp_1909_:
{
lean_object* v___x_1912_; 
v___x_1912_ = l_Lean_IR_ToIR_lowerCode(v_code_1908_, v_a_1891_, v_a_1892_, v_a_1893_);
if (lean_ptr_tag(v___x_1912_) == 0)
{
lean_object* v_a_1913_; lean_object* v___x_1915_; uint8_t v_isShared_1916_; uint8_t v_isSharedCheck_1933_; 
v_a_1913_ = lean_ctor_get(v___x_1912_, 0);
v_isSharedCheck_1933_ = !lean_is_exclusive(v___x_1912_);
if (v_isSharedCheck_1933_ == 0)
{
v___x_1915_ = v___x_1912_;
v_isShared_1916_ = v_isSharedCheck_1933_;
goto v_resetjp_1914_;
}
else
{
lean_inc(v_a_1913_);
lean_dec(v___x_1912_);
v___x_1915_ = lean_box(0);
v_isShared_1916_ = v_isSharedCheck_1933_;
goto v_resetjp_1914_;
}
v_resetjp_1914_:
{
lean_object* v___x_1917_; lean_object* v_nextJpId_1918_; lean_object* v___x_1919_; lean_object* v___x_1920_; lean_object* v___x_1921_; lean_object* v_nextVarId_1922_; lean_object* v___x_1923_; lean_object* v___x_1924_; lean_object* v___x_1925_; lean_object* v___x_1926_; lean_object* v___x_1928_; 
v___x_1917_ = lean_st_ref_get(v_a_1891_);
v_nextJpId_1918_ = lean_ctor_get(v___x_1917_, 3);
lean_inc(v_nextJpId_1918_);
lean_dec(v___x_1917_);
v___x_1919_ = lean_unsigned_to_nat(1u);
v___x_1920_ = lean_nat_sub(v_nextJpId_1918_, v___x_1919_);
lean_dec(v_nextJpId_1918_);
v___x_1921_ = lean_st_ref_get(v_a_1891_);
v_nextVarId_1922_ = lean_ctor_get(v___x_1921_, 2);
lean_inc(v_nextVarId_1922_);
lean_dec(v___x_1921_);
v___x_1923_ = lean_nat_sub(v_nextVarId_1922_, v___x_1919_);
lean_dec(v_nextVarId_1922_);
v___x_1924_ = lean_box(0);
v___x_1925_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1925_, 0, v___x_1924_);
lean_ctor_set(v___x_1925_, 1, v___x_1920_);
lean_ctor_set(v___x_1925_, 2, v___x_1923_);
v___x_1926_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1926_, 0, v_name_1897_);
lean_ctor_set(v___x_1926_, 1, v_a_1903_);
lean_ctor_set(v___x_1926_, 2, v___x_1907_);
lean_ctor_set(v___x_1926_, 3, v_a_1913_);
lean_ctor_set(v___x_1926_, 4, v___x_1925_);
if (v_isShared_1911_ == 0)
{
lean_ctor_set_tag(v___x_1910_, 1);
lean_ctor_set(v___x_1910_, 0, v___x_1926_);
v___x_1928_ = v___x_1910_;
goto v_reusejp_1927_;
}
else
{
lean_object* v_reuseFailAlloc_1932_; 
v_reuseFailAlloc_1932_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1932_, 0, v___x_1926_);
v___x_1928_ = v_reuseFailAlloc_1932_;
goto v_reusejp_1927_;
}
v_reusejp_1927_:
{
lean_object* v___x_1930_; 
if (v_isShared_1916_ == 0)
{
lean_ctor_set(v___x_1915_, 0, v___x_1928_);
v___x_1930_ = v___x_1915_;
goto v_reusejp_1929_;
}
else
{
lean_object* v_reuseFailAlloc_1931_; 
v_reuseFailAlloc_1931_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1931_, 0, v___x_1928_);
v___x_1930_ = v_reuseFailAlloc_1931_;
goto v_reusejp_1929_;
}
v_reusejp_1929_:
{
return v___x_1930_;
}
}
}
}
else
{
lean_object* v_a_1934_; lean_object* v___x_1936_; uint8_t v_isShared_1937_; uint8_t v_isSharedCheck_1941_; 
lean_del_object(v___x_1910_);
lean_dec(v___x_1907_);
lean_dec(v_a_1903_);
lean_dec(v_name_1897_);
v_a_1934_ = lean_ctor_get(v___x_1912_, 0);
v_isSharedCheck_1941_ = !lean_is_exclusive(v___x_1912_);
if (v_isSharedCheck_1941_ == 0)
{
v___x_1936_ = v___x_1912_;
v_isShared_1937_ = v_isSharedCheck_1941_;
goto v_resetjp_1935_;
}
else
{
lean_inc(v_a_1934_);
lean_dec(v___x_1912_);
v___x_1936_ = lean_box(0);
v_isShared_1937_ = v_isSharedCheck_1941_;
goto v_resetjp_1935_;
}
v_resetjp_1935_:
{
lean_object* v___x_1939_; 
if (v_isShared_1937_ == 0)
{
v___x_1939_ = v___x_1936_;
goto v_reusejp_1938_;
}
else
{
lean_object* v_reuseFailAlloc_1940_; 
v_reuseFailAlloc_1940_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1940_, 0, v_a_1934_);
v___x_1939_ = v_reuseFailAlloc_1940_;
goto v_reusejp_1938_;
}
v_reusejp_1938_:
{
return v___x_1939_;
}
}
}
}
}
else
{
lean_object* v_externAttrData_1943_; lean_object* v___x_1945_; uint8_t v_isShared_1946_; uint8_t v_isSharedCheck_1966_; 
v_externAttrData_1943_ = lean_ctor_get(v_value_1896_, 0);
v_isSharedCheck_1966_ = !lean_is_exclusive(v_value_1896_);
if (v_isSharedCheck_1966_ == 0)
{
v___x_1945_ = v_value_1896_;
v_isShared_1946_ = v_isSharedCheck_1966_;
goto v_resetjp_1944_;
}
else
{
lean_inc(v_externAttrData_1943_);
lean_dec(v_value_1896_);
v___x_1945_ = lean_box(0);
v_isShared_1946_ = v_isSharedCheck_1966_;
goto v_resetjp_1944_;
}
v_resetjp_1944_:
{
uint8_t v___x_1947_; 
v___x_1947_ = l_List_isEmpty___redArg(v_externAttrData_1943_);
if (v___x_1947_ == 0)
{
lean_object* v___x_1948_; lean_object* v___x_1950_; 
v___x_1948_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_1948_, 0, v_name_1897_);
lean_ctor_set(v___x_1948_, 1, v_a_1903_);
lean_ctor_set(v___x_1948_, 2, v___x_1907_);
lean_ctor_set(v___x_1948_, 3, v_externAttrData_1943_);
if (v_isShared_1946_ == 0)
{
lean_ctor_set(v___x_1945_, 0, v___x_1948_);
v___x_1950_ = v___x_1945_;
goto v_reusejp_1949_;
}
else
{
lean_object* v_reuseFailAlloc_1954_; 
v_reuseFailAlloc_1954_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1954_, 0, v___x_1948_);
v___x_1950_ = v_reuseFailAlloc_1954_;
goto v_reusejp_1949_;
}
v_reusejp_1949_:
{
lean_object* v___x_1952_; 
if (v_isShared_1906_ == 0)
{
lean_ctor_set(v___x_1905_, 0, v___x_1950_);
v___x_1952_ = v___x_1905_;
goto v_reusejp_1951_;
}
else
{
lean_object* v_reuseFailAlloc_1953_; 
v_reuseFailAlloc_1953_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1953_, 0, v___x_1950_);
v___x_1952_ = v_reuseFailAlloc_1953_;
goto v_reusejp_1951_;
}
v_reusejp_1951_:
{
return v___x_1952_;
}
}
}
else
{
lean_object* v___x_1955_; lean_object* v___x_1956_; lean_object* v___x_1958_; uint8_t v_isShared_1959_; uint8_t v_isSharedCheck_1964_; 
lean_del_object(v___x_1945_);
lean_dec(v_externAttrData_1943_);
lean_del_object(v___x_1905_);
v___x_1955_ = l_Lean_IR_mkDummyExternDecl(v_name_1897_, v_a_1903_, v___x_1907_);
v___x_1956_ = l_Lean_IR_ToIR_addDecl___redArg(v___x_1955_, v_a_1893_);
v_isSharedCheck_1964_ = !lean_is_exclusive(v___x_1956_);
if (v_isSharedCheck_1964_ == 0)
{
lean_object* v_unused_1965_; 
v_unused_1965_ = lean_ctor_get(v___x_1956_, 0);
lean_dec(v_unused_1965_);
v___x_1958_ = v___x_1956_;
v_isShared_1959_ = v_isSharedCheck_1964_;
goto v_resetjp_1957_;
}
else
{
lean_dec(v___x_1956_);
v___x_1958_ = lean_box(0);
v_isShared_1959_ = v_isSharedCheck_1964_;
goto v_resetjp_1957_;
}
v_resetjp_1957_:
{
lean_object* v___x_1960_; lean_object* v___x_1962_; 
v___x_1960_ = lean_box(0);
if (v_isShared_1959_ == 0)
{
lean_ctor_set(v___x_1958_, 0, v___x_1960_);
v___x_1962_ = v___x_1958_;
goto v_reusejp_1961_;
}
else
{
lean_object* v_reuseFailAlloc_1963_; 
v_reuseFailAlloc_1963_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1963_, 0, v___x_1960_);
v___x_1962_ = v_reuseFailAlloc_1963_;
goto v_reusejp_1961_;
}
v_reusejp_1961_:
{
return v___x_1962_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_1968_; lean_object* v___x_1970_; uint8_t v_isShared_1971_; uint8_t v_isSharedCheck_1975_; 
lean_dec_ref(v_type_1898_);
lean_dec(v_name_1897_);
lean_dec_ref(v_value_1896_);
v_a_1968_ = lean_ctor_get(v___x_1902_, 0);
v_isSharedCheck_1975_ = !lean_is_exclusive(v___x_1902_);
if (v_isSharedCheck_1975_ == 0)
{
v___x_1970_ = v___x_1902_;
v_isShared_1971_ = v_isSharedCheck_1975_;
goto v_resetjp_1969_;
}
else
{
lean_inc(v_a_1968_);
lean_dec(v___x_1902_);
v___x_1970_ = lean_box(0);
v_isShared_1971_ = v_isSharedCheck_1975_;
goto v_resetjp_1969_;
}
v_resetjp_1969_:
{
lean_object* v___x_1973_; 
if (v_isShared_1971_ == 0)
{
v___x_1973_ = v___x_1970_;
goto v_reusejp_1972_;
}
else
{
lean_object* v_reuseFailAlloc_1974_; 
v_reuseFailAlloc_1974_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1974_, 0, v_a_1968_);
v___x_1973_ = v_reuseFailAlloc_1974_;
goto v_reusejp_1972_;
}
v_reusejp_1972_:
{
return v___x_1973_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerDecl___boxed(lean_object* v_d_1976_, lean_object* v_a_1977_, lean_object* v_a_1978_, lean_object* v_a_1979_, lean_object* v_a_1980_){
_start:
{
lean_object* v_res_1981_; 
v_res_1981_ = l_Lean_IR_ToIR_lowerDecl(v_d_1976_, v_a_1977_, v_a_1978_, v_a_1979_);
lean_dec(v_a_1979_);
lean_dec_ref(v_a_1978_);
lean_dec(v_a_1977_);
return v_res_1981_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_IR_toIR_spec__0(lean_object* v_as_1982_, size_t v_sz_1983_, size_t v_i_1984_, lean_object* v_b_1985_, lean_object* v___y_1986_, lean_object* v___y_1987_){
_start:
{
lean_object* v_a_1990_; uint8_t v___x_1994_; 
v___x_1994_ = lean_usize_dec_lt(v_i_1984_, v_sz_1983_);
if (v___x_1994_ == 0)
{
lean_object* v___x_1995_; 
v___x_1995_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1995_, 0, v_b_1985_);
return v___x_1995_;
}
else
{
lean_object* v_a_1996_; lean_object* v___x_1997_; lean_object* v___x_1998_; 
v_a_1996_ = lean_array_uget_borrowed(v_as_1982_, v_i_1984_);
lean_inc(v_a_1996_);
v___x_1997_ = lean_alloc_closure((void*)(l_Lean_IR_ToIR_lowerDecl___boxed), 5, 1);
lean_closure_set(v___x_1997_, 0, v_a_1996_);
v___x_1998_ = l_Lean_IR_ToIR_M_run___redArg(v___x_1997_, v___y_1986_, v___y_1987_);
if (lean_ptr_tag(v___x_1998_) == 0)
{
lean_object* v_a_1999_; 
v_a_1999_ = lean_ctor_get(v___x_1998_, 0);
lean_inc(v_a_1999_);
lean_dec_ref_known(v___x_1998_, 1);
if (lean_obj_tag(v_a_1999_) == 1)
{
lean_object* v_val_2000_; lean_object* v___x_2001_; 
v_val_2000_ = lean_ctor_get(v_a_1999_, 0);
lean_inc(v_val_2000_);
lean_dec_ref_known(v_a_1999_, 1);
v___x_2001_ = lean_array_push(v_b_1985_, v_val_2000_);
v_a_1990_ = v___x_2001_;
goto v___jp_1989_;
}
else
{
lean_dec(v_a_1999_);
v_a_1990_ = v_b_1985_;
goto v___jp_1989_;
}
}
else
{
lean_object* v_a_2002_; lean_object* v___x_2004_; uint8_t v_isShared_2005_; uint8_t v_isSharedCheck_2009_; 
lean_dec_ref(v_b_1985_);
v_a_2002_ = lean_ctor_get(v___x_1998_, 0);
v_isSharedCheck_2009_ = !lean_is_exclusive(v___x_1998_);
if (v_isSharedCheck_2009_ == 0)
{
v___x_2004_ = v___x_1998_;
v_isShared_2005_ = v_isSharedCheck_2009_;
goto v_resetjp_2003_;
}
else
{
lean_inc(v_a_2002_);
lean_dec(v___x_1998_);
v___x_2004_ = lean_box(0);
v_isShared_2005_ = v_isSharedCheck_2009_;
goto v_resetjp_2003_;
}
v_resetjp_2003_:
{
lean_object* v___x_2007_; 
if (v_isShared_2005_ == 0)
{
v___x_2007_ = v___x_2004_;
goto v_reusejp_2006_;
}
else
{
lean_object* v_reuseFailAlloc_2008_; 
v_reuseFailAlloc_2008_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2008_, 0, v_a_2002_);
v___x_2007_ = v_reuseFailAlloc_2008_;
goto v_reusejp_2006_;
}
v_reusejp_2006_:
{
return v___x_2007_;
}
}
}
}
v___jp_1989_:
{
size_t v___x_1991_; size_t v___x_1992_; 
v___x_1991_ = ((size_t)1ULL);
v___x_1992_ = lean_usize_add(v_i_1984_, v___x_1991_);
v_i_1984_ = v___x_1992_;
v_b_1985_ = v_a_1990_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_IR_toIR_spec__0___boxed(lean_object* v_as_2010_, lean_object* v_sz_2011_, lean_object* v_i_2012_, lean_object* v_b_2013_, lean_object* v___y_2014_, lean_object* v___y_2015_, lean_object* v___y_2016_){
_start:
{
size_t v_sz_boxed_2017_; size_t v_i_boxed_2018_; lean_object* v_res_2019_; 
v_sz_boxed_2017_ = lean_unbox_usize(v_sz_2011_);
lean_dec(v_sz_2011_);
v_i_boxed_2018_ = lean_unbox_usize(v_i_2012_);
lean_dec(v_i_2012_);
v_res_2019_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_IR_toIR_spec__0(v_as_2010_, v_sz_boxed_2017_, v_i_boxed_2018_, v_b_2013_, v___y_2014_, v___y_2015_);
lean_dec(v___y_2015_);
lean_dec_ref(v___y_2014_);
lean_dec_ref(v_as_2010_);
return v_res_2019_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_toIR(lean_object* v_decls_2022_, lean_object* v_a_2023_, lean_object* v_a_2024_){
_start:
{
lean_object* v_irDecls_2026_; size_t v_sz_2027_; size_t v___x_2028_; lean_object* v___x_2029_; 
v_irDecls_2026_ = ((lean_object*)(l_Lean_IR_toIR___closed__0));
v_sz_2027_ = lean_array_size(v_decls_2022_);
v___x_2028_ = ((size_t)0ULL);
v___x_2029_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_IR_toIR_spec__0(v_decls_2022_, v_sz_2027_, v___x_2028_, v_irDecls_2026_, v_a_2023_, v_a_2024_);
return v___x_2029_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_toIR___boxed(lean_object* v_decls_2030_, lean_object* v_a_2031_, lean_object* v_a_2032_, lean_object* v_a_2033_){
_start:
{
lean_object* v_res_2034_; 
v_res_2034_ = l_Lean_IR_toIR(v_decls_2030_, v_a_2031_, v_a_2032_);
lean_dec(v_a_2032_);
lean_dec_ref(v_a_2031_);
lean_dec_ref(v_decls_2030_);
return v_res_2034_;
}
}
lean_object* runtime_initialize_Lean_Compiler_IR_CompilerM(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_IR_ToIRType(uint8_t builtin);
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
