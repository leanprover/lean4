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
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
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
if (lean_obj_tag(v___x_16_) == 0)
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
if (lean_obj_tag(v_x_56_) == 0)
{
lean_object* v___x_57_; lean_object* v___x_58_; 
v___x_57_ = lean_obj_once(&l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0_spec__0___closed__3, &l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0_spec__0___closed__3_once, _init_l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0_spec__0___closed__3);
v___x_58_ = l_panic___at___00Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0_spec__0_spec__1(v___x_57_);
return v___x_58_;
}
else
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
if (lean_obj_tag(v_x_115_) == 0)
{
lean_object* v___x_116_; lean_object* v___x_117_; 
v___x_116_ = lean_obj_once(&l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0_spec__0___closed__3, &l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0_spec__0___closed__3_once, _init_l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getFVarValue_spec__0_spec__0___closed__3);
v___x_117_ = l_panic___at___00Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_IR_ToIR_getJoinPointValue_spec__0_spec__0_spec__1(v___x_116_);
return v___x_117_;
}
else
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
if (lean_obj_tag(v_x_171_) == 0)
{
uint8_t v___x_172_; 
v___x_172_ = 0;
return v___x_172_;
}
else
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
if (lean_obj_tag(v_x_182_) == 0)
{
return v_x_181_;
}
else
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
lean_object* v_es_214_; lean_object* v___x_215_; lean_object* v_source_216_; lean_object* v_target_217_; lean_object* v___x_218_; lean_object* v___x_219_; 
v_es_214_ = lean_array_fget(v_source_210_, v_i_209_);
v___x_215_ = lean_box(0);
v_source_216_ = lean_array_fset(v_source_210_, v_i_209_, v___x_215_);
v_target_217_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__1_spec__2_spec__3___redArg(v_target_211_, v_es_214_);
v___x_218_ = lean_unsigned_to_nat(1u);
v___x_219_ = lean_nat_add(v_i_209_, v___x_218_);
lean_dec(v_i_209_);
v_i_209_ = v___x_219_;
v_source_210_ = v_source_216_;
v_target_211_ = v_target_217_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__1___redArg(lean_object* v_data_221_){
_start:
{
lean_object* v___x_222_; lean_object* v___x_223_; lean_object* v_nbuckets_224_; lean_object* v___x_225_; lean_object* v___x_226_; lean_object* v___x_227_; lean_object* v___x_228_; lean_object* v___x_229_; 
v___x_222_ = lean_array_get_size(v_data_221_);
v___x_223_ = lean_unsigned_to_nat(2u);
v_nbuckets_224_ = lean_nat_mul(v___x_222_, v___x_223_);
v___x_225_ = lean_unsigned_to_nat(0u);
v___x_226_ = lean_box(0);
v___x_227_ = lean_mk_array(v_nbuckets_224_, v___x_226_);
v___x_228_ = lean_array_propagate_mark(v_data_221_, v___x_227_);
v___x_229_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__1_spec__2___redArg(v___x_225_, v_data_221_, v___x_228_);
return v___x_229_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0___redArg(lean_object* v_m_230_, lean_object* v_a_231_, lean_object* v_b_232_){
_start:
{
lean_object* v_size_233_; lean_object* v_buckets_234_; lean_object* v___x_235_; uint64_t v___x_236_; uint64_t v___x_237_; uint64_t v___x_238_; uint64_t v_fold_239_; uint64_t v___x_240_; uint64_t v___x_241_; uint64_t v___x_242_; size_t v___x_243_; size_t v___x_244_; size_t v___x_245_; size_t v___x_246_; size_t v___x_247_; lean_object* v_bkt_248_; uint8_t v___x_249_; 
v_size_233_ = lean_ctor_get(v_m_230_, 0);
v_buckets_234_ = lean_ctor_get(v_m_230_, 1);
v___x_235_ = lean_array_get_size(v_buckets_234_);
v___x_236_ = l_Lean_instHashableFVarId_hash(v_a_231_);
v___x_237_ = 32ULL;
v___x_238_ = lean_uint64_shift_right(v___x_236_, v___x_237_);
v_fold_239_ = lean_uint64_xor(v___x_236_, v___x_238_);
v___x_240_ = 16ULL;
v___x_241_ = lean_uint64_shift_right(v_fold_239_, v___x_240_);
v___x_242_ = lean_uint64_xor(v_fold_239_, v___x_241_);
v___x_243_ = lean_uint64_to_usize(v___x_242_);
v___x_244_ = lean_usize_of_nat(v___x_235_);
v___x_245_ = ((size_t)1ULL);
v___x_246_ = lean_usize_sub(v___x_244_, v___x_245_);
v___x_247_ = lean_usize_land(v___x_243_, v___x_246_);
v_bkt_248_ = lean_array_uget_borrowed(v_buckets_234_, v___x_247_);
v___x_249_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__0___redArg(v_a_231_, v_bkt_248_);
if (v___x_249_ == 0)
{
lean_object* v___x_251_; uint8_t v_isShared_252_; uint8_t v_isSharedCheck_270_; 
lean_inc_ref(v_buckets_234_);
lean_inc(v_size_233_);
v_isSharedCheck_270_ = !lean_is_exclusive(v_m_230_);
if (v_isSharedCheck_270_ == 0)
{
lean_object* v_unused_271_; lean_object* v_unused_272_; 
v_unused_271_ = lean_ctor_get(v_m_230_, 1);
lean_dec(v_unused_271_);
v_unused_272_ = lean_ctor_get(v_m_230_, 0);
lean_dec(v_unused_272_);
v___x_251_ = v_m_230_;
v_isShared_252_ = v_isSharedCheck_270_;
goto v_resetjp_250_;
}
else
{
lean_dec(v_m_230_);
v___x_251_ = lean_box(0);
v_isShared_252_ = v_isSharedCheck_270_;
goto v_resetjp_250_;
}
v_resetjp_250_:
{
lean_object* v___x_253_; lean_object* v_size_x27_254_; lean_object* v___x_255_; lean_object* v_buckets_x27_256_; lean_object* v___x_257_; lean_object* v___x_258_; lean_object* v___x_259_; lean_object* v___x_260_; lean_object* v___x_261_; uint8_t v___x_262_; 
v___x_253_ = lean_unsigned_to_nat(1u);
v_size_x27_254_ = lean_nat_add(v_size_233_, v___x_253_);
lean_dec(v_size_233_);
lean_inc(v_bkt_248_);
v___x_255_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_255_, 0, v_a_231_);
lean_ctor_set(v___x_255_, 1, v_b_232_);
lean_ctor_set(v___x_255_, 2, v_bkt_248_);
v_buckets_x27_256_ = lean_array_uset(v_buckets_234_, v___x_247_, v___x_255_);
v___x_257_ = lean_unsigned_to_nat(4u);
v___x_258_ = lean_nat_mul(v_size_x27_254_, v___x_257_);
v___x_259_ = lean_unsigned_to_nat(3u);
v___x_260_ = lean_nat_div(v___x_258_, v___x_259_);
lean_dec(v___x_258_);
v___x_261_ = lean_array_get_size(v_buckets_x27_256_);
v___x_262_ = lean_nat_dec_le(v___x_260_, v___x_261_);
lean_dec(v___x_260_);
if (v___x_262_ == 0)
{
lean_object* v_val_263_; lean_object* v___x_265_; 
v_val_263_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__1___redArg(v_buckets_x27_256_);
if (v_isShared_252_ == 0)
{
lean_ctor_set(v___x_251_, 1, v_val_263_);
lean_ctor_set(v___x_251_, 0, v_size_x27_254_);
v___x_265_ = v___x_251_;
goto v_reusejp_264_;
}
else
{
lean_object* v_reuseFailAlloc_266_; 
v_reuseFailAlloc_266_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_266_, 0, v_size_x27_254_);
lean_ctor_set(v_reuseFailAlloc_266_, 1, v_val_263_);
v___x_265_ = v_reuseFailAlloc_266_;
goto v_reusejp_264_;
}
v_reusejp_264_:
{
return v___x_265_;
}
}
else
{
lean_object* v___x_268_; 
if (v_isShared_252_ == 0)
{
lean_ctor_set(v___x_251_, 1, v_buckets_x27_256_);
lean_ctor_set(v___x_251_, 0, v_size_x27_254_);
v___x_268_ = v___x_251_;
goto v_reusejp_267_;
}
else
{
lean_object* v_reuseFailAlloc_269_; 
v_reuseFailAlloc_269_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_269_, 0, v_size_x27_254_);
lean_ctor_set(v_reuseFailAlloc_269_, 1, v_buckets_x27_256_);
v___x_268_ = v_reuseFailAlloc_269_;
goto v_reusejp_267_;
}
v_reusejp_267_:
{
return v___x_268_;
}
}
}
}
else
{
lean_dec(v_b_232_);
lean_dec(v_a_231_);
return v_m_230_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_bindVar___redArg(lean_object* v_fvarId_273_, lean_object* v_a_274_){
_start:
{
lean_object* v___x_276_; lean_object* v_vars_277_; lean_object* v_joinPoints_278_; lean_object* v_nextVarId_279_; lean_object* v_nextJpId_280_; lean_object* v___x_282_; uint8_t v_isShared_283_; uint8_t v_isSharedCheck_293_; 
v___x_276_ = lean_st_ref_take(v_a_274_);
v_vars_277_ = lean_ctor_get(v___x_276_, 0);
v_joinPoints_278_ = lean_ctor_get(v___x_276_, 1);
v_nextVarId_279_ = lean_ctor_get(v___x_276_, 2);
v_nextJpId_280_ = lean_ctor_get(v___x_276_, 3);
v_isSharedCheck_293_ = !lean_is_exclusive(v___x_276_);
if (v_isSharedCheck_293_ == 0)
{
v___x_282_ = v___x_276_;
v_isShared_283_ = v_isSharedCheck_293_;
goto v_resetjp_281_;
}
else
{
lean_inc(v_nextJpId_280_);
lean_inc(v_nextVarId_279_);
lean_inc(v_joinPoints_278_);
lean_inc(v_vars_277_);
lean_dec(v___x_276_);
v___x_282_ = lean_box(0);
v_isShared_283_ = v_isSharedCheck_293_;
goto v_resetjp_281_;
}
v_resetjp_281_:
{
lean_object* v___x_284_; lean_object* v___x_285_; lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v___x_289_; 
lean_inc(v_nextVarId_279_);
v___x_284_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_284_, 0, v_nextVarId_279_);
v___x_285_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0___redArg(v_vars_277_, v_fvarId_273_, v___x_284_);
v___x_286_ = lean_unsigned_to_nat(1u);
v___x_287_ = lean_nat_add(v_nextVarId_279_, v___x_286_);
if (v_isShared_283_ == 0)
{
lean_ctor_set(v___x_282_, 2, v___x_287_);
lean_ctor_set(v___x_282_, 0, v___x_285_);
v___x_289_ = v___x_282_;
goto v_reusejp_288_;
}
else
{
lean_object* v_reuseFailAlloc_292_; 
v_reuseFailAlloc_292_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_292_, 0, v___x_285_);
lean_ctor_set(v_reuseFailAlloc_292_, 1, v_joinPoints_278_);
lean_ctor_set(v_reuseFailAlloc_292_, 2, v___x_287_);
lean_ctor_set(v_reuseFailAlloc_292_, 3, v_nextJpId_280_);
v___x_289_ = v_reuseFailAlloc_292_;
goto v_reusejp_288_;
}
v_reusejp_288_:
{
lean_object* v___x_290_; lean_object* v___x_291_; 
v___x_290_ = lean_st_ref_put(v_a_274_, v___x_289_);
v___x_291_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_291_, 0, v_nextVarId_279_);
return v___x_291_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_bindVar___redArg___boxed(lean_object* v_fvarId_294_, lean_object* v_a_295_, lean_object* v_a_296_){
_start:
{
lean_object* v_res_297_; 
v_res_297_ = l_Lean_IR_ToIR_bindVar___redArg(v_fvarId_294_, v_a_295_);
lean_dec(v_a_295_);
return v_res_297_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_bindVar(lean_object* v_fvarId_298_, lean_object* v_a_299_, lean_object* v_a_300_, lean_object* v_a_301_){
_start:
{
lean_object* v___x_303_; 
v___x_303_ = l_Lean_IR_ToIR_bindVar___redArg(v_fvarId_298_, v_a_299_);
return v___x_303_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_bindVar___boxed(lean_object* v_fvarId_304_, lean_object* v_a_305_, lean_object* v_a_306_, lean_object* v_a_307_, lean_object* v_a_308_){
_start:
{
lean_object* v_res_309_; 
v_res_309_ = l_Lean_IR_ToIR_bindVar(v_fvarId_304_, v_a_305_, v_a_306_, v_a_307_);
lean_dec(v_a_307_);
lean_dec_ref(v_a_306_);
lean_dec(v_a_305_);
return v_res_309_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0(lean_object* v_00_u03b2_310_, lean_object* v_m_311_, lean_object* v_a_312_, lean_object* v_b_313_){
_start:
{
lean_object* v___x_314_; 
v___x_314_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0___redArg(v_m_311_, v_a_312_, v_b_313_);
return v___x_314_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__0(lean_object* v_00_u03b2_315_, lean_object* v_a_316_, lean_object* v_x_317_){
_start:
{
uint8_t v___x_318_; 
v___x_318_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__0___redArg(v_a_316_, v_x_317_);
return v___x_318_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__0___boxed(lean_object* v_00_u03b2_319_, lean_object* v_a_320_, lean_object* v_x_321_){
_start:
{
uint8_t v_res_322_; lean_object* v_r_323_; 
v_res_322_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__0(v_00_u03b2_319_, v_a_320_, v_x_321_);
lean_dec(v_x_321_);
lean_dec(v_a_320_);
v_r_323_ = lean_box(v_res_322_);
return v_r_323_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__1(lean_object* v_00_u03b2_324_, lean_object* v_data_325_){
_start:
{
lean_object* v___x_326_; 
v___x_326_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__1___redArg(v_data_325_);
return v___x_326_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_327_, lean_object* v_i_328_, lean_object* v_source_329_, lean_object* v_target_330_){
_start:
{
lean_object* v___x_331_; 
v___x_331_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__1_spec__2___redArg(v_i_328_, v_source_329_, v_target_330_);
return v___x_331_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_332_, lean_object* v_x_333_, lean_object* v_x_334_){
_start:
{
lean_object* v___x_335_; 
v___x_335_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0_spec__1_spec__2_spec__3___redArg(v_x_333_, v_x_334_);
return v___x_335_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_bindJoinPoint___redArg(lean_object* v_fvarId_336_, lean_object* v_a_337_){
_start:
{
lean_object* v___x_339_; lean_object* v_vars_340_; lean_object* v_joinPoints_341_; lean_object* v_nextVarId_342_; lean_object* v_nextJpId_343_; lean_object* v___x_345_; uint8_t v_isShared_346_; uint8_t v_isSharedCheck_355_; 
v___x_339_ = lean_st_ref_take(v_a_337_);
v_vars_340_ = lean_ctor_get(v___x_339_, 0);
v_joinPoints_341_ = lean_ctor_get(v___x_339_, 1);
v_nextVarId_342_ = lean_ctor_get(v___x_339_, 2);
v_nextJpId_343_ = lean_ctor_get(v___x_339_, 3);
v_isSharedCheck_355_ = !lean_is_exclusive(v___x_339_);
if (v_isSharedCheck_355_ == 0)
{
v___x_345_ = v___x_339_;
v_isShared_346_ = v_isSharedCheck_355_;
goto v_resetjp_344_;
}
else
{
lean_inc(v_nextJpId_343_);
lean_inc(v_nextVarId_342_);
lean_inc(v_joinPoints_341_);
lean_inc(v_vars_340_);
lean_dec(v___x_339_);
v___x_345_ = lean_box(0);
v_isShared_346_ = v_isSharedCheck_355_;
goto v_resetjp_344_;
}
v_resetjp_344_:
{
lean_object* v___x_347_; lean_object* v___x_348_; lean_object* v___x_349_; lean_object* v___x_351_; 
lean_inc(v_nextJpId_343_);
v___x_347_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0___redArg(v_joinPoints_341_, v_fvarId_336_, v_nextJpId_343_);
v___x_348_ = lean_unsigned_to_nat(1u);
v___x_349_ = lean_nat_add(v_nextJpId_343_, v___x_348_);
if (v_isShared_346_ == 0)
{
lean_ctor_set(v___x_345_, 3, v___x_349_);
lean_ctor_set(v___x_345_, 1, v___x_347_);
v___x_351_ = v___x_345_;
goto v_reusejp_350_;
}
else
{
lean_object* v_reuseFailAlloc_354_; 
v_reuseFailAlloc_354_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_354_, 0, v_vars_340_);
lean_ctor_set(v_reuseFailAlloc_354_, 1, v___x_347_);
lean_ctor_set(v_reuseFailAlloc_354_, 2, v_nextVarId_342_);
lean_ctor_set(v_reuseFailAlloc_354_, 3, v___x_349_);
v___x_351_ = v_reuseFailAlloc_354_;
goto v_reusejp_350_;
}
v_reusejp_350_:
{
lean_object* v___x_352_; lean_object* v___x_353_; 
v___x_352_ = lean_st_ref_put(v_a_337_, v___x_351_);
v___x_353_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_353_, 0, v_nextJpId_343_);
return v___x_353_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_bindJoinPoint___redArg___boxed(lean_object* v_fvarId_356_, lean_object* v_a_357_, lean_object* v_a_358_){
_start:
{
lean_object* v_res_359_; 
v_res_359_ = l_Lean_IR_ToIR_bindJoinPoint___redArg(v_fvarId_356_, v_a_357_);
lean_dec(v_a_357_);
return v_res_359_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_bindJoinPoint(lean_object* v_fvarId_360_, lean_object* v_a_361_, lean_object* v_a_362_, lean_object* v_a_363_){
_start:
{
lean_object* v___x_365_; 
v___x_365_ = l_Lean_IR_ToIR_bindJoinPoint___redArg(v_fvarId_360_, v_a_361_);
return v___x_365_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_bindJoinPoint___boxed(lean_object* v_fvarId_366_, lean_object* v_a_367_, lean_object* v_a_368_, lean_object* v_a_369_, lean_object* v_a_370_){
_start:
{
lean_object* v_res_371_; 
v_res_371_ = l_Lean_IR_ToIR_bindJoinPoint(v_fvarId_366_, v_a_367_, v_a_368_, v_a_369_);
lean_dec(v_a_369_);
lean_dec_ref(v_a_368_);
lean_dec(v_a_367_);
return v_res_371_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_bindErased___redArg(lean_object* v_fvarId_372_, lean_object* v_a_373_){
_start:
{
lean_object* v___x_375_; lean_object* v_vars_376_; lean_object* v_joinPoints_377_; lean_object* v_nextVarId_378_; lean_object* v_nextJpId_379_; lean_object* v___x_381_; uint8_t v_isShared_382_; uint8_t v_isSharedCheck_391_; 
v___x_375_ = lean_st_ref_take(v_a_373_);
v_vars_376_ = lean_ctor_get(v___x_375_, 0);
v_joinPoints_377_ = lean_ctor_get(v___x_375_, 1);
v_nextVarId_378_ = lean_ctor_get(v___x_375_, 2);
v_nextJpId_379_ = lean_ctor_get(v___x_375_, 3);
v_isSharedCheck_391_ = !lean_is_exclusive(v___x_375_);
if (v_isSharedCheck_391_ == 0)
{
v___x_381_ = v___x_375_;
v_isShared_382_ = v_isSharedCheck_391_;
goto v_resetjp_380_;
}
else
{
lean_inc(v_nextJpId_379_);
lean_inc(v_nextVarId_378_);
lean_inc(v_joinPoints_377_);
lean_inc(v_vars_376_);
lean_dec(v___x_375_);
v___x_381_ = lean_box(0);
v_isShared_382_ = v_isSharedCheck_391_;
goto v_resetjp_380_;
}
v_resetjp_380_:
{
lean_object* v___x_383_; lean_object* v___x_384_; lean_object* v___x_385_; lean_object* v___x_387_; 
v___x_383_ = lean_box(0);
v___x_384_ = lean_box(1);
v___x_385_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_IR_ToIR_bindVar_spec__0___redArg(v_vars_376_, v_fvarId_372_, v___x_384_);
if (v_isShared_382_ == 0)
{
lean_ctor_set(v___x_381_, 0, v___x_385_);
v___x_387_ = v___x_381_;
goto v_reusejp_386_;
}
else
{
lean_object* v_reuseFailAlloc_390_; 
v_reuseFailAlloc_390_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_390_, 0, v___x_385_);
lean_ctor_set(v_reuseFailAlloc_390_, 1, v_joinPoints_377_);
lean_ctor_set(v_reuseFailAlloc_390_, 2, v_nextVarId_378_);
lean_ctor_set(v_reuseFailAlloc_390_, 3, v_nextJpId_379_);
v___x_387_ = v_reuseFailAlloc_390_;
goto v_reusejp_386_;
}
v_reusejp_386_:
{
lean_object* v___x_388_; lean_object* v___x_389_; 
v___x_388_ = lean_st_ref_put(v_a_373_, v___x_387_);
v___x_389_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_389_, 0, v___x_383_);
return v___x_389_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_bindErased___redArg___boxed(lean_object* v_fvarId_392_, lean_object* v_a_393_, lean_object* v_a_394_){
_start:
{
lean_object* v_res_395_; 
v_res_395_ = l_Lean_IR_ToIR_bindErased___redArg(v_fvarId_392_, v_a_393_);
lean_dec(v_a_393_);
return v_res_395_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_bindErased(lean_object* v_fvarId_396_, lean_object* v_a_397_, lean_object* v_a_398_, lean_object* v_a_399_){
_start:
{
lean_object* v___x_401_; 
v___x_401_ = l_Lean_IR_ToIR_bindErased___redArg(v_fvarId_396_, v_a_397_);
return v___x_401_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_bindErased___boxed(lean_object* v_fvarId_402_, lean_object* v_a_403_, lean_object* v_a_404_, lean_object* v_a_405_, lean_object* v_a_406_){
_start:
{
lean_object* v_res_407_; 
v_res_407_ = l_Lean_IR_ToIR_bindErased(v_fvarId_402_, v_a_403_, v_a_404_, v_a_405_);
lean_dec(v_a_405_);
lean_dec_ref(v_a_404_);
lean_dec(v_a_403_);
return v_res_407_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_addDecl___redArg___lam__0(lean_object* v_addEntryFn_408_, lean_object* v_d_409_, lean_object* v_s_410_){
_start:
{
lean_object* v_importedEntries_411_; lean_object* v_state_412_; lean_object* v___x_414_; uint8_t v_isShared_415_; uint8_t v_isSharedCheck_420_; 
v_importedEntries_411_ = lean_ctor_get(v_s_410_, 0);
v_state_412_ = lean_ctor_get(v_s_410_, 1);
v_isSharedCheck_420_ = !lean_is_exclusive(v_s_410_);
if (v_isSharedCheck_420_ == 0)
{
v___x_414_ = v_s_410_;
v_isShared_415_ = v_isSharedCheck_420_;
goto v_resetjp_413_;
}
else
{
lean_inc(v_state_412_);
lean_inc(v_importedEntries_411_);
lean_dec(v_s_410_);
v___x_414_ = lean_box(0);
v_isShared_415_ = v_isSharedCheck_420_;
goto v_resetjp_413_;
}
v_resetjp_413_:
{
lean_object* v_state_416_; lean_object* v___x_418_; 
v_state_416_ = lean_apply_2(v_addEntryFn_408_, v_state_412_, v_d_409_);
if (v_isShared_415_ == 0)
{
lean_ctor_set(v___x_414_, 1, v_state_416_);
v___x_418_ = v___x_414_;
goto v_reusejp_417_;
}
else
{
lean_object* v_reuseFailAlloc_419_; 
v_reuseFailAlloc_419_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_419_, 0, v_importedEntries_411_);
lean_ctor_set(v_reuseFailAlloc_419_, 1, v_state_416_);
v___x_418_ = v_reuseFailAlloc_419_;
goto v_reusejp_417_;
}
v_reusejp_417_:
{
return v___x_418_;
}
}
}
}
static lean_object* _init_l_Lean_IR_ToIR_addDecl___redArg___closed__0(void){
_start:
{
lean_object* v___x_421_; 
v___x_421_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_421_;
}
}
static lean_object* _init_l_Lean_IR_ToIR_addDecl___redArg___closed__1(void){
_start:
{
lean_object* v___x_422_; lean_object* v___x_423_; 
v___x_422_ = lean_obj_once(&l_Lean_IR_ToIR_addDecl___redArg___closed__0, &l_Lean_IR_ToIR_addDecl___redArg___closed__0_once, _init_l_Lean_IR_ToIR_addDecl___redArg___closed__0);
v___x_423_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_423_, 0, v___x_422_);
return v___x_423_;
}
}
static lean_object* _init_l_Lean_IR_ToIR_addDecl___redArg___closed__2(void){
_start:
{
lean_object* v___x_424_; lean_object* v___x_425_; 
v___x_424_ = lean_obj_once(&l_Lean_IR_ToIR_addDecl___redArg___closed__1, &l_Lean_IR_ToIR_addDecl___redArg___closed__1_once, _init_l_Lean_IR_ToIR_addDecl___redArg___closed__1);
v___x_425_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_425_, 0, v___x_424_);
lean_ctor_set(v___x_425_, 1, v___x_424_);
return v___x_425_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_addDecl___redArg(lean_object* v_d_426_, lean_object* v_a_427_){
_start:
{
lean_object* v___x_429_; lean_object* v_env_430_; lean_object* v_nextMacroScope_431_; lean_object* v_ngen_432_; lean_object* v_auxDeclNGen_433_; lean_object* v_traceState_434_; lean_object* v_recordedDeps_435_; lean_object* v_messages_436_; lean_object* v_infoState_437_; lean_object* v_snapshotTasks_438_; lean_object* v___x_440_; uint8_t v_isShared_441_; uint8_t v_isSharedCheck_462_; 
v___x_429_ = lean_st_ref_take(v_a_427_);
v_env_430_ = lean_ctor_get(v___x_429_, 0);
v_nextMacroScope_431_ = lean_ctor_get(v___x_429_, 1);
v_ngen_432_ = lean_ctor_get(v___x_429_, 2);
v_auxDeclNGen_433_ = lean_ctor_get(v___x_429_, 3);
v_traceState_434_ = lean_ctor_get(v___x_429_, 4);
v_recordedDeps_435_ = lean_ctor_get(v___x_429_, 6);
v_messages_436_ = lean_ctor_get(v___x_429_, 7);
v_infoState_437_ = lean_ctor_get(v___x_429_, 8);
v_snapshotTasks_438_ = lean_ctor_get(v___x_429_, 9);
v_isSharedCheck_462_ = !lean_is_exclusive(v___x_429_);
if (v_isSharedCheck_462_ == 0)
{
lean_object* v_unused_463_; 
v_unused_463_ = lean_ctor_get(v___x_429_, 5);
lean_dec(v_unused_463_);
v___x_440_ = v___x_429_;
v_isShared_441_ = v_isSharedCheck_462_;
goto v_resetjp_439_;
}
else
{
lean_inc(v_snapshotTasks_438_);
lean_inc(v_infoState_437_);
lean_inc(v_messages_436_);
lean_inc(v_recordedDeps_435_);
lean_inc(v_traceState_434_);
lean_inc(v_auxDeclNGen_433_);
lean_inc(v_ngen_432_);
lean_inc(v_nextMacroScope_431_);
lean_inc(v_env_430_);
lean_dec(v___x_429_);
v___x_440_ = lean_box(0);
v_isShared_441_ = v_isSharedCheck_462_;
goto v_resetjp_439_;
}
v_resetjp_439_:
{
lean_object* v___x_442_; lean_object* v_toEnvExtension_443_; lean_object* v_addEntryFn_444_; lean_object* v_asyncMode_445_; uint8_t v_logWrites_446_; lean_object* v___x_447_; lean_object* v___y_449_; lean_object* v___f_456_; lean_object* v___x_457_; uint8_t v___x_458_; 
v___x_442_ = l_Lean_IR_declMapExt;
v_toEnvExtension_443_ = lean_ctor_get(v___x_442_, 0);
v_addEntryFn_444_ = lean_ctor_get(v___x_442_, 3);
v_asyncMode_445_ = lean_ctor_get(v_toEnvExtension_443_, 2);
v_logWrites_446_ = lean_ctor_get_uint8(v_toEnvExtension_443_, sizeof(void*)*6);
v___x_447_ = lean_box(0);
lean_inc(v_addEntryFn_444_);
v___f_456_ = lean_alloc_closure((void*)(l_Lean_IR_ToIR_addDecl___redArg___lam__0), 3, 2);
lean_closure_set(v___f_456_, 0, v_addEntryFn_444_);
lean_closure_set(v___f_456_, 1, v_d_426_);
v___x_457_ = lean_box(0);
v___x_458_ = 1;
if (v_logWrites_446_ == 0)
{
lean_object* v___x_459_; 
lean_inc_ref(v_toEnvExtension_443_);
v___x_459_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_443_, v_env_430_, v___f_456_, v_asyncMode_445_, v___x_457_, v___x_458_);
v___y_449_ = v___x_459_;
goto v___jp_448_;
}
else
{
lean_object* v___x_460_; lean_object* v___x_461_; 
lean_inc_ref_n(v_toEnvExtension_443_, 2);
v___x_460_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_443_, v_env_430_);
lean_dec_ref(v_env_430_);
v___x_461_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_443_, v___x_460_, v___f_456_, v_asyncMode_445_, v___x_457_, v___x_458_);
v___y_449_ = v___x_461_;
goto v___jp_448_;
}
v___jp_448_:
{
lean_object* v___x_450_; lean_object* v___x_452_; 
v___x_450_ = lean_obj_once(&l_Lean_IR_ToIR_addDecl___redArg___closed__2, &l_Lean_IR_ToIR_addDecl___redArg___closed__2_once, _init_l_Lean_IR_ToIR_addDecl___redArg___closed__2);
if (v_isShared_441_ == 0)
{
lean_ctor_set(v___x_440_, 5, v___x_450_);
lean_ctor_set(v___x_440_, 0, v___y_449_);
v___x_452_ = v___x_440_;
goto v_reusejp_451_;
}
else
{
lean_object* v_reuseFailAlloc_455_; 
v_reuseFailAlloc_455_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_455_, 0, v___y_449_);
lean_ctor_set(v_reuseFailAlloc_455_, 1, v_nextMacroScope_431_);
lean_ctor_set(v_reuseFailAlloc_455_, 2, v_ngen_432_);
lean_ctor_set(v_reuseFailAlloc_455_, 3, v_auxDeclNGen_433_);
lean_ctor_set(v_reuseFailAlloc_455_, 4, v_traceState_434_);
lean_ctor_set(v_reuseFailAlloc_455_, 5, v___x_450_);
lean_ctor_set(v_reuseFailAlloc_455_, 6, v_recordedDeps_435_);
lean_ctor_set(v_reuseFailAlloc_455_, 7, v_messages_436_);
lean_ctor_set(v_reuseFailAlloc_455_, 8, v_infoState_437_);
lean_ctor_set(v_reuseFailAlloc_455_, 9, v_snapshotTasks_438_);
v___x_452_ = v_reuseFailAlloc_455_;
goto v_reusejp_451_;
}
v_reusejp_451_:
{
lean_object* v___x_453_; lean_object* v___x_454_; 
v___x_453_ = lean_st_ref_put(v_a_427_, v___x_452_);
v___x_454_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_454_, 0, v___x_447_);
return v___x_454_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_addDecl___redArg___boxed(lean_object* v_d_464_, lean_object* v_a_465_, lean_object* v_a_466_){
_start:
{
lean_object* v_res_467_; 
v_res_467_ = l_Lean_IR_ToIR_addDecl___redArg(v_d_464_, v_a_465_);
lean_dec(v_a_465_);
return v_res_467_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_addDecl(lean_object* v_d_468_, lean_object* v_a_469_, lean_object* v_a_470_, lean_object* v_a_471_){
_start:
{
lean_object* v___x_473_; 
v___x_473_ = l_Lean_IR_ToIR_addDecl___redArg(v_d_468_, v_a_471_);
return v___x_473_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_addDecl___boxed(lean_object* v_d_474_, lean_object* v_a_475_, lean_object* v_a_476_, lean_object* v_a_477_, lean_object* v_a_478_){
_start:
{
lean_object* v_res_479_; 
v_res_479_ = l_Lean_IR_ToIR_addDecl(v_d_474_, v_a_475_, v_a_476_, v_a_477_);
lean_dec(v_a_477_);
lean_dec_ref(v_a_476_);
lean_dec(v_a_475_);
return v_res_479_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_getDeclModule___redArg(lean_object* v_fn_480_, lean_object* v_a_481_){
_start:
{
lean_object* v___x_483_; lean_object* v___x_484_; lean_object* v_env_485_; lean_object* v___x_486_; 
v___x_483_ = lean_box(0);
v___x_484_ = lean_st_ref_get(v_a_481_);
v_env_485_ = lean_ctor_get(v___x_484_, 0);
lean_inc_ref(v_env_485_);
lean_dec(v___x_484_);
v___x_486_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_485_, v_fn_480_);
if (lean_obj_tag(v___x_486_) == 0)
{
lean_object* v___x_487_; lean_object* v___x_488_; 
v___x_487_ = l_Lean_Environment_mainModule(v_env_485_);
lean_dec_ref(v_env_485_);
v___x_488_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_488_, 0, v___x_487_);
return v___x_488_;
}
else
{
lean_object* v_val_489_; lean_object* v___x_491_; uint8_t v_isShared_492_; uint8_t v_isSharedCheck_499_; 
v_val_489_ = lean_ctor_get(v___x_486_, 0);
v_isSharedCheck_499_ = !lean_is_exclusive(v___x_486_);
if (v_isSharedCheck_499_ == 0)
{
v___x_491_ = v___x_486_;
v_isShared_492_ = v_isSharedCheck_499_;
goto v_resetjp_490_;
}
else
{
lean_inc(v_val_489_);
lean_dec(v___x_486_);
v___x_491_ = lean_box(0);
v_isShared_492_ = v_isSharedCheck_499_;
goto v_resetjp_490_;
}
v_resetjp_490_:
{
lean_object* v___x_493_; lean_object* v_moduleNames_494_; lean_object* v___x_495_; lean_object* v___x_497_; 
v___x_493_ = l_Lean_Environment_header(v_env_485_);
lean_dec_ref(v_env_485_);
v_moduleNames_494_ = lean_ctor_get(v___x_493_, 4);
lean_inc_ref(v_moduleNames_494_);
lean_dec_ref(v___x_493_);
v___x_495_ = lean_array_get(v___x_483_, v_moduleNames_494_, v_val_489_);
lean_dec(v_val_489_);
lean_dec_ref(v_moduleNames_494_);
if (v_isShared_492_ == 0)
{
lean_ctor_set_tag(v___x_491_, 0);
lean_ctor_set(v___x_491_, 0, v___x_495_);
v___x_497_ = v___x_491_;
goto v_reusejp_496_;
}
else
{
lean_object* v_reuseFailAlloc_498_; 
v_reuseFailAlloc_498_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_498_, 0, v___x_495_);
v___x_497_ = v_reuseFailAlloc_498_;
goto v_reusejp_496_;
}
v_reusejp_496_:
{
return v___x_497_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_getDeclModule___redArg___boxed(lean_object* v_fn_500_, lean_object* v_a_501_, lean_object* v_a_502_){
_start:
{
lean_object* v_res_503_; 
v_res_503_ = l_Lean_IR_ToIR_getDeclModule___redArg(v_fn_500_, v_a_501_);
lean_dec(v_a_501_);
lean_dec(v_fn_500_);
return v_res_503_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_getDeclModule(lean_object* v_fn_504_, lean_object* v_a_505_, lean_object* v_a_506_, lean_object* v_a_507_){
_start:
{
lean_object* v___x_509_; 
v___x_509_ = l_Lean_IR_ToIR_getDeclModule___redArg(v_fn_504_, v_a_507_);
return v___x_509_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_getDeclModule___boxed(lean_object* v_fn_510_, lean_object* v_a_511_, lean_object* v_a_512_, lean_object* v_a_513_, lean_object* v_a_514_){
_start:
{
lean_object* v_res_515_; 
v_res_515_ = l_Lean_IR_ToIR_getDeclModule(v_fn_510_, v_a_511_, v_a_512_, v_a_513_);
lean_dec(v_a_513_);
lean_dec_ref(v_a_512_);
lean_dec(v_a_511_);
lean_dec(v_fn_510_);
return v_res_515_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLitValue(lean_object* v_v_516_){
_start:
{
switch(lean_obj_tag(v_v_516_))
{
case 0:
{
lean_object* v_val_517_; lean_object* v___x_519_; uint8_t v_isShared_520_; uint8_t v_isSharedCheck_531_; 
v_val_517_ = lean_ctor_get(v_v_516_, 0);
v_isSharedCheck_531_ = !lean_is_exclusive(v_v_516_);
if (v_isSharedCheck_531_ == 0)
{
v___x_519_ = v_v_516_;
v_isShared_520_ = v_isSharedCheck_531_;
goto v_resetjp_518_;
}
else
{
lean_inc(v_val_517_);
lean_dec(v_v_516_);
v___x_519_ = lean_box(0);
v_isShared_520_ = v_isSharedCheck_531_;
goto v_resetjp_518_;
}
v_resetjp_518_:
{
lean_object* v___y_522_; lean_object* v___x_527_; uint8_t v___x_528_; 
v___x_527_ = lean_uint64_to_nat(4294967296ULL);
v___x_528_ = lean_nat_dec_lt(v_val_517_, v___x_527_);
lean_dec(v___x_527_);
if (v___x_528_ == 0)
{
lean_object* v___x_529_; 
v___x_529_ = lean_box(8);
v___y_522_ = v___x_529_;
goto v___jp_521_;
}
else
{
lean_object* v___x_530_; 
v___x_530_ = lean_box(12);
v___y_522_ = v___x_530_;
goto v___jp_521_;
}
v___jp_521_:
{
lean_object* v___x_524_; 
if (v_isShared_520_ == 0)
{
v___x_524_ = v___x_519_;
goto v_reusejp_523_;
}
else
{
lean_object* v_reuseFailAlloc_526_; 
v_reuseFailAlloc_526_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_526_, 0, v_val_517_);
v___x_524_ = v_reuseFailAlloc_526_;
goto v_reusejp_523_;
}
v_reusejp_523_:
{
lean_object* v___x_525_; 
lean_inc(v___y_522_);
v___x_525_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_525_, 0, v___x_524_);
lean_ctor_set(v___x_525_, 1, v___y_522_);
return v___x_525_;
}
}
}
}
case 1:
{
lean_object* v_val_532_; lean_object* v___x_534_; uint8_t v_isShared_535_; uint8_t v_isSharedCheck_541_; 
v_val_532_ = lean_ctor_get(v_v_516_, 0);
v_isSharedCheck_541_ = !lean_is_exclusive(v_v_516_);
if (v_isSharedCheck_541_ == 0)
{
v___x_534_ = v_v_516_;
v_isShared_535_ = v_isSharedCheck_541_;
goto v_resetjp_533_;
}
else
{
lean_inc(v_val_532_);
lean_dec(v_v_516_);
v___x_534_ = lean_box(0);
v_isShared_535_ = v_isSharedCheck_541_;
goto v_resetjp_533_;
}
v_resetjp_533_:
{
lean_object* v___x_537_; 
if (v_isShared_535_ == 0)
{
v___x_537_ = v___x_534_;
goto v_reusejp_536_;
}
else
{
lean_object* v_reuseFailAlloc_540_; 
v_reuseFailAlloc_540_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_540_, 0, v_val_532_);
v___x_537_ = v_reuseFailAlloc_540_;
goto v_reusejp_536_;
}
v_reusejp_536_:
{
lean_object* v___x_538_; lean_object* v___x_539_; 
v___x_538_ = lean_box(7);
v___x_539_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_539_, 0, v___x_537_);
lean_ctor_set(v___x_539_, 1, v___x_538_);
return v___x_539_;
}
}
}
case 2:
{
uint8_t v_val_542_; lean_object* v___x_543_; lean_object* v___x_544_; lean_object* v___x_545_; lean_object* v___x_546_; 
v_val_542_ = lean_ctor_get_uint8(v_v_516_, 0);
lean_dec_ref_known(v_v_516_, 0);
v___x_543_ = lean_uint8_to_nat(v_val_542_);
v___x_544_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_544_, 0, v___x_543_);
v___x_545_ = lean_box(1);
v___x_546_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_546_, 0, v___x_544_);
lean_ctor_set(v___x_546_, 1, v___x_545_);
return v___x_546_;
}
case 3:
{
uint16_t v_val_547_; lean_object* v___x_548_; lean_object* v___x_549_; lean_object* v___x_550_; lean_object* v___x_551_; 
v_val_547_ = lean_ctor_get_uint16(v_v_516_, 0);
lean_dec_ref_known(v_v_516_, 0);
v___x_548_ = lean_uint16_to_nat(v_val_547_);
v___x_549_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_549_, 0, v___x_548_);
v___x_550_ = lean_box(2);
v___x_551_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_551_, 0, v___x_549_);
lean_ctor_set(v___x_551_, 1, v___x_550_);
return v___x_551_;
}
case 4:
{
uint32_t v_val_552_; lean_object* v___x_553_; lean_object* v___x_554_; lean_object* v___x_555_; lean_object* v___x_556_; 
v_val_552_ = lean_ctor_get_uint32(v_v_516_, 0);
lean_dec_ref_known(v_v_516_, 0);
v___x_553_ = lean_uint32_to_nat(v_val_552_);
v___x_554_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_554_, 0, v___x_553_);
v___x_555_ = lean_box(3);
v___x_556_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_556_, 0, v___x_554_);
lean_ctor_set(v___x_556_, 1, v___x_555_);
return v___x_556_;
}
case 5:
{
uint64_t v_val_557_; lean_object* v___x_558_; lean_object* v___x_559_; lean_object* v___x_560_; lean_object* v___x_561_; 
v_val_557_ = lean_ctor_get_uint64(v_v_516_, 0);
lean_dec_ref_known(v_v_516_, 0);
v___x_558_ = lean_uint64_to_nat(v_val_557_);
v___x_559_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_559_, 0, v___x_558_);
v___x_560_ = lean_box(4);
v___x_561_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_561_, 0, v___x_559_);
lean_ctor_set(v___x_561_, 1, v___x_560_);
return v___x_561_;
}
case 6:
{
uint64_t v_val_562_; lean_object* v___x_563_; lean_object* v___x_564_; lean_object* v___x_565_; lean_object* v___x_566_; 
v_val_562_ = lean_ctor_get_uint64(v_v_516_, 0);
lean_dec_ref_known(v_v_516_, 0);
v___x_563_ = lean_uint64_to_nat(v_val_562_);
v___x_564_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_564_, 0, v___x_563_);
v___x_565_ = lean_box(5);
v___x_566_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_566_, 0, v___x_564_);
lean_ctor_set(v___x_566_, 1, v___x_565_);
return v___x_566_;
}
case 7:
{
lean_object* v_val_567_; lean_object* v___x_569_; uint8_t v_isShared_570_; uint8_t v_isSharedCheck_576_; 
v_val_567_ = lean_ctor_get(v_v_516_, 0);
v_isSharedCheck_576_ = !lean_is_exclusive(v_v_516_);
if (v_isSharedCheck_576_ == 0)
{
v___x_569_ = v_v_516_;
v_isShared_570_ = v_isSharedCheck_576_;
goto v_resetjp_568_;
}
else
{
lean_inc(v_val_567_);
lean_dec(v_v_516_);
v___x_569_ = lean_box(0);
v_isShared_570_ = v_isSharedCheck_576_;
goto v_resetjp_568_;
}
v_resetjp_568_:
{
lean_object* v___x_572_; 
if (v_isShared_570_ == 0)
{
lean_ctor_set_tag(v___x_569_, 2);
v___x_572_ = v___x_569_;
goto v_reusejp_571_;
}
else
{
lean_object* v_reuseFailAlloc_575_; 
v_reuseFailAlloc_575_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_575_, 0, v_val_567_);
v___x_572_ = v_reuseFailAlloc_575_;
goto v_reusejp_571_;
}
v_reusejp_571_:
{
lean_object* v___x_573_; lean_object* v___x_574_; 
v___x_573_ = lean_box(7);
v___x_574_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_574_, 0, v___x_572_);
lean_ctor_set(v___x_574_, 1, v___x_573_);
return v___x_574_;
}
}
}
case 8:
{
uint64_t v_bits_577_; lean_object* v___x_579_; uint8_t v_isShared_580_; uint8_t v_isSharedCheck_586_; 
v_bits_577_ = lean_ctor_get_uint64(v_v_516_, 0);
v_isSharedCheck_586_ = !lean_is_exclusive(v_v_516_);
if (v_isSharedCheck_586_ == 0)
{
v___x_579_ = v_v_516_;
v_isShared_580_ = v_isSharedCheck_586_;
goto v_resetjp_578_;
}
else
{
lean_dec(v_v_516_);
v___x_579_ = lean_box(0);
v_isShared_580_ = v_isSharedCheck_586_;
goto v_resetjp_578_;
}
v_resetjp_578_:
{
lean_object* v___x_582_; 
if (v_isShared_580_ == 0)
{
lean_ctor_set_tag(v___x_579_, 3);
v___x_582_ = v___x_579_;
goto v_reusejp_581_;
}
else
{
lean_object* v_reuseFailAlloc_585_; 
v_reuseFailAlloc_585_ = lean_alloc_ctor(3, 0, 8);
lean_ctor_set_uint64(v_reuseFailAlloc_585_, 0, v_bits_577_);
v___x_582_ = v_reuseFailAlloc_585_;
goto v_reusejp_581_;
}
v_reusejp_581_:
{
lean_object* v___x_583_; lean_object* v___x_584_; 
v___x_583_ = lean_box(0);
v___x_584_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_584_, 0, v___x_582_);
lean_ctor_set(v___x_584_, 1, v___x_583_);
return v___x_584_;
}
}
}
default: 
{
uint32_t v_bits_587_; lean_object* v___x_589_; uint8_t v_isShared_590_; uint8_t v_isSharedCheck_596_; 
v_bits_587_ = lean_ctor_get_uint32(v_v_516_, 0);
v_isSharedCheck_596_ = !lean_is_exclusive(v_v_516_);
if (v_isSharedCheck_596_ == 0)
{
v___x_589_ = v_v_516_;
v_isShared_590_ = v_isSharedCheck_596_;
goto v_resetjp_588_;
}
else
{
lean_dec(v_v_516_);
v___x_589_ = lean_box(0);
v_isShared_590_ = v_isSharedCheck_596_;
goto v_resetjp_588_;
}
v_resetjp_588_:
{
lean_object* v___x_592_; 
if (v_isShared_590_ == 0)
{
lean_ctor_set_tag(v___x_589_, 4);
v___x_592_ = v___x_589_;
goto v_reusejp_591_;
}
else
{
lean_object* v_reuseFailAlloc_595_; 
v_reuseFailAlloc_595_ = lean_alloc_ctor(4, 0, 4);
lean_ctor_set_uint32(v_reuseFailAlloc_595_, 0, v_bits_587_);
v___x_592_ = v_reuseFailAlloc_595_;
goto v_reusejp_591_;
}
v_reusejp_591_:
{
lean_object* v___x_593_; lean_object* v___x_594_; 
v___x_593_ = lean_box(9);
v___x_594_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_594_, 0, v___x_592_);
lean_ctor_set(v___x_594_, 1, v___x_593_);
return v___x_594_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerArg___redArg(lean_object* v_a_597_, lean_object* v_a_598_){
_start:
{
if (lean_obj_tag(v_a_597_) == 0)
{
lean_object* v___x_600_; lean_object* v___x_601_; 
v___x_600_ = lean_box(1);
v___x_601_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_601_, 0, v___x_600_);
return v___x_601_;
}
else
{
lean_object* v_fvarId_602_; lean_object* v___x_603_; 
v_fvarId_602_ = lean_ctor_get(v_a_597_, 0);
v___x_603_ = l_Lean_IR_ToIR_getFVarValue___redArg(v_fvarId_602_, v_a_598_);
return v___x_603_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerArg___redArg___boxed(lean_object* v_a_604_, lean_object* v_a_605_, lean_object* v_a_606_){
_start:
{
lean_object* v_res_607_; 
v_res_607_ = l_Lean_IR_ToIR_lowerArg___redArg(v_a_604_, v_a_605_);
lean_dec(v_a_605_);
lean_dec(v_a_604_);
return v_res_607_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerArg(lean_object* v_a_608_, lean_object* v_a_609_, lean_object* v_a_610_, lean_object* v_a_611_){
_start:
{
lean_object* v___x_613_; 
v___x_613_ = l_Lean_IR_ToIR_lowerArg___redArg(v_a_608_, v_a_609_);
return v___x_613_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerArg___boxed(lean_object* v_a_614_, lean_object* v_a_615_, lean_object* v_a_616_, lean_object* v_a_617_, lean_object* v_a_618_){
_start:
{
lean_object* v_res_619_; 
v_res_619_ = l_Lean_IR_ToIR_lowerArg(v_a_614_, v_a_615_, v_a_616_, v_a_617_);
lean_dec(v_a_617_);
lean_dec_ref(v_a_616_);
lean_dec(v_a_615_);
lean_dec(v_a_614_);
return v_res_619_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerParam___redArg(lean_object* v_p_620_, lean_object* v_a_621_){
_start:
{
lean_object* v_fvarId_623_; lean_object* v_type_624_; uint8_t v_borrow_625_; lean_object* v___x_626_; lean_object* v_a_627_; lean_object* v___x_629_; uint8_t v_isShared_630_; uint8_t v_isSharedCheck_640_; 
v_fvarId_623_ = lean_ctor_get(v_p_620_, 0);
lean_inc(v_fvarId_623_);
v_type_624_ = lean_ctor_get(v_p_620_, 2);
lean_inc_ref(v_type_624_);
v_borrow_625_ = lean_ctor_get_uint8(v_p_620_, sizeof(void*)*3);
lean_dec_ref(v_p_620_);
v___x_626_ = l_Lean_IR_ToIR_bindVar___redArg(v_fvarId_623_, v_a_621_);
v_a_627_ = lean_ctor_get(v___x_626_, 0);
v_isSharedCheck_640_ = !lean_is_exclusive(v___x_626_);
if (v_isSharedCheck_640_ == 0)
{
v___x_629_ = v___x_626_;
v_isShared_630_ = v_isSharedCheck_640_;
goto v_resetjp_628_;
}
else
{
lean_inc(v_a_627_);
lean_dec(v___x_626_);
v___x_629_ = lean_box(0);
v_isShared_630_ = v_isSharedCheck_640_;
goto v_resetjp_628_;
}
v_resetjp_628_:
{
lean_object* v___x_631_; uint8_t v___y_633_; 
v___x_631_ = l_Lean_IR_toIRType(v_type_624_);
lean_dec_ref(v_type_624_);
if (v_borrow_625_ == 0)
{
v___y_633_ = v_borrow_625_;
goto v___jp_632_;
}
else
{
uint8_t v___x_638_; 
v___x_638_ = l_Lean_IR_IRType_isScalar(v___x_631_);
if (v___x_638_ == 0)
{
v___y_633_ = v_borrow_625_;
goto v___jp_632_;
}
else
{
uint8_t v___x_639_; 
v___x_639_ = 0;
v___y_633_ = v___x_639_;
goto v___jp_632_;
}
}
v___jp_632_:
{
lean_object* v___x_634_; lean_object* v___x_636_; 
v___x_634_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_634_, 0, v_a_627_);
lean_ctor_set(v___x_634_, 1, v___x_631_);
lean_ctor_set_uint8(v___x_634_, sizeof(void*)*2, v___y_633_);
if (v_isShared_630_ == 0)
{
lean_ctor_set(v___x_629_, 0, v___x_634_);
v___x_636_ = v___x_629_;
goto v_reusejp_635_;
}
else
{
lean_object* v_reuseFailAlloc_637_; 
v_reuseFailAlloc_637_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_637_, 0, v___x_634_);
v___x_636_ = v_reuseFailAlloc_637_;
goto v_reusejp_635_;
}
v_reusejp_635_:
{
return v___x_636_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerParam___redArg___boxed(lean_object* v_p_641_, lean_object* v_a_642_, lean_object* v_a_643_){
_start:
{
lean_object* v_res_644_; 
v_res_644_ = l_Lean_IR_ToIR_lowerParam___redArg(v_p_641_, v_a_642_);
lean_dec(v_a_642_);
return v_res_644_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerParam(lean_object* v_p_645_, lean_object* v_a_646_, lean_object* v_a_647_, lean_object* v_a_648_){
_start:
{
lean_object* v___x_650_; 
v___x_650_ = l_Lean_IR_ToIR_lowerParam___redArg(v_p_645_, v_a_646_);
return v___x_650_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerParam___boxed(lean_object* v_p_651_, lean_object* v_a_652_, lean_object* v_a_653_, lean_object* v_a_654_, lean_object* v_a_655_){
_start:
{
lean_object* v_res_656_; 
v_res_656_ = l_Lean_IR_ToIR_lowerParam(v_p_651_, v_a_652_, v_a_653_, v_a_654_);
lean_dec(v_a_654_);
lean_dec_ref(v_a_653_);
lean_dec(v_a_652_);
return v_res_656_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerCtorInfo(lean_object* v_i_657_){
_start:
{
lean_object* v_name_658_; lean_object* v_cidx_659_; lean_object* v_size_660_; lean_object* v_usize_661_; lean_object* v_ssize_662_; lean_object* v___x_664_; uint8_t v_isShared_665_; uint8_t v_isSharedCheck_669_; 
v_name_658_ = lean_ctor_get(v_i_657_, 0);
v_cidx_659_ = lean_ctor_get(v_i_657_, 1);
v_size_660_ = lean_ctor_get(v_i_657_, 2);
v_usize_661_ = lean_ctor_get(v_i_657_, 3);
v_ssize_662_ = lean_ctor_get(v_i_657_, 4);
v_isSharedCheck_669_ = !lean_is_exclusive(v_i_657_);
if (v_isSharedCheck_669_ == 0)
{
v___x_664_ = v_i_657_;
v_isShared_665_ = v_isSharedCheck_669_;
goto v_resetjp_663_;
}
else
{
lean_inc(v_ssize_662_);
lean_inc(v_usize_661_);
lean_inc(v_size_660_);
lean_inc(v_cidx_659_);
lean_inc(v_name_658_);
lean_dec(v_i_657_);
v___x_664_ = lean_box(0);
v_isShared_665_ = v_isSharedCheck_669_;
goto v_resetjp_663_;
}
v_resetjp_663_:
{
lean_object* v___x_667_; 
if (v_isShared_665_ == 0)
{
v___x_667_ = v___x_664_;
goto v_reusejp_666_;
}
else
{
lean_object* v_reuseFailAlloc_668_; 
v_reuseFailAlloc_668_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_668_, 0, v_name_658_);
lean_ctor_set(v_reuseFailAlloc_668_, 1, v_cidx_659_);
lean_ctor_set(v_reuseFailAlloc_668_, 2, v_size_660_);
lean_ctor_set(v_reuseFailAlloc_668_, 3, v_usize_661_);
lean_ctor_set(v_reuseFailAlloc_668_, 4, v_ssize_662_);
v___x_667_ = v_reuseFailAlloc_668_;
goto v_reusejp_666_;
}
v_reusejp_666_:
{
return v___x_667_;
}
}
}
}
static lean_object* _init_l_panic___at___00Lean_IR_ToIR_lowerCode_spec__1___closed__0(void){
_start:
{
lean_object* v___x_670_; 
v___x_670_ = l_instMonadEIO___redArg();
return v___x_670_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_IR_ToIR_lowerCode_spec__1(lean_object* v_msg_673_, lean_object* v___y_674_, lean_object* v___y_675_, lean_object* v___y_676_){
_start:
{
lean_object* v___x_678_; lean_object* v___x_679_; lean_object* v_toApplicative_680_; lean_object* v___x_682_; uint8_t v_isShared_683_; uint8_t v_isSharedCheck_712_; 
v___x_678_ = lean_obj_once(&l_panic___at___00Lean_IR_ToIR_lowerCode_spec__1___closed__0, &l_panic___at___00Lean_IR_ToIR_lowerCode_spec__1___closed__0_once, _init_l_panic___at___00Lean_IR_ToIR_lowerCode_spec__1___closed__0);
v___x_679_ = l_StateRefT_x27_instMonad___redArg(v___x_678_);
v_toApplicative_680_ = lean_ctor_get(v___x_679_, 0);
v_isSharedCheck_712_ = !lean_is_exclusive(v___x_679_);
if (v_isSharedCheck_712_ == 0)
{
lean_object* v_unused_713_; 
v_unused_713_ = lean_ctor_get(v___x_679_, 1);
lean_dec(v_unused_713_);
v___x_682_ = v___x_679_;
v_isShared_683_ = v_isSharedCheck_712_;
goto v_resetjp_681_;
}
else
{
lean_inc(v_toApplicative_680_);
lean_dec(v___x_679_);
v___x_682_ = lean_box(0);
v_isShared_683_ = v_isSharedCheck_712_;
goto v_resetjp_681_;
}
v_resetjp_681_:
{
lean_object* v_toFunctor_684_; lean_object* v_toSeq_685_; lean_object* v_toSeqLeft_686_; lean_object* v_toSeqRight_687_; lean_object* v___x_689_; uint8_t v_isShared_690_; uint8_t v_isSharedCheck_710_; 
v_toFunctor_684_ = lean_ctor_get(v_toApplicative_680_, 0);
v_toSeq_685_ = lean_ctor_get(v_toApplicative_680_, 2);
v_toSeqLeft_686_ = lean_ctor_get(v_toApplicative_680_, 3);
v_toSeqRight_687_ = lean_ctor_get(v_toApplicative_680_, 4);
v_isSharedCheck_710_ = !lean_is_exclusive(v_toApplicative_680_);
if (v_isSharedCheck_710_ == 0)
{
lean_object* v_unused_711_; 
v_unused_711_ = lean_ctor_get(v_toApplicative_680_, 1);
lean_dec(v_unused_711_);
v___x_689_ = v_toApplicative_680_;
v_isShared_690_ = v_isSharedCheck_710_;
goto v_resetjp_688_;
}
else
{
lean_inc(v_toSeqRight_687_);
lean_inc(v_toSeqLeft_686_);
lean_inc(v_toSeq_685_);
lean_inc(v_toFunctor_684_);
lean_dec(v_toApplicative_680_);
v___x_689_ = lean_box(0);
v_isShared_690_ = v_isSharedCheck_710_;
goto v_resetjp_688_;
}
v_resetjp_688_:
{
lean_object* v___f_691_; lean_object* v___f_692_; lean_object* v___f_693_; lean_object* v___f_694_; lean_object* v___x_695_; lean_object* v___f_696_; lean_object* v___f_697_; lean_object* v___f_698_; lean_object* v___x_700_; 
v___f_691_ = ((lean_object*)(l_panic___at___00Lean_IR_ToIR_lowerCode_spec__1___closed__1));
v___f_692_ = ((lean_object*)(l_panic___at___00Lean_IR_ToIR_lowerCode_spec__1___closed__2));
lean_inc_ref(v_toFunctor_684_);
v___f_693_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_693_, 0, v_toFunctor_684_);
v___f_694_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_694_, 0, v_toFunctor_684_);
v___x_695_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_695_, 0, v___f_693_);
lean_ctor_set(v___x_695_, 1, v___f_694_);
v___f_696_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_696_, 0, v_toSeqRight_687_);
v___f_697_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_697_, 0, v_toSeqLeft_686_);
v___f_698_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_698_, 0, v_toSeq_685_);
if (v_isShared_690_ == 0)
{
lean_ctor_set(v___x_689_, 4, v___f_696_);
lean_ctor_set(v___x_689_, 3, v___f_697_);
lean_ctor_set(v___x_689_, 2, v___f_698_);
lean_ctor_set(v___x_689_, 1, v___f_691_);
lean_ctor_set(v___x_689_, 0, v___x_695_);
v___x_700_ = v___x_689_;
goto v_reusejp_699_;
}
else
{
lean_object* v_reuseFailAlloc_709_; 
v_reuseFailAlloc_709_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_709_, 0, v___x_695_);
lean_ctor_set(v_reuseFailAlloc_709_, 1, v___f_691_);
lean_ctor_set(v_reuseFailAlloc_709_, 2, v___f_698_);
lean_ctor_set(v_reuseFailAlloc_709_, 3, v___f_697_);
lean_ctor_set(v_reuseFailAlloc_709_, 4, v___f_696_);
v___x_700_ = v_reuseFailAlloc_709_;
goto v_reusejp_699_;
}
v_reusejp_699_:
{
lean_object* v___x_702_; 
if (v_isShared_683_ == 0)
{
lean_ctor_set(v___x_682_, 1, v___f_692_);
lean_ctor_set(v___x_682_, 0, v___x_700_);
v___x_702_ = v___x_682_;
goto v_reusejp_701_;
}
else
{
lean_object* v_reuseFailAlloc_708_; 
v_reuseFailAlloc_708_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_708_, 0, v___x_700_);
lean_ctor_set(v_reuseFailAlloc_708_, 1, v___f_692_);
v___x_702_ = v_reuseFailAlloc_708_;
goto v_reusejp_701_;
}
v_reusejp_701_:
{
lean_object* v___x_703_; lean_object* v___x_704_; lean_object* v___x_705_; lean_object* v___x_8181__overap_706_; lean_object* v___x_707_; 
v___x_703_ = l_StateRefT_x27_instMonad___redArg(v___x_702_);
v___x_704_ = l_Lean_IR_instInhabitedFnBody_default__1;
v___x_705_ = l_instInhabitedOfMonad___redArg(v___x_703_, v___x_704_);
v___x_8181__overap_706_ = lean_panic_fn_borrowed(v___x_705_, v_msg_673_);
lean_dec(v___x_705_);
lean_inc(v___y_676_);
lean_inc_ref(v___y_675_);
lean_inc(v___y_674_);
v___x_707_ = lean_apply_4(v___x_8181__overap_706_, v___y_674_, v___y_675_, v___y_676_, lean_box(0));
return v___x_707_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_IR_ToIR_lowerCode_spec__1___boxed(lean_object* v_msg_714_, lean_object* v___y_715_, lean_object* v___y_716_, lean_object* v___y_717_, lean_object* v___y_718_){
_start:
{
lean_object* v_res_719_; 
v_res_719_ = l_panic___at___00Lean_IR_ToIR_lowerCode_spec__1(v_msg_714_, v___y_715_, v___y_716_, v___y_717_);
lean_dec(v___y_717_);
lean_dec_ref(v___y_716_);
lean_dec(v___y_715_);
return v_res_719_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__3___redArg(size_t v_sz_720_, size_t v_i_721_, lean_object* v_bs_722_, lean_object* v___y_723_){
_start:
{
uint8_t v___x_725_; 
v___x_725_ = lean_usize_dec_lt(v_i_721_, v_sz_720_);
if (v___x_725_ == 0)
{
lean_object* v___x_726_; 
v___x_726_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_726_, 0, v_bs_722_);
return v___x_726_;
}
else
{
lean_object* v_v_727_; lean_object* v___x_728_; lean_object* v_bs_x27_729_; lean_object* v___x_730_; 
v_v_727_ = lean_array_uget(v_bs_722_, v_i_721_);
v___x_728_ = lean_unsigned_to_nat(0u);
v_bs_x27_729_ = lean_array_uset(v_bs_722_, v_i_721_, v___x_728_);
v___x_730_ = l_Lean_IR_ToIR_lowerArg___redArg(v_v_727_, v___y_723_);
lean_dec(v_v_727_);
if (lean_obj_tag(v___x_730_) == 0)
{
lean_object* v_a_731_; size_t v___x_732_; size_t v___x_733_; lean_object* v___x_734_; 
v_a_731_ = lean_ctor_get(v___x_730_, 0);
lean_inc(v_a_731_);
lean_dec_ref_known(v___x_730_, 1);
v___x_732_ = ((size_t)1ULL);
v___x_733_ = lean_usize_add(v_i_721_, v___x_732_);
v___x_734_ = lean_array_uset(v_bs_x27_729_, v_i_721_, v_a_731_);
v_i_721_ = v___x_733_;
v_bs_722_ = v___x_734_;
goto _start;
}
else
{
lean_object* v_a_736_; lean_object* v___x_738_; uint8_t v_isShared_739_; uint8_t v_isSharedCheck_743_; 
lean_dec_ref(v_bs_x27_729_);
v_a_736_ = lean_ctor_get(v___x_730_, 0);
v_isSharedCheck_743_ = !lean_is_exclusive(v___x_730_);
if (v_isSharedCheck_743_ == 0)
{
v___x_738_ = v___x_730_;
v_isShared_739_ = v_isSharedCheck_743_;
goto v_resetjp_737_;
}
else
{
lean_inc(v_a_736_);
lean_dec(v___x_730_);
v___x_738_ = lean_box(0);
v_isShared_739_ = v_isSharedCheck_743_;
goto v_resetjp_737_;
}
v_resetjp_737_:
{
lean_object* v___x_741_; 
if (v_isShared_739_ == 0)
{
v___x_741_ = v___x_738_;
goto v_reusejp_740_;
}
else
{
lean_object* v_reuseFailAlloc_742_; 
v_reuseFailAlloc_742_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_742_, 0, v_a_736_);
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
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__3___redArg___boxed(lean_object* v_sz_744_, lean_object* v_i_745_, lean_object* v_bs_746_, lean_object* v___y_747_, lean_object* v___y_748_){
_start:
{
size_t v_sz_boxed_749_; size_t v_i_boxed_750_; lean_object* v_res_751_; 
v_sz_boxed_749_ = lean_unbox_usize(v_sz_744_);
lean_dec(v_sz_744_);
v_i_boxed_750_ = lean_unbox_usize(v_i_745_);
lean_dec(v_i_745_);
v_res_751_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__3___redArg(v_sz_boxed_749_, v_i_boxed_750_, v_bs_746_, v___y_747_);
lean_dec(v___y_747_);
return v_res_751_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__2___redArg(size_t v_sz_752_, size_t v_i_753_, lean_object* v_bs_754_, lean_object* v___y_755_){
_start:
{
uint8_t v___x_757_; 
v___x_757_ = lean_usize_dec_lt(v_i_753_, v_sz_752_);
if (v___x_757_ == 0)
{
lean_object* v___x_758_; 
v___x_758_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_758_, 0, v_bs_754_);
return v___x_758_;
}
else
{
lean_object* v_v_759_; lean_object* v___x_760_; lean_object* v_bs_x27_761_; lean_object* v___x_762_; 
v_v_759_ = lean_array_uget(v_bs_754_, v_i_753_);
v___x_760_ = lean_unsigned_to_nat(0u);
v_bs_x27_761_ = lean_array_uset(v_bs_754_, v_i_753_, v___x_760_);
v___x_762_ = l_Lean_IR_ToIR_lowerParam___redArg(v_v_759_, v___y_755_);
if (lean_obj_tag(v___x_762_) == 0)
{
lean_object* v_a_763_; size_t v___x_764_; size_t v___x_765_; lean_object* v___x_766_; 
v_a_763_ = lean_ctor_get(v___x_762_, 0);
lean_inc(v_a_763_);
lean_dec_ref_known(v___x_762_, 1);
v___x_764_ = ((size_t)1ULL);
v___x_765_ = lean_usize_add(v_i_753_, v___x_764_);
v___x_766_ = lean_array_uset(v_bs_x27_761_, v_i_753_, v_a_763_);
v_i_753_ = v___x_765_;
v_bs_754_ = v___x_766_;
goto _start;
}
else
{
lean_object* v_a_768_; lean_object* v___x_770_; uint8_t v_isShared_771_; uint8_t v_isSharedCheck_775_; 
lean_dec_ref(v_bs_x27_761_);
v_a_768_ = lean_ctor_get(v___x_762_, 0);
v_isSharedCheck_775_ = !lean_is_exclusive(v___x_762_);
if (v_isSharedCheck_775_ == 0)
{
v___x_770_ = v___x_762_;
v_isShared_771_ = v_isSharedCheck_775_;
goto v_resetjp_769_;
}
else
{
lean_inc(v_a_768_);
lean_dec(v___x_762_);
v___x_770_ = lean_box(0);
v_isShared_771_ = v_isSharedCheck_775_;
goto v_resetjp_769_;
}
v_resetjp_769_:
{
lean_object* v___x_773_; 
if (v_isShared_771_ == 0)
{
v___x_773_ = v___x_770_;
goto v_reusejp_772_;
}
else
{
lean_object* v_reuseFailAlloc_774_; 
v_reuseFailAlloc_774_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_774_, 0, v_a_768_);
v___x_773_ = v_reuseFailAlloc_774_;
goto v_reusejp_772_;
}
v_reusejp_772_:
{
return v___x_773_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__2___redArg___boxed(lean_object* v_sz_776_, lean_object* v_i_777_, lean_object* v_bs_778_, lean_object* v___y_779_, lean_object* v___y_780_){
_start:
{
size_t v_sz_boxed_781_; size_t v_i_boxed_782_; lean_object* v_res_783_; 
v_sz_boxed_781_ = lean_unbox_usize(v_sz_776_);
lean_dec(v_sz_776_);
v_i_boxed_782_ = lean_unbox_usize(v_i_777_);
lean_dec(v_i_777_);
v_res_783_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__2___redArg(v_sz_boxed_781_, v_i_boxed_782_, v_bs_778_, v___y_779_);
lean_dec(v___y_779_);
return v_res_783_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__2(lean_object* v_i_784_, lean_object* v_continueLet_785_, lean_object* v_var_786_, lean_object* v___y_787_, lean_object* v___y_788_, lean_object* v___y_789_){
_start:
{
lean_object* v___x_791_; lean_object* v___x_792_; 
v___x_791_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_791_, 0, v_i_784_);
lean_ctor_set(v___x_791_, 1, v_var_786_);
lean_inc(v___y_789_);
lean_inc_ref(v___y_788_);
lean_inc(v___y_787_);
v___x_792_ = lean_apply_5(v_continueLet_785_, v___x_791_, v___y_787_, v___y_788_, v___y_789_, lean_box(0));
return v___x_792_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__2___boxed(lean_object* v_i_793_, lean_object* v_continueLet_794_, lean_object* v_var_795_, lean_object* v___y_796_, lean_object* v___y_797_, lean_object* v___y_798_, lean_object* v___y_799_){
_start:
{
lean_object* v_res_800_; 
v_res_800_ = l_Lean_IR_ToIR_lowerLet___lam__2(v_i_793_, v_continueLet_794_, v_var_795_, v___y_796_, v___y_797_, v___y_798_);
lean_dec(v___y_798_);
lean_dec_ref(v___y_797_);
lean_dec(v___y_796_);
return v_res_800_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__4(lean_object* v_n_801_, lean_object* v_offset_802_, lean_object* v_continueLet_803_, lean_object* v_var_804_, lean_object* v___y_805_, lean_object* v___y_806_, lean_object* v___y_807_){
_start:
{
lean_object* v___x_809_; lean_object* v___x_810_; 
v___x_809_ = lean_alloc_ctor(5, 3, 0);
lean_ctor_set(v___x_809_, 0, v_n_801_);
lean_ctor_set(v___x_809_, 1, v_offset_802_);
lean_ctor_set(v___x_809_, 2, v_var_804_);
lean_inc(v___y_807_);
lean_inc_ref(v___y_806_);
lean_inc(v___y_805_);
v___x_810_ = lean_apply_5(v_continueLet_803_, v___x_809_, v___y_805_, v___y_806_, v___y_807_, lean_box(0));
return v___x_810_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__4___boxed(lean_object* v_n_811_, lean_object* v_offset_812_, lean_object* v_continueLet_813_, lean_object* v_var_814_, lean_object* v___y_815_, lean_object* v___y_816_, lean_object* v___y_817_, lean_object* v___y_818_){
_start:
{
lean_object* v_res_819_; 
v_res_819_ = l_Lean_IR_ToIR_lowerLet___lam__4(v_n_811_, v_offset_812_, v_continueLet_813_, v_var_814_, v___y_815_, v___y_816_, v___y_817_);
lean_dec(v___y_817_);
lean_dec_ref(v___y_816_);
lean_dec(v___y_815_);
return v_res_819_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__5(lean_object* v_n_820_, lean_object* v_continueLet_821_, lean_object* v_var_822_, lean_object* v___y_823_, lean_object* v___y_824_, lean_object* v___y_825_){
_start:
{
lean_object* v___x_827_; lean_object* v___x_828_; 
v___x_827_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_827_, 0, v_n_820_);
lean_ctor_set(v___x_827_, 1, v_var_822_);
lean_inc(v___y_825_);
lean_inc_ref(v___y_824_);
lean_inc(v___y_823_);
v___x_828_ = lean_apply_5(v_continueLet_821_, v___x_827_, v___y_823_, v___y_824_, v___y_825_, lean_box(0));
return v___x_828_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__5___boxed(lean_object* v_n_829_, lean_object* v_continueLet_830_, lean_object* v_var_831_, lean_object* v___y_832_, lean_object* v___y_833_, lean_object* v___y_834_, lean_object* v___y_835_){
_start:
{
lean_object* v_res_836_; 
v_res_836_ = l_Lean_IR_ToIR_lowerLet___lam__5(v_n_829_, v_continueLet_830_, v_var_831_, v___y_832_, v___y_833_, v___y_834_);
lean_dec(v___y_834_);
lean_dec_ref(v___y_833_);
lean_dec(v___y_832_);
return v_res_836_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__8(lean_object* v_continueLet_837_, lean_object* v_var_838_, lean_object* v___y_839_, lean_object* v___y_840_, lean_object* v___y_841_){
_start:
{
lean_object* v___x_843_; lean_object* v___x_844_; 
v___x_843_ = lean_alloc_ctor(10, 1, 0);
lean_ctor_set(v___x_843_, 0, v_var_838_);
lean_inc(v___y_841_);
lean_inc_ref(v___y_840_);
lean_inc(v___y_839_);
v___x_844_ = lean_apply_5(v_continueLet_837_, v___x_843_, v___y_839_, v___y_840_, v___y_841_, lean_box(0));
return v___x_844_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__8___boxed(lean_object* v_continueLet_845_, lean_object* v_var_846_, lean_object* v___y_847_, lean_object* v___y_848_, lean_object* v___y_849_, lean_object* v___y_850_){
_start:
{
lean_object* v_res_851_; 
v_res_851_ = l_Lean_IR_ToIR_lowerLet___lam__8(v_continueLet_845_, v_var_846_, v___y_847_, v___y_848_, v___y_849_);
lean_dec(v___y_849_);
lean_dec_ref(v___y_848_);
lean_dec(v___y_847_);
return v_res_851_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__3(lean_object* v_i_852_, lean_object* v_continueLet_853_, lean_object* v_var_854_, lean_object* v___y_855_, lean_object* v___y_856_, lean_object* v___y_857_){
_start:
{
lean_object* v___x_859_; lean_object* v___x_860_; 
v___x_859_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_859_, 0, v_i_852_);
lean_ctor_set(v___x_859_, 1, v_var_854_);
lean_inc(v___y_857_);
lean_inc_ref(v___y_856_);
lean_inc(v___y_855_);
v___x_860_ = lean_apply_5(v_continueLet_853_, v___x_859_, v___y_855_, v___y_856_, v___y_857_, lean_box(0));
return v___x_860_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__3___boxed(lean_object* v_i_861_, lean_object* v_continueLet_862_, lean_object* v_var_863_, lean_object* v___y_864_, lean_object* v___y_865_, lean_object* v___y_866_, lean_object* v___y_867_){
_start:
{
lean_object* v_res_868_; 
v_res_868_ = l_Lean_IR_ToIR_lowerLet___lam__3(v_i_861_, v_continueLet_862_, v_var_863_, v___y_864_, v___y_865_, v___y_866_);
lean_dec(v___y_866_);
lean_dec_ref(v___y_865_);
lean_dec(v___y_864_);
return v_res_868_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__7(lean_object* v_ty_869_, lean_object* v_continueLet_870_, lean_object* v_var_871_, lean_object* v___y_872_, lean_object* v___y_873_, lean_object* v___y_874_){
_start:
{
lean_object* v___x_876_; lean_object* v___x_877_; lean_object* v___x_878_; 
v___x_876_ = l_Lean_IR_toIRType(v_ty_869_);
v___x_877_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_877_, 0, v___x_876_);
lean_ctor_set(v___x_877_, 1, v_var_871_);
lean_inc(v___y_874_);
lean_inc_ref(v___y_873_);
lean_inc(v___y_872_);
v___x_878_ = lean_apply_5(v_continueLet_870_, v___x_877_, v___y_872_, v___y_873_, v___y_874_, lean_box(0));
return v___x_878_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__7___boxed(lean_object* v_ty_879_, lean_object* v_continueLet_880_, lean_object* v_var_881_, lean_object* v___y_882_, lean_object* v___y_883_, lean_object* v___y_884_, lean_object* v___y_885_){
_start:
{
lean_object* v_res_886_; 
v_res_886_ = l_Lean_IR_ToIR_lowerLet___lam__7(v_ty_879_, v_continueLet_880_, v_var_881_, v___y_882_, v___y_883_, v___y_884_);
lean_dec(v___y_884_);
lean_dec_ref(v___y_883_);
lean_dec(v___y_882_);
lean_dec_ref(v_ty_879_);
return v_res_886_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__6(lean_object* v_args_887_, lean_object* v_i_888_, uint8_t v_updateHeader_889_, lean_object* v_continueLet_890_, lean_object* v_var_891_, lean_object* v___y_892_, lean_object* v___y_893_, lean_object* v___y_894_){
_start:
{
size_t v_sz_896_; size_t v___x_897_; lean_object* v___x_898_; 
v_sz_896_ = lean_array_size(v_args_887_);
v___x_897_ = ((size_t)0ULL);
v___x_898_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__3___redArg(v_sz_896_, v___x_897_, v_args_887_, v___y_892_);
if (lean_obj_tag(v___x_898_) == 0)
{
lean_object* v_a_899_; lean_object* v_name_900_; lean_object* v_cidx_901_; lean_object* v_size_902_; lean_object* v_usize_903_; lean_object* v_ssize_904_; lean_object* v___x_906_; uint8_t v_isShared_907_; uint8_t v_isSharedCheck_913_; 
v_a_899_ = lean_ctor_get(v___x_898_, 0);
lean_inc(v_a_899_);
lean_dec_ref_known(v___x_898_, 1);
v_name_900_ = lean_ctor_get(v_i_888_, 0);
v_cidx_901_ = lean_ctor_get(v_i_888_, 1);
v_size_902_ = lean_ctor_get(v_i_888_, 2);
v_usize_903_ = lean_ctor_get(v_i_888_, 3);
v_ssize_904_ = lean_ctor_get(v_i_888_, 4);
v_isSharedCheck_913_ = !lean_is_exclusive(v_i_888_);
if (v_isSharedCheck_913_ == 0)
{
v___x_906_ = v_i_888_;
v_isShared_907_ = v_isSharedCheck_913_;
goto v_resetjp_905_;
}
else
{
lean_inc(v_ssize_904_);
lean_inc(v_usize_903_);
lean_inc(v_size_902_);
lean_inc(v_cidx_901_);
lean_inc(v_name_900_);
lean_dec(v_i_888_);
v___x_906_ = lean_box(0);
v_isShared_907_ = v_isSharedCheck_913_;
goto v_resetjp_905_;
}
v_resetjp_905_:
{
lean_object* v___x_909_; 
if (v_isShared_907_ == 0)
{
v___x_909_ = v___x_906_;
goto v_reusejp_908_;
}
else
{
lean_object* v_reuseFailAlloc_912_; 
v_reuseFailAlloc_912_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_912_, 0, v_name_900_);
lean_ctor_set(v_reuseFailAlloc_912_, 1, v_cidx_901_);
lean_ctor_set(v_reuseFailAlloc_912_, 2, v_size_902_);
lean_ctor_set(v_reuseFailAlloc_912_, 3, v_usize_903_);
lean_ctor_set(v_reuseFailAlloc_912_, 4, v_ssize_904_);
v___x_909_ = v_reuseFailAlloc_912_;
goto v_reusejp_908_;
}
v_reusejp_908_:
{
lean_object* v___x_910_; lean_object* v___x_911_; 
v___x_910_ = lean_alloc_ctor(2, 3, 1);
lean_ctor_set(v___x_910_, 0, v_var_891_);
lean_ctor_set(v___x_910_, 1, v___x_909_);
lean_ctor_set(v___x_910_, 2, v_a_899_);
lean_ctor_set_uint8(v___x_910_, sizeof(void*)*3, v_updateHeader_889_);
lean_inc(v___y_894_);
lean_inc_ref(v___y_893_);
lean_inc(v___y_892_);
v___x_911_ = lean_apply_5(v_continueLet_890_, v___x_910_, v___y_892_, v___y_893_, v___y_894_, lean_box(0));
return v___x_911_;
}
}
}
else
{
lean_object* v_a_914_; lean_object* v___x_916_; uint8_t v_isShared_917_; uint8_t v_isSharedCheck_921_; 
lean_dec(v_var_891_);
lean_dec_ref(v_continueLet_890_);
lean_dec_ref(v_i_888_);
v_a_914_ = lean_ctor_get(v___x_898_, 0);
v_isSharedCheck_921_ = !lean_is_exclusive(v___x_898_);
if (v_isSharedCheck_921_ == 0)
{
v___x_916_ = v___x_898_;
v_isShared_917_ = v_isSharedCheck_921_;
goto v_resetjp_915_;
}
else
{
lean_inc(v_a_914_);
lean_dec(v___x_898_);
v___x_916_ = lean_box(0);
v_isShared_917_ = v_isSharedCheck_921_;
goto v_resetjp_915_;
}
v_resetjp_915_:
{
lean_object* v___x_919_; 
if (v_isShared_917_ == 0)
{
v___x_919_ = v___x_916_;
goto v_reusejp_918_;
}
else
{
lean_object* v_reuseFailAlloc_920_; 
v_reuseFailAlloc_920_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_920_, 0, v_a_914_);
v___x_919_ = v_reuseFailAlloc_920_;
goto v_reusejp_918_;
}
v_reusejp_918_:
{
return v___x_919_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__6___boxed(lean_object* v_args_922_, lean_object* v_i_923_, lean_object* v_updateHeader_924_, lean_object* v_continueLet_925_, lean_object* v_var_926_, lean_object* v___y_927_, lean_object* v___y_928_, lean_object* v___y_929_, lean_object* v___y_930_){
_start:
{
uint8_t v_updateHeader_9240__boxed_931_; lean_object* v_res_932_; 
v_updateHeader_9240__boxed_931_ = lean_unbox(v_updateHeader_924_);
v_res_932_ = l_Lean_IR_ToIR_lowerLet___lam__6(v_args_922_, v_i_923_, v_updateHeader_9240__boxed_931_, v_continueLet_925_, v_var_926_, v___y_927_, v___y_928_, v___y_929_);
lean_dec(v___y_929_);
lean_dec_ref(v___y_928_);
lean_dec(v___y_927_);
return v_res_932_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__9(lean_object* v_continueLet_933_, lean_object* v_var_934_, lean_object* v___y_935_, lean_object* v___y_936_, lean_object* v___y_937_){
_start:
{
lean_object* v___x_939_; lean_object* v___x_940_; 
v___x_939_ = lean_alloc_ctor(12, 1, 0);
lean_ctor_set(v___x_939_, 0, v_var_934_);
lean_inc(v___y_937_);
lean_inc_ref(v___y_936_);
lean_inc(v___y_935_);
v___x_940_ = lean_apply_5(v_continueLet_933_, v___x_939_, v___y_935_, v___y_936_, v___y_937_, lean_box(0));
return v___x_940_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__9___boxed(lean_object* v_continueLet_941_, lean_object* v_var_942_, lean_object* v___y_943_, lean_object* v___y_944_, lean_object* v___y_945_, lean_object* v___y_946_){
_start:
{
lean_object* v_res_947_; 
v_res_947_ = l_Lean_IR_ToIR_lowerLet___lam__9(v_continueLet_941_, v_var_942_, v___y_943_, v___y_944_, v___y_945_);
lean_dec(v___y_945_);
lean_dec_ref(v___y_944_);
lean_dec(v___y_943_);
return v_res_947_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__1(lean_object* v_args_948_, lean_object* v_continueLet_949_, lean_object* v_id_950_, lean_object* v___y_951_, lean_object* v___y_952_, lean_object* v___y_953_){
_start:
{
size_t v_sz_955_; size_t v___x_956_; lean_object* v___x_957_; 
v_sz_955_ = lean_array_size(v_args_948_);
v___x_956_ = ((size_t)0ULL);
v___x_957_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__3___redArg(v_sz_955_, v___x_956_, v_args_948_, v___y_951_);
if (lean_obj_tag(v___x_957_) == 0)
{
lean_object* v_a_958_; lean_object* v___x_959_; lean_object* v___x_960_; 
v_a_958_ = lean_ctor_get(v___x_957_, 0);
lean_inc(v_a_958_);
lean_dec_ref_known(v___x_957_, 1);
v___x_959_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_959_, 0, v_id_950_);
lean_ctor_set(v___x_959_, 1, v_a_958_);
lean_inc(v___y_953_);
lean_inc_ref(v___y_952_);
lean_inc(v___y_951_);
v___x_960_ = lean_apply_5(v_continueLet_949_, v___x_959_, v___y_951_, v___y_952_, v___y_953_, lean_box(0));
return v___x_960_;
}
else
{
lean_object* v_a_961_; lean_object* v___x_963_; uint8_t v_isShared_964_; uint8_t v_isSharedCheck_968_; 
lean_dec(v_id_950_);
lean_dec_ref(v_continueLet_949_);
v_a_961_ = lean_ctor_get(v___x_957_, 0);
v_isSharedCheck_968_ = !lean_is_exclusive(v___x_957_);
if (v_isSharedCheck_968_ == 0)
{
v___x_963_ = v___x_957_;
v_isShared_964_ = v_isSharedCheck_968_;
goto v_resetjp_962_;
}
else
{
lean_inc(v_a_961_);
lean_dec(v___x_957_);
v___x_963_ = lean_box(0);
v_isShared_964_ = v_isSharedCheck_968_;
goto v_resetjp_962_;
}
v_resetjp_962_:
{
lean_object* v___x_966_; 
if (v_isShared_964_ == 0)
{
v___x_966_ = v___x_963_;
goto v_reusejp_965_;
}
else
{
lean_object* v_reuseFailAlloc_967_; 
v_reuseFailAlloc_967_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_967_, 0, v_a_961_);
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
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__1___boxed(lean_object* v_args_969_, lean_object* v_continueLet_970_, lean_object* v_id_971_, lean_object* v___y_972_, lean_object* v___y_973_, lean_object* v___y_974_, lean_object* v___y_975_){
_start:
{
lean_object* v_res_976_; 
v_res_976_ = l_Lean_IR_ToIR_lowerLet___lam__1(v_args_969_, v_continueLet_970_, v_id_971_, v___y_972_, v___y_973_, v___y_974_);
lean_dec(v___y_974_);
lean_dec_ref(v___y_973_);
lean_dec(v___y_972_);
return v_res_976_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__0(lean_object* v_fvarId_977_, lean_object* v_k_978_, lean_object* v_type_979_, lean_object* v_e_980_, lean_object* v___y_981_, lean_object* v___y_982_, lean_object* v___y_983_){
_start:
{
lean_object* v___x_985_; 
v___x_985_ = l_Lean_IR_ToIR_bindVar___redArg(v_fvarId_977_, v___y_981_);
if (lean_obj_tag(v___x_985_) == 0)
{
lean_object* v_a_986_; lean_object* v___x_987_; 
v_a_986_ = lean_ctor_get(v___x_985_, 0);
lean_inc(v_a_986_);
lean_dec_ref_known(v___x_985_, 1);
v___x_987_ = l_Lean_IR_ToIR_lowerCode(v_k_978_, v___y_981_, v___y_982_, v___y_983_);
if (lean_obj_tag(v___x_987_) == 0)
{
lean_object* v_a_988_; lean_object* v___x_990_; uint8_t v_isShared_991_; uint8_t v_isSharedCheck_996_; 
v_a_988_ = lean_ctor_get(v___x_987_, 0);
v_isSharedCheck_996_ = !lean_is_exclusive(v___x_987_);
if (v_isSharedCheck_996_ == 0)
{
v___x_990_ = v___x_987_;
v_isShared_991_ = v_isSharedCheck_996_;
goto v_resetjp_989_;
}
else
{
lean_inc(v_a_988_);
lean_dec(v___x_987_);
v___x_990_ = lean_box(0);
v_isShared_991_ = v_isSharedCheck_996_;
goto v_resetjp_989_;
}
v_resetjp_989_:
{
lean_object* v___x_992_; lean_object* v___x_994_; 
v___x_992_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_992_, 0, v_a_986_);
lean_ctor_set(v___x_992_, 1, v_type_979_);
lean_ctor_set(v___x_992_, 2, v_e_980_);
lean_ctor_set(v___x_992_, 3, v_a_988_);
if (v_isShared_991_ == 0)
{
lean_ctor_set(v___x_990_, 0, v___x_992_);
v___x_994_ = v___x_990_;
goto v_reusejp_993_;
}
else
{
lean_object* v_reuseFailAlloc_995_; 
v_reuseFailAlloc_995_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_995_, 0, v___x_992_);
v___x_994_ = v_reuseFailAlloc_995_;
goto v_reusejp_993_;
}
v_reusejp_993_:
{
return v___x_994_;
}
}
}
else
{
lean_dec(v_a_986_);
lean_dec_ref(v_e_980_);
lean_dec(v_type_979_);
return v___x_987_;
}
}
else
{
lean_object* v_a_997_; lean_object* v___x_999_; uint8_t v_isShared_1000_; uint8_t v_isSharedCheck_1004_; 
lean_dec_ref(v_e_980_);
lean_dec(v_type_979_);
lean_dec_ref(v_k_978_);
v_a_997_ = lean_ctor_get(v___x_985_, 0);
v_isSharedCheck_1004_ = !lean_is_exclusive(v___x_985_);
if (v_isSharedCheck_1004_ == 0)
{
v___x_999_ = v___x_985_;
v_isShared_1000_ = v_isSharedCheck_1004_;
goto v_resetjp_998_;
}
else
{
lean_inc(v_a_997_);
lean_dec(v___x_985_);
v___x_999_ = lean_box(0);
v_isShared_1000_ = v_isSharedCheck_1004_;
goto v_resetjp_998_;
}
v_resetjp_998_:
{
lean_object* v___x_1002_; 
if (v_isShared_1000_ == 0)
{
v___x_1002_ = v___x_999_;
goto v_reusejp_1001_;
}
else
{
lean_object* v_reuseFailAlloc_1003_; 
v_reuseFailAlloc_1003_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1003_, 0, v_a_997_);
v___x_1002_ = v_reuseFailAlloc_1003_;
goto v_reusejp_1001_;
}
v_reusejp_1001_:
{
return v___x_1002_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___lam__0___boxed(lean_object* v_fvarId_1005_, lean_object* v_k_1006_, lean_object* v_type_1007_, lean_object* v_e_1008_, lean_object* v___y_1009_, lean_object* v___y_1010_, lean_object* v___y_1011_, lean_object* v___y_1012_){
_start:
{
lean_object* v_res_1013_; 
v_res_1013_ = l_Lean_IR_ToIR_lowerLet___lam__0(v_fvarId_1005_, v_k_1006_, v_type_1007_, v_e_1008_, v___y_1009_, v___y_1010_, v___y_1011_);
lean_dec(v___y_1011_);
lean_dec_ref(v___y_1010_);
lean_dec(v___y_1009_);
return v_res_1013_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_withGetFVarValue(lean_object* v_decl_1014_, lean_object* v_k_1015_, lean_object* v_fvarId_1016_, lean_object* v_f_1017_, lean_object* v_a_1018_, lean_object* v_a_1019_, lean_object* v_a_1020_){
_start:
{
lean_object* v___x_1022_; 
v___x_1022_ = l_Lean_IR_ToIR_getFVarValue___redArg(v_fvarId_1016_, v_a_1018_);
if (lean_obj_tag(v___x_1022_) == 0)
{
lean_object* v_a_1023_; 
v_a_1023_ = lean_ctor_get(v___x_1022_, 0);
lean_inc(v_a_1023_);
lean_dec_ref_known(v___x_1022_, 1);
if (lean_obj_tag(v_a_1023_) == 0)
{
lean_object* v_id_1024_; lean_object* v___x_1025_; 
lean_dec_ref(v_k_1015_);
lean_dec_ref(v_decl_1014_);
v_id_1024_ = lean_ctor_get(v_a_1023_, 0);
lean_inc(v_id_1024_);
lean_dec_ref_known(v_a_1023_, 1);
lean_inc(v_a_1020_);
lean_inc_ref(v_a_1019_);
lean_inc(v_a_1018_);
v___x_1025_ = lean_apply_5(v_f_1017_, v_id_1024_, v_a_1018_, v_a_1019_, v_a_1020_, lean_box(0));
return v___x_1025_;
}
else
{
lean_object* v___x_1026_; 
lean_dec_ref(v_f_1017_);
v___x_1026_ = l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_mkErased___redArg(v_decl_1014_, v_k_1015_, v_a_1018_, v_a_1019_, v_a_1020_);
return v___x_1026_;
}
}
else
{
lean_object* v_a_1027_; lean_object* v___x_1029_; uint8_t v_isShared_1030_; uint8_t v_isSharedCheck_1034_; 
lean_dec_ref(v_f_1017_);
lean_dec_ref(v_k_1015_);
lean_dec_ref(v_decl_1014_);
v_a_1027_ = lean_ctor_get(v___x_1022_, 0);
v_isSharedCheck_1034_ = !lean_is_exclusive(v___x_1022_);
if (v_isSharedCheck_1034_ == 0)
{
v___x_1029_ = v___x_1022_;
v_isShared_1030_ = v_isSharedCheck_1034_;
goto v_resetjp_1028_;
}
else
{
lean_inc(v_a_1027_);
lean_dec(v___x_1022_);
v___x_1029_ = lean_box(0);
v_isShared_1030_ = v_isSharedCheck_1034_;
goto v_resetjp_1028_;
}
v_resetjp_1028_:
{
lean_object* v___x_1032_; 
if (v_isShared_1030_ == 0)
{
v___x_1032_ = v___x_1029_;
goto v_reusejp_1031_;
}
else
{
lean_object* v_reuseFailAlloc_1033_; 
v_reuseFailAlloc_1033_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1033_, 0, v_a_1027_);
v___x_1032_ = v_reuseFailAlloc_1033_;
goto v_reusejp_1031_;
}
v_reusejp_1031_:
{
return v___x_1032_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet(lean_object* v_decl_1035_, lean_object* v_k_1036_, lean_object* v_a_1037_, lean_object* v_a_1038_, lean_object* v_a_1039_){
_start:
{
lean_object* v_fvarId_1041_; lean_object* v_type_1042_; lean_object* v_value_1043_; lean_object* v_type_1044_; lean_object* v_continueLet_1045_; 
v_fvarId_1041_ = lean_ctor_get(v_decl_1035_, 0);
v_type_1042_ = lean_ctor_get(v_decl_1035_, 2);
v_value_1043_ = lean_ctor_get(v_decl_1035_, 3);
lean_inc(v_value_1043_);
v_type_1044_ = l_Lean_IR_toIRType(v_type_1042_);
lean_inc(v_type_1044_);
lean_inc_ref(v_k_1036_);
lean_inc(v_fvarId_1041_);
v_continueLet_1045_ = lean_alloc_closure((void*)(l_Lean_IR_ToIR_lowerLet___lam__0___boxed), 8, 3);
lean_closure_set(v_continueLet_1045_, 0, v_fvarId_1041_);
lean_closure_set(v_continueLet_1045_, 1, v_k_1036_);
lean_closure_set(v_continueLet_1045_, 2, v_type_1044_);
switch(lean_obj_tag(v_value_1043_))
{
case 0:
{
lean_object* v_value_1046_; lean_object* v___x_1048_; uint8_t v_isShared_1049_; uint8_t v_isSharedCheck_1056_; 
lean_inc(v_fvarId_1041_);
lean_dec_ref(v_continueLet_1045_);
lean_dec_ref(v_decl_1035_);
v_value_1046_ = lean_ctor_get(v_value_1043_, 0);
v_isSharedCheck_1056_ = !lean_is_exclusive(v_value_1043_);
if (v_isSharedCheck_1056_ == 0)
{
v___x_1048_ = v_value_1043_;
v_isShared_1049_ = v_isSharedCheck_1056_;
goto v_resetjp_1047_;
}
else
{
lean_inc(v_value_1046_);
lean_dec(v_value_1043_);
v___x_1048_ = lean_box(0);
v_isShared_1049_ = v_isSharedCheck_1056_;
goto v_resetjp_1047_;
}
v_resetjp_1047_:
{
lean_object* v___x_1050_; lean_object* v_fst_1051_; lean_object* v___x_1053_; 
v___x_1050_ = l_Lean_IR_ToIR_lowerLitValue(v_value_1046_);
v_fst_1051_ = lean_ctor_get(v___x_1050_, 0);
lean_inc(v_fst_1051_);
lean_dec_ref(v___x_1050_);
if (v_isShared_1049_ == 0)
{
lean_ctor_set_tag(v___x_1048_, 11);
lean_ctor_set(v___x_1048_, 0, v_fst_1051_);
v___x_1053_ = v___x_1048_;
goto v_reusejp_1052_;
}
else
{
lean_object* v_reuseFailAlloc_1055_; 
v_reuseFailAlloc_1055_ = lean_alloc_ctor(11, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1055_, 0, v_fst_1051_);
v___x_1053_ = v_reuseFailAlloc_1055_;
goto v_reusejp_1052_;
}
v_reusejp_1052_:
{
lean_object* v___x_1054_; 
v___x_1054_ = l_Lean_IR_ToIR_lowerLet___lam__0(v_fvarId_1041_, v_k_1036_, v_type_1044_, v___x_1053_, v_a_1037_, v_a_1038_, v_a_1039_);
return v___x_1054_;
}
}
}
case 1:
{
lean_object* v___x_1057_; 
lean_dec_ref(v_continueLet_1045_);
lean_dec(v_type_1044_);
v___x_1057_ = l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_mkErased___redArg(v_decl_1035_, v_k_1036_, v_a_1037_, v_a_1038_, v_a_1039_);
return v___x_1057_;
}
case 4:
{
lean_object* v_fvarId_1058_; lean_object* v_args_1059_; lean_object* v___f_1060_; lean_object* v___x_1061_; 
lean_dec(v_type_1044_);
v_fvarId_1058_ = lean_ctor_get(v_value_1043_, 0);
lean_inc(v_fvarId_1058_);
v_args_1059_ = lean_ctor_get(v_value_1043_, 1);
lean_inc_ref(v_args_1059_);
lean_dec_ref_known(v_value_1043_, 2);
v___f_1060_ = lean_alloc_closure((void*)(l_Lean_IR_ToIR_lowerLet___lam__1___boxed), 7, 2);
lean_closure_set(v___f_1060_, 0, v_args_1059_);
lean_closure_set(v___f_1060_, 1, v_continueLet_1045_);
v___x_1061_ = l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_withGetFVarValue(v_decl_1035_, v_k_1036_, v_fvarId_1058_, v___f_1060_, v_a_1037_, v_a_1038_, v_a_1039_);
lean_dec(v_fvarId_1058_);
return v___x_1061_;
}
case 5:
{
lean_object* v_i_1062_; lean_object* v_args_1063_; lean_object* v___x_1065_; uint8_t v_isShared_1066_; uint8_t v_isSharedCheck_1095_; 
lean_inc(v_fvarId_1041_);
lean_dec_ref(v_continueLet_1045_);
lean_dec_ref(v_decl_1035_);
v_i_1062_ = lean_ctor_get(v_value_1043_, 0);
v_args_1063_ = lean_ctor_get(v_value_1043_, 1);
v_isSharedCheck_1095_ = !lean_is_exclusive(v_value_1043_);
if (v_isSharedCheck_1095_ == 0)
{
v___x_1065_ = v_value_1043_;
v_isShared_1066_ = v_isSharedCheck_1095_;
goto v_resetjp_1064_;
}
else
{
lean_inc(v_args_1063_);
lean_inc(v_i_1062_);
lean_dec(v_value_1043_);
v___x_1065_ = lean_box(0);
v_isShared_1066_ = v_isSharedCheck_1095_;
goto v_resetjp_1064_;
}
v_resetjp_1064_:
{
size_t v_sz_1067_; size_t v___x_1068_; lean_object* v___x_1069_; 
v_sz_1067_ = lean_array_size(v_args_1063_);
v___x_1068_ = ((size_t)0ULL);
v___x_1069_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__3___redArg(v_sz_1067_, v___x_1068_, v_args_1063_, v_a_1037_);
if (lean_obj_tag(v___x_1069_) == 0)
{
lean_object* v_a_1070_; lean_object* v_name_1071_; lean_object* v_cidx_1072_; lean_object* v_size_1073_; lean_object* v_usize_1074_; lean_object* v_ssize_1075_; lean_object* v___x_1077_; uint8_t v_isShared_1078_; uint8_t v_isSharedCheck_1086_; 
v_a_1070_ = lean_ctor_get(v___x_1069_, 0);
lean_inc(v_a_1070_);
lean_dec_ref_known(v___x_1069_, 1);
v_name_1071_ = lean_ctor_get(v_i_1062_, 0);
v_cidx_1072_ = lean_ctor_get(v_i_1062_, 1);
v_size_1073_ = lean_ctor_get(v_i_1062_, 2);
v_usize_1074_ = lean_ctor_get(v_i_1062_, 3);
v_ssize_1075_ = lean_ctor_get(v_i_1062_, 4);
v_isSharedCheck_1086_ = !lean_is_exclusive(v_i_1062_);
if (v_isSharedCheck_1086_ == 0)
{
v___x_1077_ = v_i_1062_;
v_isShared_1078_ = v_isSharedCheck_1086_;
goto v_resetjp_1076_;
}
else
{
lean_inc(v_ssize_1075_);
lean_inc(v_usize_1074_);
lean_inc(v_size_1073_);
lean_inc(v_cidx_1072_);
lean_inc(v_name_1071_);
lean_dec(v_i_1062_);
v___x_1077_ = lean_box(0);
v_isShared_1078_ = v_isSharedCheck_1086_;
goto v_resetjp_1076_;
}
v_resetjp_1076_:
{
lean_object* v___x_1080_; 
if (v_isShared_1078_ == 0)
{
v___x_1080_ = v___x_1077_;
goto v_reusejp_1079_;
}
else
{
lean_object* v_reuseFailAlloc_1085_; 
v_reuseFailAlloc_1085_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1085_, 0, v_name_1071_);
lean_ctor_set(v_reuseFailAlloc_1085_, 1, v_cidx_1072_);
lean_ctor_set(v_reuseFailAlloc_1085_, 2, v_size_1073_);
lean_ctor_set(v_reuseFailAlloc_1085_, 3, v_usize_1074_);
lean_ctor_set(v_reuseFailAlloc_1085_, 4, v_ssize_1075_);
v___x_1080_ = v_reuseFailAlloc_1085_;
goto v_reusejp_1079_;
}
v_reusejp_1079_:
{
lean_object* v___x_1082_; 
if (v_isShared_1066_ == 0)
{
lean_ctor_set_tag(v___x_1065_, 0);
lean_ctor_set(v___x_1065_, 1, v_a_1070_);
lean_ctor_set(v___x_1065_, 0, v___x_1080_);
v___x_1082_ = v___x_1065_;
goto v_reusejp_1081_;
}
else
{
lean_object* v_reuseFailAlloc_1084_; 
v_reuseFailAlloc_1084_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1084_, 0, v___x_1080_);
lean_ctor_set(v_reuseFailAlloc_1084_, 1, v_a_1070_);
v___x_1082_ = v_reuseFailAlloc_1084_;
goto v_reusejp_1081_;
}
v_reusejp_1081_:
{
lean_object* v___x_1083_; 
v___x_1083_ = l_Lean_IR_ToIR_lowerLet___lam__0(v_fvarId_1041_, v_k_1036_, v_type_1044_, v___x_1082_, v_a_1037_, v_a_1038_, v_a_1039_);
return v___x_1083_;
}
}
}
}
else
{
lean_object* v_a_1087_; lean_object* v___x_1089_; uint8_t v_isShared_1090_; uint8_t v_isSharedCheck_1094_; 
lean_del_object(v___x_1065_);
lean_dec_ref(v_i_1062_);
lean_dec(v_type_1044_);
lean_dec(v_fvarId_1041_);
lean_dec_ref(v_k_1036_);
v_a_1087_ = lean_ctor_get(v___x_1069_, 0);
v_isSharedCheck_1094_ = !lean_is_exclusive(v___x_1069_);
if (v_isSharedCheck_1094_ == 0)
{
v___x_1089_ = v___x_1069_;
v_isShared_1090_ = v_isSharedCheck_1094_;
goto v_resetjp_1088_;
}
else
{
lean_inc(v_a_1087_);
lean_dec(v___x_1069_);
v___x_1089_ = lean_box(0);
v_isShared_1090_ = v_isSharedCheck_1094_;
goto v_resetjp_1088_;
}
v_resetjp_1088_:
{
lean_object* v___x_1092_; 
if (v_isShared_1090_ == 0)
{
v___x_1092_ = v___x_1089_;
goto v_reusejp_1091_;
}
else
{
lean_object* v_reuseFailAlloc_1093_; 
v_reuseFailAlloc_1093_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1093_, 0, v_a_1087_);
v___x_1092_ = v_reuseFailAlloc_1093_;
goto v_reusejp_1091_;
}
v_reusejp_1091_:
{
return v___x_1092_;
}
}
}
}
}
case 6:
{
lean_object* v_i_1096_; lean_object* v_var_1097_; lean_object* v___f_1098_; lean_object* v___x_1099_; 
lean_dec(v_type_1044_);
v_i_1096_ = lean_ctor_get(v_value_1043_, 0);
lean_inc(v_i_1096_);
v_var_1097_ = lean_ctor_get(v_value_1043_, 1);
lean_inc(v_var_1097_);
lean_dec_ref_known(v_value_1043_, 2);
v___f_1098_ = lean_alloc_closure((void*)(l_Lean_IR_ToIR_lowerLet___lam__2___boxed), 7, 2);
lean_closure_set(v___f_1098_, 0, v_i_1096_);
lean_closure_set(v___f_1098_, 1, v_continueLet_1045_);
v___x_1099_ = l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_withGetFVarValue(v_decl_1035_, v_k_1036_, v_var_1097_, v___f_1098_, v_a_1037_, v_a_1038_, v_a_1039_);
lean_dec(v_var_1097_);
return v___x_1099_;
}
case 7:
{
lean_object* v_i_1100_; lean_object* v_var_1101_; lean_object* v___f_1102_; lean_object* v___x_1103_; 
lean_dec(v_type_1044_);
v_i_1100_ = lean_ctor_get(v_value_1043_, 0);
lean_inc(v_i_1100_);
v_var_1101_ = lean_ctor_get(v_value_1043_, 1);
lean_inc(v_var_1101_);
lean_dec_ref_known(v_value_1043_, 2);
v___f_1102_ = lean_alloc_closure((void*)(l_Lean_IR_ToIR_lowerLet___lam__3___boxed), 7, 2);
lean_closure_set(v___f_1102_, 0, v_i_1100_);
lean_closure_set(v___f_1102_, 1, v_continueLet_1045_);
v___x_1103_ = l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_withGetFVarValue(v_decl_1035_, v_k_1036_, v_var_1101_, v___f_1102_, v_a_1037_, v_a_1038_, v_a_1039_);
lean_dec(v_var_1101_);
return v___x_1103_;
}
case 8:
{
lean_object* v_n_1104_; lean_object* v_offset_1105_; lean_object* v_var_1106_; lean_object* v___f_1107_; lean_object* v___x_1108_; 
lean_dec(v_type_1044_);
v_n_1104_ = lean_ctor_get(v_value_1043_, 0);
lean_inc(v_n_1104_);
v_offset_1105_ = lean_ctor_get(v_value_1043_, 1);
lean_inc(v_offset_1105_);
v_var_1106_ = lean_ctor_get(v_value_1043_, 2);
lean_inc(v_var_1106_);
lean_dec_ref_known(v_value_1043_, 3);
v___f_1107_ = lean_alloc_closure((void*)(l_Lean_IR_ToIR_lowerLet___lam__4___boxed), 8, 3);
lean_closure_set(v___f_1107_, 0, v_n_1104_);
lean_closure_set(v___f_1107_, 1, v_offset_1105_);
lean_closure_set(v___f_1107_, 2, v_continueLet_1045_);
v___x_1108_ = l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_withGetFVarValue(v_decl_1035_, v_k_1036_, v_var_1106_, v___f_1107_, v_a_1037_, v_a_1038_, v_a_1039_);
lean_dec(v_var_1106_);
return v___x_1108_;
}
case 9:
{
lean_object* v_fn_1109_; lean_object* v_args_1110_; size_t v_sz_1111_; size_t v___x_1112_; lean_object* v___x_1113_; 
lean_inc(v_fvarId_1041_);
lean_dec_ref(v_continueLet_1045_);
lean_dec_ref(v_decl_1035_);
v_fn_1109_ = lean_ctor_get(v_value_1043_, 0);
lean_inc(v_fn_1109_);
v_args_1110_ = lean_ctor_get(v_value_1043_, 1);
lean_inc_ref(v_args_1110_);
lean_dec_ref_known(v_value_1043_, 2);
v_sz_1111_ = lean_array_size(v_args_1110_);
v___x_1112_ = ((size_t)0ULL);
v___x_1113_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__3___redArg(v_sz_1111_, v___x_1112_, v_args_1110_, v_a_1037_);
if (lean_obj_tag(v___x_1113_) == 0)
{
lean_object* v_a_1114_; lean_object* v___x_1115_; 
v_a_1114_ = lean_ctor_get(v___x_1113_, 0);
lean_inc(v_a_1114_);
lean_dec_ref_known(v___x_1113_, 1);
v___x_1115_ = l_Lean_IR_ToIR_getDeclModule___redArg(v_fn_1109_, v_a_1039_);
if (lean_obj_tag(v___x_1115_) == 0)
{
lean_object* v_a_1116_; lean_object* v___x_1117_; lean_object* v___x_1118_; 
v_a_1116_ = lean_ctor_get(v___x_1115_, 0);
lean_inc(v_a_1116_);
lean_dec_ref_known(v___x_1115_, 1);
v___x_1117_ = lean_alloc_ctor(6, 3, 0);
lean_ctor_set(v___x_1117_, 0, v_fn_1109_);
lean_ctor_set(v___x_1117_, 1, v_a_1114_);
lean_ctor_set(v___x_1117_, 2, v_a_1116_);
v___x_1118_ = l_Lean_IR_ToIR_lowerLet___lam__0(v_fvarId_1041_, v_k_1036_, v_type_1044_, v___x_1117_, v_a_1037_, v_a_1038_, v_a_1039_);
return v___x_1118_;
}
else
{
lean_object* v_a_1119_; lean_object* v___x_1121_; uint8_t v_isShared_1122_; uint8_t v_isSharedCheck_1126_; 
lean_dec(v_a_1114_);
lean_dec(v_fn_1109_);
lean_dec(v_type_1044_);
lean_dec(v_fvarId_1041_);
lean_dec_ref(v_k_1036_);
v_a_1119_ = lean_ctor_get(v___x_1115_, 0);
v_isSharedCheck_1126_ = !lean_is_exclusive(v___x_1115_);
if (v_isSharedCheck_1126_ == 0)
{
v___x_1121_ = v___x_1115_;
v_isShared_1122_ = v_isSharedCheck_1126_;
goto v_resetjp_1120_;
}
else
{
lean_inc(v_a_1119_);
lean_dec(v___x_1115_);
v___x_1121_ = lean_box(0);
v_isShared_1122_ = v_isSharedCheck_1126_;
goto v_resetjp_1120_;
}
v_resetjp_1120_:
{
lean_object* v___x_1124_; 
if (v_isShared_1122_ == 0)
{
v___x_1124_ = v___x_1121_;
goto v_reusejp_1123_;
}
else
{
lean_object* v_reuseFailAlloc_1125_; 
v_reuseFailAlloc_1125_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1125_, 0, v_a_1119_);
v___x_1124_ = v_reuseFailAlloc_1125_;
goto v_reusejp_1123_;
}
v_reusejp_1123_:
{
return v___x_1124_;
}
}
}
}
else
{
lean_object* v_a_1127_; lean_object* v___x_1129_; uint8_t v_isShared_1130_; uint8_t v_isSharedCheck_1134_; 
lean_dec(v_fn_1109_);
lean_dec(v_type_1044_);
lean_dec(v_fvarId_1041_);
lean_dec_ref(v_k_1036_);
v_a_1127_ = lean_ctor_get(v___x_1113_, 0);
v_isSharedCheck_1134_ = !lean_is_exclusive(v___x_1113_);
if (v_isSharedCheck_1134_ == 0)
{
v___x_1129_ = v___x_1113_;
v_isShared_1130_ = v_isSharedCheck_1134_;
goto v_resetjp_1128_;
}
else
{
lean_inc(v_a_1127_);
lean_dec(v___x_1113_);
v___x_1129_ = lean_box(0);
v_isShared_1130_ = v_isSharedCheck_1134_;
goto v_resetjp_1128_;
}
v_resetjp_1128_:
{
lean_object* v___x_1132_; 
if (v_isShared_1130_ == 0)
{
v___x_1132_ = v___x_1129_;
goto v_reusejp_1131_;
}
else
{
lean_object* v_reuseFailAlloc_1133_; 
v_reuseFailAlloc_1133_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1133_, 0, v_a_1127_);
v___x_1132_ = v_reuseFailAlloc_1133_;
goto v_reusejp_1131_;
}
v_reusejp_1131_:
{
return v___x_1132_;
}
}
}
}
case 10:
{
lean_object* v_fn_1135_; lean_object* v_args_1136_; size_t v_sz_1137_; size_t v___x_1138_; lean_object* v___x_1139_; 
lean_inc(v_fvarId_1041_);
lean_dec_ref(v_continueLet_1045_);
lean_dec_ref(v_decl_1035_);
v_fn_1135_ = lean_ctor_get(v_value_1043_, 0);
lean_inc(v_fn_1135_);
v_args_1136_ = lean_ctor_get(v_value_1043_, 1);
lean_inc_ref(v_args_1136_);
lean_dec_ref_known(v_value_1043_, 2);
v_sz_1137_ = lean_array_size(v_args_1136_);
v___x_1138_ = ((size_t)0ULL);
v___x_1139_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__3___redArg(v_sz_1137_, v___x_1138_, v_args_1136_, v_a_1037_);
if (lean_obj_tag(v___x_1139_) == 0)
{
lean_object* v_a_1140_; lean_object* v___x_1141_; 
v_a_1140_ = lean_ctor_get(v___x_1139_, 0);
lean_inc(v_a_1140_);
lean_dec_ref_known(v___x_1139_, 1);
v___x_1141_ = l_Lean_IR_ToIR_getDeclModule___redArg(v_fn_1135_, v_a_1039_);
if (lean_obj_tag(v___x_1141_) == 0)
{
lean_object* v_a_1142_; lean_object* v___x_1143_; lean_object* v___x_1144_; 
v_a_1142_ = lean_ctor_get(v___x_1141_, 0);
lean_inc(v_a_1142_);
lean_dec_ref_known(v___x_1141_, 1);
v___x_1143_ = lean_alloc_ctor(7, 3, 0);
lean_ctor_set(v___x_1143_, 0, v_fn_1135_);
lean_ctor_set(v___x_1143_, 1, v_a_1140_);
lean_ctor_set(v___x_1143_, 2, v_a_1142_);
v___x_1144_ = l_Lean_IR_ToIR_lowerLet___lam__0(v_fvarId_1041_, v_k_1036_, v_type_1044_, v___x_1143_, v_a_1037_, v_a_1038_, v_a_1039_);
return v___x_1144_;
}
else
{
lean_object* v_a_1145_; lean_object* v___x_1147_; uint8_t v_isShared_1148_; uint8_t v_isSharedCheck_1152_; 
lean_dec(v_a_1140_);
lean_dec(v_fn_1135_);
lean_dec(v_type_1044_);
lean_dec(v_fvarId_1041_);
lean_dec_ref(v_k_1036_);
v_a_1145_ = lean_ctor_get(v___x_1141_, 0);
v_isSharedCheck_1152_ = !lean_is_exclusive(v___x_1141_);
if (v_isSharedCheck_1152_ == 0)
{
v___x_1147_ = v___x_1141_;
v_isShared_1148_ = v_isSharedCheck_1152_;
goto v_resetjp_1146_;
}
else
{
lean_inc(v_a_1145_);
lean_dec(v___x_1141_);
v___x_1147_ = lean_box(0);
v_isShared_1148_ = v_isSharedCheck_1152_;
goto v_resetjp_1146_;
}
v_resetjp_1146_:
{
lean_object* v___x_1150_; 
if (v_isShared_1148_ == 0)
{
v___x_1150_ = v___x_1147_;
goto v_reusejp_1149_;
}
else
{
lean_object* v_reuseFailAlloc_1151_; 
v_reuseFailAlloc_1151_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1151_, 0, v_a_1145_);
v___x_1150_ = v_reuseFailAlloc_1151_;
goto v_reusejp_1149_;
}
v_reusejp_1149_:
{
return v___x_1150_;
}
}
}
}
else
{
lean_object* v_a_1153_; lean_object* v___x_1155_; uint8_t v_isShared_1156_; uint8_t v_isSharedCheck_1160_; 
lean_dec(v_fn_1135_);
lean_dec(v_type_1044_);
lean_dec(v_fvarId_1041_);
lean_dec_ref(v_k_1036_);
v_a_1153_ = lean_ctor_get(v___x_1139_, 0);
v_isSharedCheck_1160_ = !lean_is_exclusive(v___x_1139_);
if (v_isSharedCheck_1160_ == 0)
{
v___x_1155_ = v___x_1139_;
v_isShared_1156_ = v_isSharedCheck_1160_;
goto v_resetjp_1154_;
}
else
{
lean_inc(v_a_1153_);
lean_dec(v___x_1139_);
v___x_1155_ = lean_box(0);
v_isShared_1156_ = v_isSharedCheck_1160_;
goto v_resetjp_1154_;
}
v_resetjp_1154_:
{
lean_object* v___x_1158_; 
if (v_isShared_1156_ == 0)
{
v___x_1158_ = v___x_1155_;
goto v_reusejp_1157_;
}
else
{
lean_object* v_reuseFailAlloc_1159_; 
v_reuseFailAlloc_1159_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1159_, 0, v_a_1153_);
v___x_1158_ = v_reuseFailAlloc_1159_;
goto v_reusejp_1157_;
}
v_reusejp_1157_:
{
return v___x_1158_;
}
}
}
}
case 11:
{
lean_object* v_n_1161_; lean_object* v_var_1162_; lean_object* v___f_1163_; lean_object* v___x_1164_; 
lean_dec(v_type_1044_);
v_n_1161_ = lean_ctor_get(v_value_1043_, 0);
lean_inc(v_n_1161_);
v_var_1162_ = lean_ctor_get(v_value_1043_, 1);
lean_inc(v_var_1162_);
lean_dec_ref_known(v_value_1043_, 2);
v___f_1163_ = lean_alloc_closure((void*)(l_Lean_IR_ToIR_lowerLet___lam__5___boxed), 7, 2);
lean_closure_set(v___f_1163_, 0, v_n_1161_);
lean_closure_set(v___f_1163_, 1, v_continueLet_1045_);
v___x_1164_ = l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_withGetFVarValue(v_decl_1035_, v_k_1036_, v_var_1162_, v___f_1163_, v_a_1037_, v_a_1038_, v_a_1039_);
lean_dec(v_var_1162_);
return v___x_1164_;
}
case 12:
{
lean_object* v_var_1165_; lean_object* v_i_1166_; uint8_t v_updateHeader_1167_; lean_object* v_args_1168_; lean_object* v___x_1169_; lean_object* v___f_1170_; lean_object* v___x_1171_; 
lean_dec(v_type_1044_);
v_var_1165_ = lean_ctor_get(v_value_1043_, 0);
lean_inc(v_var_1165_);
v_i_1166_ = lean_ctor_get(v_value_1043_, 1);
lean_inc_ref(v_i_1166_);
v_updateHeader_1167_ = lean_ctor_get_uint8(v_value_1043_, sizeof(void*)*3);
v_args_1168_ = lean_ctor_get(v_value_1043_, 2);
lean_inc_ref(v_args_1168_);
lean_dec_ref_known(v_value_1043_, 3);
v___x_1169_ = lean_box(v_updateHeader_1167_);
v___f_1170_ = lean_alloc_closure((void*)(l_Lean_IR_ToIR_lowerLet___lam__6___boxed), 9, 4);
lean_closure_set(v___f_1170_, 0, v_args_1168_);
lean_closure_set(v___f_1170_, 1, v_i_1166_);
lean_closure_set(v___f_1170_, 2, v___x_1169_);
lean_closure_set(v___f_1170_, 3, v_continueLet_1045_);
v___x_1171_ = l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_withGetFVarValue(v_decl_1035_, v_k_1036_, v_var_1165_, v___f_1170_, v_a_1037_, v_a_1038_, v_a_1039_);
lean_dec(v_var_1165_);
return v___x_1171_;
}
case 13:
{
lean_object* v_ty_1172_; lean_object* v_fvarId_1173_; lean_object* v___f_1174_; lean_object* v___x_1175_; 
lean_dec(v_type_1044_);
v_ty_1172_ = lean_ctor_get(v_value_1043_, 0);
lean_inc_ref(v_ty_1172_);
v_fvarId_1173_ = lean_ctor_get(v_value_1043_, 1);
lean_inc(v_fvarId_1173_);
lean_dec_ref_known(v_value_1043_, 2);
v___f_1174_ = lean_alloc_closure((void*)(l_Lean_IR_ToIR_lowerLet___lam__7___boxed), 7, 2);
lean_closure_set(v___f_1174_, 0, v_ty_1172_);
lean_closure_set(v___f_1174_, 1, v_continueLet_1045_);
v___x_1175_ = l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_withGetFVarValue(v_decl_1035_, v_k_1036_, v_fvarId_1173_, v___f_1174_, v_a_1037_, v_a_1038_, v_a_1039_);
lean_dec(v_fvarId_1173_);
return v___x_1175_;
}
case 14:
{
lean_object* v_fvarId_1176_; lean_object* v___f_1177_; lean_object* v___x_1178_; 
lean_dec(v_type_1044_);
v_fvarId_1176_ = lean_ctor_get(v_value_1043_, 0);
lean_inc(v_fvarId_1176_);
lean_dec_ref_known(v_value_1043_, 1);
v___f_1177_ = lean_alloc_closure((void*)(l_Lean_IR_ToIR_lowerLet___lam__8___boxed), 6, 1);
lean_closure_set(v___f_1177_, 0, v_continueLet_1045_);
v___x_1178_ = l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_withGetFVarValue(v_decl_1035_, v_k_1036_, v_fvarId_1176_, v___f_1177_, v_a_1037_, v_a_1038_, v_a_1039_);
lean_dec(v_fvarId_1176_);
return v___x_1178_;
}
default: 
{
lean_object* v_fvarId_1179_; lean_object* v___f_1180_; lean_object* v___x_1181_; 
lean_dec(v_type_1044_);
v_fvarId_1179_ = lean_ctor_get(v_value_1043_, 0);
lean_inc(v_fvarId_1179_);
lean_dec_ref_known(v_value_1043_, 1);
v___f_1180_ = lean_alloc_closure((void*)(l_Lean_IR_ToIR_lowerLet___lam__9___boxed), 6, 1);
lean_closure_set(v___f_1180_, 0, v_continueLet_1045_);
v___x_1181_ = l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_withGetFVarValue(v_decl_1035_, v_k_1036_, v_fvarId_1179_, v___f_1180_, v_a_1037_, v_a_1038_, v_a_1039_);
lean_dec(v_fvarId_1179_);
return v___x_1181_;
}
}
}
}
static lean_object* _init_l_Lean_IR_ToIR_lowerCode___closed__3(void){
_start:
{
lean_object* v___x_1185_; lean_object* v___x_1186_; lean_object* v___x_1187_; lean_object* v___x_1188_; lean_object* v___x_1189_; lean_object* v___x_1190_; 
v___x_1185_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__2));
v___x_1186_ = lean_unsigned_to_nat(15u);
v___x_1187_ = lean_unsigned_to_nat(139u);
v___x_1188_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__1));
v___x_1189_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__0));
v___x_1190_ = l_mkPanicMessageWithDecl(v___x_1189_, v___x_1188_, v___x_1187_, v___x_1186_, v___x_1185_);
return v___x_1190_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerAlt(lean_object* v_a_1191_, lean_object* v_a_1192_, lean_object* v_a_1193_, lean_object* v_a_1194_){
_start:
{
if (lean_obj_tag(v_a_1191_) == 1)
{
lean_object* v_info_1196_; lean_object* v_code_1197_; lean_object* v___x_1199_; uint8_t v_isShared_1200_; uint8_t v_isSharedCheck_1233_; 
v_info_1196_ = lean_ctor_get(v_a_1191_, 0);
v_code_1197_ = lean_ctor_get(v_a_1191_, 1);
v_isSharedCheck_1233_ = !lean_is_exclusive(v_a_1191_);
if (v_isSharedCheck_1233_ == 0)
{
v___x_1199_ = v_a_1191_;
v_isShared_1200_ = v_isSharedCheck_1233_;
goto v_resetjp_1198_;
}
else
{
lean_inc(v_code_1197_);
lean_inc(v_info_1196_);
lean_dec(v_a_1191_);
v___x_1199_ = lean_box(0);
v_isShared_1200_ = v_isSharedCheck_1233_;
goto v_resetjp_1198_;
}
v_resetjp_1198_:
{
lean_object* v___x_1201_; 
v___x_1201_ = l_Lean_IR_ToIR_lowerCode(v_code_1197_, v_a_1192_, v_a_1193_, v_a_1194_);
if (lean_obj_tag(v___x_1201_) == 0)
{
lean_object* v_a_1202_; lean_object* v___x_1204_; uint8_t v_isShared_1205_; uint8_t v_isSharedCheck_1224_; 
v_a_1202_ = lean_ctor_get(v___x_1201_, 0);
v_isSharedCheck_1224_ = !lean_is_exclusive(v___x_1201_);
if (v_isSharedCheck_1224_ == 0)
{
v___x_1204_ = v___x_1201_;
v_isShared_1205_ = v_isSharedCheck_1224_;
goto v_resetjp_1203_;
}
else
{
lean_inc(v_a_1202_);
lean_dec(v___x_1201_);
v___x_1204_ = lean_box(0);
v_isShared_1205_ = v_isSharedCheck_1224_;
goto v_resetjp_1203_;
}
v_resetjp_1203_:
{
lean_object* v_name_1206_; lean_object* v_cidx_1207_; lean_object* v_size_1208_; lean_object* v_usize_1209_; lean_object* v_ssize_1210_; lean_object* v___x_1212_; uint8_t v_isShared_1213_; uint8_t v_isSharedCheck_1223_; 
v_name_1206_ = lean_ctor_get(v_info_1196_, 0);
v_cidx_1207_ = lean_ctor_get(v_info_1196_, 1);
v_size_1208_ = lean_ctor_get(v_info_1196_, 2);
v_usize_1209_ = lean_ctor_get(v_info_1196_, 3);
v_ssize_1210_ = lean_ctor_get(v_info_1196_, 4);
v_isSharedCheck_1223_ = !lean_is_exclusive(v_info_1196_);
if (v_isSharedCheck_1223_ == 0)
{
v___x_1212_ = v_info_1196_;
v_isShared_1213_ = v_isSharedCheck_1223_;
goto v_resetjp_1211_;
}
else
{
lean_inc(v_ssize_1210_);
lean_inc(v_usize_1209_);
lean_inc(v_size_1208_);
lean_inc(v_cidx_1207_);
lean_inc(v_name_1206_);
lean_dec(v_info_1196_);
v___x_1212_ = lean_box(0);
v_isShared_1213_ = v_isSharedCheck_1223_;
goto v_resetjp_1211_;
}
v_resetjp_1211_:
{
lean_object* v___x_1215_; 
if (v_isShared_1213_ == 0)
{
v___x_1215_ = v___x_1212_;
goto v_reusejp_1214_;
}
else
{
lean_object* v_reuseFailAlloc_1222_; 
v_reuseFailAlloc_1222_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1222_, 0, v_name_1206_);
lean_ctor_set(v_reuseFailAlloc_1222_, 1, v_cidx_1207_);
lean_ctor_set(v_reuseFailAlloc_1222_, 2, v_size_1208_);
lean_ctor_set(v_reuseFailAlloc_1222_, 3, v_usize_1209_);
lean_ctor_set(v_reuseFailAlloc_1222_, 4, v_ssize_1210_);
v___x_1215_ = v_reuseFailAlloc_1222_;
goto v_reusejp_1214_;
}
v_reusejp_1214_:
{
lean_object* v___x_1217_; 
if (v_isShared_1200_ == 0)
{
lean_ctor_set_tag(v___x_1199_, 0);
lean_ctor_set(v___x_1199_, 1, v_a_1202_);
lean_ctor_set(v___x_1199_, 0, v___x_1215_);
v___x_1217_ = v___x_1199_;
goto v_reusejp_1216_;
}
else
{
lean_object* v_reuseFailAlloc_1221_; 
v_reuseFailAlloc_1221_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1221_, 0, v___x_1215_);
lean_ctor_set(v_reuseFailAlloc_1221_, 1, v_a_1202_);
v___x_1217_ = v_reuseFailAlloc_1221_;
goto v_reusejp_1216_;
}
v_reusejp_1216_:
{
lean_object* v___x_1219_; 
if (v_isShared_1205_ == 0)
{
lean_ctor_set(v___x_1204_, 0, v___x_1217_);
v___x_1219_ = v___x_1204_;
goto v_reusejp_1218_;
}
else
{
lean_object* v_reuseFailAlloc_1220_; 
v_reuseFailAlloc_1220_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1220_, 0, v___x_1217_);
v___x_1219_ = v_reuseFailAlloc_1220_;
goto v_reusejp_1218_;
}
v_reusejp_1218_:
{
return v___x_1219_;
}
}
}
}
}
}
else
{
lean_object* v_a_1225_; lean_object* v___x_1227_; uint8_t v_isShared_1228_; uint8_t v_isSharedCheck_1232_; 
lean_del_object(v___x_1199_);
lean_dec_ref(v_info_1196_);
v_a_1225_ = lean_ctor_get(v___x_1201_, 0);
v_isSharedCheck_1232_ = !lean_is_exclusive(v___x_1201_);
if (v_isSharedCheck_1232_ == 0)
{
v___x_1227_ = v___x_1201_;
v_isShared_1228_ = v_isSharedCheck_1232_;
goto v_resetjp_1226_;
}
else
{
lean_inc(v_a_1225_);
lean_dec(v___x_1201_);
v___x_1227_ = lean_box(0);
v_isShared_1228_ = v_isSharedCheck_1232_;
goto v_resetjp_1226_;
}
v_resetjp_1226_:
{
lean_object* v___x_1230_; 
if (v_isShared_1228_ == 0)
{
v___x_1230_ = v___x_1227_;
goto v_reusejp_1229_;
}
else
{
lean_object* v_reuseFailAlloc_1231_; 
v_reuseFailAlloc_1231_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1231_, 0, v_a_1225_);
v___x_1230_ = v_reuseFailAlloc_1231_;
goto v_reusejp_1229_;
}
v_reusejp_1229_:
{
return v___x_1230_;
}
}
}
}
}
else
{
lean_object* v_code_1234_; lean_object* v___x_1236_; uint8_t v_isShared_1237_; uint8_t v_isSharedCheck_1258_; 
v_code_1234_ = lean_ctor_get(v_a_1191_, 0);
v_isSharedCheck_1258_ = !lean_is_exclusive(v_a_1191_);
if (v_isSharedCheck_1258_ == 0)
{
v___x_1236_ = v_a_1191_;
v_isShared_1237_ = v_isSharedCheck_1258_;
goto v_resetjp_1235_;
}
else
{
lean_inc(v_code_1234_);
lean_dec(v_a_1191_);
v___x_1236_ = lean_box(0);
v_isShared_1237_ = v_isSharedCheck_1258_;
goto v_resetjp_1235_;
}
v_resetjp_1235_:
{
lean_object* v___x_1238_; 
v___x_1238_ = l_Lean_IR_ToIR_lowerCode(v_code_1234_, v_a_1192_, v_a_1193_, v_a_1194_);
if (lean_obj_tag(v___x_1238_) == 0)
{
lean_object* v_a_1239_; lean_object* v___x_1241_; uint8_t v_isShared_1242_; uint8_t v_isSharedCheck_1249_; 
v_a_1239_ = lean_ctor_get(v___x_1238_, 0);
v_isSharedCheck_1249_ = !lean_is_exclusive(v___x_1238_);
if (v_isSharedCheck_1249_ == 0)
{
v___x_1241_ = v___x_1238_;
v_isShared_1242_ = v_isSharedCheck_1249_;
goto v_resetjp_1240_;
}
else
{
lean_inc(v_a_1239_);
lean_dec(v___x_1238_);
v___x_1241_ = lean_box(0);
v_isShared_1242_ = v_isSharedCheck_1249_;
goto v_resetjp_1240_;
}
v_resetjp_1240_:
{
lean_object* v___x_1244_; 
if (v_isShared_1237_ == 0)
{
lean_ctor_set_tag(v___x_1236_, 1);
lean_ctor_set(v___x_1236_, 0, v_a_1239_);
v___x_1244_ = v___x_1236_;
goto v_reusejp_1243_;
}
else
{
lean_object* v_reuseFailAlloc_1248_; 
v_reuseFailAlloc_1248_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1248_, 0, v_a_1239_);
v___x_1244_ = v_reuseFailAlloc_1248_;
goto v_reusejp_1243_;
}
v_reusejp_1243_:
{
lean_object* v___x_1246_; 
if (v_isShared_1242_ == 0)
{
lean_ctor_set(v___x_1241_, 0, v___x_1244_);
v___x_1246_ = v___x_1241_;
goto v_reusejp_1245_;
}
else
{
lean_object* v_reuseFailAlloc_1247_; 
v_reuseFailAlloc_1247_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1247_, 0, v___x_1244_);
v___x_1246_ = v_reuseFailAlloc_1247_;
goto v_reusejp_1245_;
}
v_reusejp_1245_:
{
return v___x_1246_;
}
}
}
}
else
{
lean_object* v_a_1250_; lean_object* v___x_1252_; uint8_t v_isShared_1253_; uint8_t v_isSharedCheck_1257_; 
lean_del_object(v___x_1236_);
v_a_1250_ = lean_ctor_get(v___x_1238_, 0);
v_isSharedCheck_1257_ = !lean_is_exclusive(v___x_1238_);
if (v_isSharedCheck_1257_ == 0)
{
v___x_1252_ = v___x_1238_;
v_isShared_1253_ = v_isSharedCheck_1257_;
goto v_resetjp_1251_;
}
else
{
lean_inc(v_a_1250_);
lean_dec(v___x_1238_);
v___x_1252_ = lean_box(0);
v_isShared_1253_ = v_isSharedCheck_1257_;
goto v_resetjp_1251_;
}
v_resetjp_1251_:
{
lean_object* v___x_1255_; 
if (v_isShared_1253_ == 0)
{
v___x_1255_ = v___x_1252_;
goto v_reusejp_1254_;
}
else
{
lean_object* v_reuseFailAlloc_1256_; 
v_reuseFailAlloc_1256_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1256_, 0, v_a_1250_);
v___x_1255_ = v_reuseFailAlloc_1256_;
goto v_reusejp_1254_;
}
v_reusejp_1254_:
{
return v___x_1255_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__4(size_t v_sz_1259_, size_t v_i_1260_, lean_object* v_bs_1261_, lean_object* v___y_1262_, lean_object* v___y_1263_, lean_object* v___y_1264_){
_start:
{
uint8_t v___x_1266_; 
v___x_1266_ = lean_usize_dec_lt(v_i_1260_, v_sz_1259_);
if (v___x_1266_ == 0)
{
lean_object* v___x_1267_; 
v___x_1267_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1267_, 0, v_bs_1261_);
return v___x_1267_;
}
else
{
lean_object* v_v_1268_; lean_object* v___x_1269_; lean_object* v_bs_x27_1270_; lean_object* v___x_1271_; 
v_v_1268_ = lean_array_uget(v_bs_1261_, v_i_1260_);
v___x_1269_ = lean_unsigned_to_nat(0u);
v_bs_x27_1270_ = lean_array_uset(v_bs_1261_, v_i_1260_, v___x_1269_);
v___x_1271_ = l_Lean_IR_ToIR_lowerAlt(v_v_1268_, v___y_1262_, v___y_1263_, v___y_1264_);
if (lean_obj_tag(v___x_1271_) == 0)
{
lean_object* v_a_1272_; size_t v___x_1273_; size_t v___x_1274_; lean_object* v___x_1275_; 
v_a_1272_ = lean_ctor_get(v___x_1271_, 0);
lean_inc(v_a_1272_);
lean_dec_ref_known(v___x_1271_, 1);
v___x_1273_ = ((size_t)1ULL);
v___x_1274_ = lean_usize_add(v_i_1260_, v___x_1273_);
v___x_1275_ = lean_array_uset(v_bs_x27_1270_, v_i_1260_, v_a_1272_);
v_i_1260_ = v___x_1274_;
v_bs_1261_ = v___x_1275_;
goto _start;
}
else
{
lean_object* v_a_1277_; lean_object* v___x_1279_; uint8_t v_isShared_1280_; uint8_t v_isSharedCheck_1284_; 
lean_dec_ref(v_bs_x27_1270_);
v_a_1277_ = lean_ctor_get(v___x_1271_, 0);
v_isSharedCheck_1284_ = !lean_is_exclusive(v___x_1271_);
if (v_isSharedCheck_1284_ == 0)
{
v___x_1279_ = v___x_1271_;
v_isShared_1280_ = v_isSharedCheck_1284_;
goto v_resetjp_1278_;
}
else
{
lean_inc(v_a_1277_);
lean_dec(v___x_1271_);
v___x_1279_ = lean_box(0);
v_isShared_1280_ = v_isSharedCheck_1284_;
goto v_resetjp_1278_;
}
v_resetjp_1278_:
{
lean_object* v___x_1282_; 
if (v_isShared_1280_ == 0)
{
v___x_1282_ = v___x_1279_;
goto v_reusejp_1281_;
}
else
{
lean_object* v_reuseFailAlloc_1283_; 
v_reuseFailAlloc_1283_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1283_, 0, v_a_1277_);
v___x_1282_ = v_reuseFailAlloc_1283_;
goto v_reusejp_1281_;
}
v_reusejp_1281_:
{
return v___x_1282_;
}
}
}
}
}
}
static lean_object* _init_l_Lean_IR_ToIR_lowerCode___closed__5(void){
_start:
{
lean_object* v___x_1286_; lean_object* v___x_1287_; lean_object* v___x_1288_; lean_object* v___x_1289_; lean_object* v___x_1290_; lean_object* v___x_1291_; 
v___x_1286_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__4));
v___x_1287_ = lean_unsigned_to_nat(53u);
v___x_1288_ = lean_unsigned_to_nat(106u);
v___x_1289_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__1));
v___x_1290_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__0));
v___x_1291_ = l_mkPanicMessageWithDecl(v___x_1290_, v___x_1289_, v___x_1288_, v___x_1287_, v___x_1286_);
return v___x_1291_;
}
}
static lean_object* _init_l_Lean_IR_ToIR_lowerCode___closed__6(void){
_start:
{
lean_object* v___x_1292_; lean_object* v___x_1293_; lean_object* v___x_1294_; lean_object* v___x_1295_; lean_object* v___x_1296_; lean_object* v___x_1297_; 
v___x_1292_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__4));
v___x_1293_ = lean_unsigned_to_nat(44u);
v___x_1294_ = lean_unsigned_to_nat(117u);
v___x_1295_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__1));
v___x_1296_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__0));
v___x_1297_ = l_mkPanicMessageWithDecl(v___x_1296_, v___x_1295_, v___x_1294_, v___x_1293_, v___x_1292_);
return v___x_1297_;
}
}
static lean_object* _init_l_Lean_IR_ToIR_lowerCode___closed__7(void){
_start:
{
lean_object* v___x_1298_; lean_object* v___x_1299_; lean_object* v___x_1300_; lean_object* v___x_1301_; lean_object* v___x_1302_; lean_object* v___x_1303_; 
v___x_1298_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__4));
v___x_1299_ = lean_unsigned_to_nat(44u);
v___x_1300_ = lean_unsigned_to_nat(125u);
v___x_1301_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__1));
v___x_1302_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__0));
v___x_1303_ = l_mkPanicMessageWithDecl(v___x_1302_, v___x_1301_, v___x_1300_, v___x_1299_, v___x_1298_);
return v___x_1303_;
}
}
static lean_object* _init_l_Lean_IR_ToIR_lowerCode___closed__8(void){
_start:
{
lean_object* v___x_1304_; lean_object* v___x_1305_; lean_object* v___x_1306_; lean_object* v___x_1307_; lean_object* v___x_1308_; lean_object* v___x_1309_; 
v___x_1304_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__4));
v___x_1305_ = lean_unsigned_to_nat(34u);
v___x_1306_ = lean_unsigned_to_nat(124u);
v___x_1307_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__1));
v___x_1308_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__0));
v___x_1309_ = l_mkPanicMessageWithDecl(v___x_1308_, v___x_1307_, v___x_1306_, v___x_1305_, v___x_1304_);
return v___x_1309_;
}
}
static lean_object* _init_l_Lean_IR_ToIR_lowerCode___closed__9(void){
_start:
{
lean_object* v___x_1310_; lean_object* v___x_1311_; lean_object* v___x_1312_; lean_object* v___x_1313_; lean_object* v___x_1314_; lean_object* v___x_1315_; 
v___x_1310_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__4));
v___x_1311_ = lean_unsigned_to_nat(44u);
v___x_1312_ = lean_unsigned_to_nat(121u);
v___x_1313_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__1));
v___x_1314_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__0));
v___x_1315_ = l_mkPanicMessageWithDecl(v___x_1314_, v___x_1313_, v___x_1312_, v___x_1311_, v___x_1310_);
return v___x_1315_;
}
}
static lean_object* _init_l_Lean_IR_ToIR_lowerCode___closed__10(void){
_start:
{
lean_object* v___x_1316_; lean_object* v___x_1317_; lean_object* v___x_1318_; lean_object* v___x_1319_; lean_object* v___x_1320_; lean_object* v___x_1321_; 
v___x_1316_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__4));
v___x_1317_ = lean_unsigned_to_nat(34u);
v___x_1318_ = lean_unsigned_to_nat(120u);
v___x_1319_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__1));
v___x_1320_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__0));
v___x_1321_ = l_mkPanicMessageWithDecl(v___x_1320_, v___x_1319_, v___x_1318_, v___x_1317_, v___x_1316_);
return v___x_1321_;
}
}
static lean_object* _init_l_Lean_IR_ToIR_lowerCode___closed__11(void){
_start:
{
lean_object* v___x_1322_; lean_object* v___x_1323_; lean_object* v___x_1324_; lean_object* v___x_1325_; lean_object* v___x_1326_; lean_object* v___x_1327_; 
v___x_1322_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__4));
v___x_1323_ = lean_unsigned_to_nat(41u);
v___x_1324_ = lean_unsigned_to_nat(128u);
v___x_1325_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__1));
v___x_1326_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__0));
v___x_1327_ = l_mkPanicMessageWithDecl(v___x_1326_, v___x_1325_, v___x_1324_, v___x_1323_, v___x_1322_);
return v___x_1327_;
}
}
static lean_object* _init_l_Lean_IR_ToIR_lowerCode___closed__12(void){
_start:
{
lean_object* v___x_1328_; lean_object* v___x_1329_; lean_object* v___x_1330_; lean_object* v___x_1331_; lean_object* v___x_1332_; lean_object* v___x_1333_; 
v___x_1328_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__4));
v___x_1329_ = lean_unsigned_to_nat(41u);
v___x_1330_ = lean_unsigned_to_nat(131u);
v___x_1331_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__1));
v___x_1332_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__0));
v___x_1333_ = l_mkPanicMessageWithDecl(v___x_1332_, v___x_1331_, v___x_1330_, v___x_1329_, v___x_1328_);
return v___x_1333_;
}
}
static lean_object* _init_l_Lean_IR_ToIR_lowerCode___closed__13(void){
_start:
{
lean_object* v___x_1334_; lean_object* v___x_1335_; lean_object* v___x_1336_; lean_object* v___x_1337_; lean_object* v___x_1338_; lean_object* v___x_1339_; 
v___x_1334_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__4));
v___x_1335_ = lean_unsigned_to_nat(41u);
v___x_1336_ = lean_unsigned_to_nat(134u);
v___x_1337_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__1));
v___x_1338_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__0));
v___x_1339_ = l_mkPanicMessageWithDecl(v___x_1338_, v___x_1337_, v___x_1336_, v___x_1335_, v___x_1334_);
return v___x_1339_;
}
}
static lean_object* _init_l_Lean_IR_ToIR_lowerCode___closed__14(void){
_start:
{
lean_object* v___x_1340_; lean_object* v___x_1341_; lean_object* v___x_1342_; lean_object* v___x_1343_; lean_object* v___x_1344_; lean_object* v___x_1345_; 
v___x_1340_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__4));
v___x_1341_ = lean_unsigned_to_nat(41u);
v___x_1342_ = lean_unsigned_to_nat(137u);
v___x_1343_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__1));
v___x_1344_ = ((lean_object*)(l_Lean_IR_ToIR_lowerCode___closed__0));
v___x_1345_ = l_mkPanicMessageWithDecl(v___x_1344_, v___x_1343_, v___x_1342_, v___x_1341_, v___x_1340_);
return v___x_1345_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerCode(lean_object* v_c_1346_, lean_object* v_a_1347_, lean_object* v_a_1348_, lean_object* v_a_1349_){
_start:
{
switch(lean_obj_tag(v_c_1346_))
{
case 0:
{
lean_object* v_decl_1351_; lean_object* v_k_1352_; lean_object* v___x_1353_; 
v_decl_1351_ = lean_ctor_get(v_c_1346_, 0);
lean_inc_ref(v_decl_1351_);
v_k_1352_ = lean_ctor_get(v_c_1346_, 1);
lean_inc_ref(v_k_1352_);
lean_dec_ref_known(v_c_1346_, 2);
v___x_1353_ = l_Lean_IR_ToIR_lowerLet(v_decl_1351_, v_k_1352_, v_a_1347_, v_a_1348_, v_a_1349_);
return v___x_1353_;
}
case 1:
{
lean_object* v___x_1354_; lean_object* v___x_1355_; 
lean_dec_ref_known(v_c_1346_, 2);
v___x_1354_ = lean_obj_once(&l_Lean_IR_ToIR_lowerCode___closed__3, &l_Lean_IR_ToIR_lowerCode___closed__3_once, _init_l_Lean_IR_ToIR_lowerCode___closed__3);
v___x_1355_ = l_panic___at___00Lean_IR_ToIR_lowerCode_spec__1(v___x_1354_, v_a_1347_, v_a_1348_, v_a_1349_);
return v___x_1355_;
}
case 2:
{
lean_object* v_decl_1356_; lean_object* v_k_1357_; lean_object* v_fvarId_1358_; lean_object* v_params_1359_; lean_object* v_value_1360_; lean_object* v___x_1361_; 
v_decl_1356_ = lean_ctor_get(v_c_1346_, 0);
lean_inc_ref(v_decl_1356_);
v_k_1357_ = lean_ctor_get(v_c_1346_, 1);
lean_inc_ref(v_k_1357_);
lean_dec_ref_known(v_c_1346_, 2);
v_fvarId_1358_ = lean_ctor_get(v_decl_1356_, 0);
lean_inc(v_fvarId_1358_);
v_params_1359_ = lean_ctor_get(v_decl_1356_, 2);
lean_inc_ref(v_params_1359_);
v_value_1360_ = lean_ctor_get(v_decl_1356_, 4);
lean_inc_ref(v_value_1360_);
lean_dec_ref(v_decl_1356_);
v___x_1361_ = l_Lean_IR_ToIR_bindJoinPoint___redArg(v_fvarId_1358_, v_a_1347_);
if (lean_obj_tag(v___x_1361_) == 0)
{
lean_object* v_a_1362_; size_t v_sz_1363_; size_t v___x_1364_; lean_object* v___x_1365_; 
v_a_1362_ = lean_ctor_get(v___x_1361_, 0);
lean_inc(v_a_1362_);
lean_dec_ref_known(v___x_1361_, 1);
v_sz_1363_ = lean_array_size(v_params_1359_);
v___x_1364_ = ((size_t)0ULL);
v___x_1365_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__2___redArg(v_sz_1363_, v___x_1364_, v_params_1359_, v_a_1347_);
if (lean_obj_tag(v___x_1365_) == 0)
{
lean_object* v_a_1366_; lean_object* v___x_1367_; 
v_a_1366_ = lean_ctor_get(v___x_1365_, 0);
lean_inc(v_a_1366_);
lean_dec_ref_known(v___x_1365_, 1);
v___x_1367_ = l_Lean_IR_ToIR_lowerCode(v_value_1360_, v_a_1347_, v_a_1348_, v_a_1349_);
if (lean_obj_tag(v___x_1367_) == 0)
{
lean_object* v_a_1368_; lean_object* v___x_1369_; 
v_a_1368_ = lean_ctor_get(v___x_1367_, 0);
lean_inc(v_a_1368_);
lean_dec_ref_known(v___x_1367_, 1);
v___x_1369_ = l_Lean_IR_ToIR_lowerCode(v_k_1357_, v_a_1347_, v_a_1348_, v_a_1349_);
if (lean_obj_tag(v___x_1369_) == 0)
{
lean_object* v_a_1370_; lean_object* v___x_1372_; uint8_t v_isShared_1373_; uint8_t v_isSharedCheck_1378_; 
v_a_1370_ = lean_ctor_get(v___x_1369_, 0);
v_isSharedCheck_1378_ = !lean_is_exclusive(v___x_1369_);
if (v_isSharedCheck_1378_ == 0)
{
v___x_1372_ = v___x_1369_;
v_isShared_1373_ = v_isSharedCheck_1378_;
goto v_resetjp_1371_;
}
else
{
lean_inc(v_a_1370_);
lean_dec(v___x_1369_);
v___x_1372_ = lean_box(0);
v_isShared_1373_ = v_isSharedCheck_1378_;
goto v_resetjp_1371_;
}
v_resetjp_1371_:
{
lean_object* v___x_1374_; lean_object* v___x_1376_; 
v___x_1374_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_1374_, 0, v_a_1362_);
lean_ctor_set(v___x_1374_, 1, v_a_1366_);
lean_ctor_set(v___x_1374_, 2, v_a_1368_);
lean_ctor_set(v___x_1374_, 3, v_a_1370_);
if (v_isShared_1373_ == 0)
{
lean_ctor_set(v___x_1372_, 0, v___x_1374_);
v___x_1376_ = v___x_1372_;
goto v_reusejp_1375_;
}
else
{
lean_object* v_reuseFailAlloc_1377_; 
v_reuseFailAlloc_1377_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1377_, 0, v___x_1374_);
v___x_1376_ = v_reuseFailAlloc_1377_;
goto v_reusejp_1375_;
}
v_reusejp_1375_:
{
return v___x_1376_;
}
}
}
else
{
lean_dec(v_a_1368_);
lean_dec(v_a_1366_);
lean_dec(v_a_1362_);
return v___x_1369_;
}
}
else
{
lean_dec(v_a_1366_);
lean_dec(v_a_1362_);
lean_dec_ref(v_k_1357_);
return v___x_1367_;
}
}
else
{
lean_object* v_a_1379_; lean_object* v___x_1381_; uint8_t v_isShared_1382_; uint8_t v_isSharedCheck_1386_; 
lean_dec(v_a_1362_);
lean_dec_ref(v_value_1360_);
lean_dec_ref(v_k_1357_);
v_a_1379_ = lean_ctor_get(v___x_1365_, 0);
v_isSharedCheck_1386_ = !lean_is_exclusive(v___x_1365_);
if (v_isSharedCheck_1386_ == 0)
{
v___x_1381_ = v___x_1365_;
v_isShared_1382_ = v_isSharedCheck_1386_;
goto v_resetjp_1380_;
}
else
{
lean_inc(v_a_1379_);
lean_dec(v___x_1365_);
v___x_1381_ = lean_box(0);
v_isShared_1382_ = v_isSharedCheck_1386_;
goto v_resetjp_1380_;
}
v_resetjp_1380_:
{
lean_object* v___x_1384_; 
if (v_isShared_1382_ == 0)
{
v___x_1384_ = v___x_1381_;
goto v_reusejp_1383_;
}
else
{
lean_object* v_reuseFailAlloc_1385_; 
v_reuseFailAlloc_1385_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1385_, 0, v_a_1379_);
v___x_1384_ = v_reuseFailAlloc_1385_;
goto v_reusejp_1383_;
}
v_reusejp_1383_:
{
return v___x_1384_;
}
}
}
}
else
{
lean_object* v_a_1387_; lean_object* v___x_1389_; uint8_t v_isShared_1390_; uint8_t v_isSharedCheck_1394_; 
lean_dec_ref(v_value_1360_);
lean_dec_ref(v_params_1359_);
lean_dec_ref(v_k_1357_);
v_a_1387_ = lean_ctor_get(v___x_1361_, 0);
v_isSharedCheck_1394_ = !lean_is_exclusive(v___x_1361_);
if (v_isSharedCheck_1394_ == 0)
{
v___x_1389_ = v___x_1361_;
v_isShared_1390_ = v_isSharedCheck_1394_;
goto v_resetjp_1388_;
}
else
{
lean_inc(v_a_1387_);
lean_dec(v___x_1361_);
v___x_1389_ = lean_box(0);
v_isShared_1390_ = v_isSharedCheck_1394_;
goto v_resetjp_1388_;
}
v_resetjp_1388_:
{
lean_object* v___x_1392_; 
if (v_isShared_1390_ == 0)
{
v___x_1392_ = v___x_1389_;
goto v_reusejp_1391_;
}
else
{
lean_object* v_reuseFailAlloc_1393_; 
v_reuseFailAlloc_1393_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1393_, 0, v_a_1387_);
v___x_1392_ = v_reuseFailAlloc_1393_;
goto v_reusejp_1391_;
}
v_reusejp_1391_:
{
return v___x_1392_;
}
}
}
}
case 3:
{
lean_object* v_fvarId_1395_; lean_object* v_args_1396_; lean_object* v___x_1398_; uint8_t v_isShared_1399_; uint8_t v_isSharedCheck_1432_; 
v_fvarId_1395_ = lean_ctor_get(v_c_1346_, 0);
v_args_1396_ = lean_ctor_get(v_c_1346_, 1);
v_isSharedCheck_1432_ = !lean_is_exclusive(v_c_1346_);
if (v_isSharedCheck_1432_ == 0)
{
v___x_1398_ = v_c_1346_;
v_isShared_1399_ = v_isSharedCheck_1432_;
goto v_resetjp_1397_;
}
else
{
lean_inc(v_args_1396_);
lean_inc(v_fvarId_1395_);
lean_dec(v_c_1346_);
v___x_1398_ = lean_box(0);
v_isShared_1399_ = v_isSharedCheck_1432_;
goto v_resetjp_1397_;
}
v_resetjp_1397_:
{
lean_object* v___x_1400_; 
v___x_1400_ = l_Lean_IR_ToIR_getJoinPointValue___redArg(v_fvarId_1395_, v_a_1347_);
lean_dec(v_fvarId_1395_);
if (lean_obj_tag(v___x_1400_) == 0)
{
lean_object* v_a_1401_; size_t v_sz_1402_; size_t v___x_1403_; lean_object* v___x_1404_; 
v_a_1401_ = lean_ctor_get(v___x_1400_, 0);
lean_inc(v_a_1401_);
lean_dec_ref_known(v___x_1400_, 1);
v_sz_1402_ = lean_array_size(v_args_1396_);
v___x_1403_ = ((size_t)0ULL);
v___x_1404_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__3___redArg(v_sz_1402_, v___x_1403_, v_args_1396_, v_a_1347_);
if (lean_obj_tag(v___x_1404_) == 0)
{
lean_object* v_a_1405_; lean_object* v___x_1407_; uint8_t v_isShared_1408_; uint8_t v_isSharedCheck_1415_; 
v_a_1405_ = lean_ctor_get(v___x_1404_, 0);
v_isSharedCheck_1415_ = !lean_is_exclusive(v___x_1404_);
if (v_isSharedCheck_1415_ == 0)
{
v___x_1407_ = v___x_1404_;
v_isShared_1408_ = v_isSharedCheck_1415_;
goto v_resetjp_1406_;
}
else
{
lean_inc(v_a_1405_);
lean_dec(v___x_1404_);
v___x_1407_ = lean_box(0);
v_isShared_1408_ = v_isSharedCheck_1415_;
goto v_resetjp_1406_;
}
v_resetjp_1406_:
{
lean_object* v___x_1410_; 
if (v_isShared_1399_ == 0)
{
lean_ctor_set_tag(v___x_1398_, 11);
lean_ctor_set(v___x_1398_, 1, v_a_1405_);
lean_ctor_set(v___x_1398_, 0, v_a_1401_);
v___x_1410_ = v___x_1398_;
goto v_reusejp_1409_;
}
else
{
lean_object* v_reuseFailAlloc_1414_; 
v_reuseFailAlloc_1414_ = lean_alloc_ctor(11, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1414_, 0, v_a_1401_);
lean_ctor_set(v_reuseFailAlloc_1414_, 1, v_a_1405_);
v___x_1410_ = v_reuseFailAlloc_1414_;
goto v_reusejp_1409_;
}
v_reusejp_1409_:
{
lean_object* v___x_1412_; 
if (v_isShared_1408_ == 0)
{
lean_ctor_set(v___x_1407_, 0, v___x_1410_);
v___x_1412_ = v___x_1407_;
goto v_reusejp_1411_;
}
else
{
lean_object* v_reuseFailAlloc_1413_; 
v_reuseFailAlloc_1413_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1413_, 0, v___x_1410_);
v___x_1412_ = v_reuseFailAlloc_1413_;
goto v_reusejp_1411_;
}
v_reusejp_1411_:
{
return v___x_1412_;
}
}
}
}
else
{
lean_object* v_a_1416_; lean_object* v___x_1418_; uint8_t v_isShared_1419_; uint8_t v_isSharedCheck_1423_; 
lean_dec(v_a_1401_);
lean_del_object(v___x_1398_);
v_a_1416_ = lean_ctor_get(v___x_1404_, 0);
v_isSharedCheck_1423_ = !lean_is_exclusive(v___x_1404_);
if (v_isSharedCheck_1423_ == 0)
{
v___x_1418_ = v___x_1404_;
v_isShared_1419_ = v_isSharedCheck_1423_;
goto v_resetjp_1417_;
}
else
{
lean_inc(v_a_1416_);
lean_dec(v___x_1404_);
v___x_1418_ = lean_box(0);
v_isShared_1419_ = v_isSharedCheck_1423_;
goto v_resetjp_1417_;
}
v_resetjp_1417_:
{
lean_object* v___x_1421_; 
if (v_isShared_1419_ == 0)
{
v___x_1421_ = v___x_1418_;
goto v_reusejp_1420_;
}
else
{
lean_object* v_reuseFailAlloc_1422_; 
v_reuseFailAlloc_1422_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1422_, 0, v_a_1416_);
v___x_1421_ = v_reuseFailAlloc_1422_;
goto v_reusejp_1420_;
}
v_reusejp_1420_:
{
return v___x_1421_;
}
}
}
}
else
{
lean_object* v_a_1424_; lean_object* v___x_1426_; uint8_t v_isShared_1427_; uint8_t v_isSharedCheck_1431_; 
lean_del_object(v___x_1398_);
lean_dec_ref(v_args_1396_);
v_a_1424_ = lean_ctor_get(v___x_1400_, 0);
v_isSharedCheck_1431_ = !lean_is_exclusive(v___x_1400_);
if (v_isSharedCheck_1431_ == 0)
{
v___x_1426_ = v___x_1400_;
v_isShared_1427_ = v_isSharedCheck_1431_;
goto v_resetjp_1425_;
}
else
{
lean_inc(v_a_1424_);
lean_dec(v___x_1400_);
v___x_1426_ = lean_box(0);
v_isShared_1427_ = v_isSharedCheck_1431_;
goto v_resetjp_1425_;
}
v_resetjp_1425_:
{
lean_object* v___x_1429_; 
if (v_isShared_1427_ == 0)
{
v___x_1429_ = v___x_1426_;
goto v_reusejp_1428_;
}
else
{
lean_object* v_reuseFailAlloc_1430_; 
v_reuseFailAlloc_1430_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1430_, 0, v_a_1424_);
v___x_1429_ = v_reuseFailAlloc_1430_;
goto v_reusejp_1428_;
}
v_reusejp_1428_:
{
return v___x_1429_;
}
}
}
}
}
case 4:
{
lean_object* v_cases_1433_; lean_object* v_typeName_1434_; lean_object* v_discr_1435_; lean_object* v_alts_1436_; lean_object* v___x_1438_; uint8_t v_isShared_1439_; uint8_t v_isSharedCheck_1476_; 
v_cases_1433_ = lean_ctor_get(v_c_1346_, 0);
lean_inc_ref(v_cases_1433_);
lean_dec_ref_known(v_c_1346_, 1);
v_typeName_1434_ = lean_ctor_get(v_cases_1433_, 0);
v_discr_1435_ = lean_ctor_get(v_cases_1433_, 2);
v_alts_1436_ = lean_ctor_get(v_cases_1433_, 3);
v_isSharedCheck_1476_ = !lean_is_exclusive(v_cases_1433_);
if (v_isSharedCheck_1476_ == 0)
{
lean_object* v_unused_1477_; 
v_unused_1477_ = lean_ctor_get(v_cases_1433_, 1);
lean_dec(v_unused_1477_);
v___x_1438_ = v_cases_1433_;
v_isShared_1439_ = v_isSharedCheck_1476_;
goto v_resetjp_1437_;
}
else
{
lean_inc(v_alts_1436_);
lean_inc(v_discr_1435_);
lean_inc(v_typeName_1434_);
lean_dec(v_cases_1433_);
v___x_1438_ = lean_box(0);
v_isShared_1439_ = v_isSharedCheck_1476_;
goto v_resetjp_1437_;
}
v_resetjp_1437_:
{
lean_object* v___x_1440_; 
v___x_1440_ = l_Lean_IR_ToIR_getFVarValue___redArg(v_discr_1435_, v_a_1347_);
lean_dec(v_discr_1435_);
if (lean_obj_tag(v___x_1440_) == 0)
{
lean_object* v_a_1441_; 
v_a_1441_ = lean_ctor_get(v___x_1440_, 0);
lean_inc(v_a_1441_);
lean_dec_ref_known(v___x_1440_, 1);
if (lean_obj_tag(v_a_1441_) == 0)
{
lean_object* v_id_1442_; size_t v_sz_1443_; size_t v___x_1444_; lean_object* v___x_1445_; 
v_id_1442_ = lean_ctor_get(v_a_1441_, 0);
lean_inc(v_id_1442_);
lean_dec_ref_known(v_a_1441_, 1);
v_sz_1443_ = lean_array_size(v_alts_1436_);
v___x_1444_ = ((size_t)0ULL);
v___x_1445_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__4(v_sz_1443_, v___x_1444_, v_alts_1436_, v_a_1347_, v_a_1348_, v_a_1349_);
if (lean_obj_tag(v___x_1445_) == 0)
{
lean_object* v_a_1446_; lean_object* v___x_1448_; uint8_t v_isShared_1449_; uint8_t v_isSharedCheck_1457_; 
v_a_1446_ = lean_ctor_get(v___x_1445_, 0);
v_isSharedCheck_1457_ = !lean_is_exclusive(v___x_1445_);
if (v_isSharedCheck_1457_ == 0)
{
v___x_1448_ = v___x_1445_;
v_isShared_1449_ = v_isSharedCheck_1457_;
goto v_resetjp_1447_;
}
else
{
lean_inc(v_a_1446_);
lean_dec(v___x_1445_);
v___x_1448_ = lean_box(0);
v_isShared_1449_ = v_isSharedCheck_1457_;
goto v_resetjp_1447_;
}
v_resetjp_1447_:
{
lean_object* v___x_1450_; lean_object* v___x_1452_; 
v___x_1450_ = l_Lean_IR_nameToIRType(v_typeName_1434_);
if (v_isShared_1439_ == 0)
{
lean_ctor_set_tag(v___x_1438_, 9);
lean_ctor_set(v___x_1438_, 3, v_a_1446_);
lean_ctor_set(v___x_1438_, 2, v___x_1450_);
lean_ctor_set(v___x_1438_, 1, v_id_1442_);
v___x_1452_ = v___x_1438_;
goto v_reusejp_1451_;
}
else
{
lean_object* v_reuseFailAlloc_1456_; 
v_reuseFailAlloc_1456_ = lean_alloc_ctor(9, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1456_, 0, v_typeName_1434_);
lean_ctor_set(v_reuseFailAlloc_1456_, 1, v_id_1442_);
lean_ctor_set(v_reuseFailAlloc_1456_, 2, v___x_1450_);
lean_ctor_set(v_reuseFailAlloc_1456_, 3, v_a_1446_);
v___x_1452_ = v_reuseFailAlloc_1456_;
goto v_reusejp_1451_;
}
v_reusejp_1451_:
{
lean_object* v___x_1454_; 
if (v_isShared_1449_ == 0)
{
lean_ctor_set(v___x_1448_, 0, v___x_1452_);
v___x_1454_ = v___x_1448_;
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
}
else
{
lean_object* v_a_1458_; lean_object* v___x_1460_; uint8_t v_isShared_1461_; uint8_t v_isSharedCheck_1465_; 
lean_dec(v_id_1442_);
lean_del_object(v___x_1438_);
lean_dec(v_typeName_1434_);
v_a_1458_ = lean_ctor_get(v___x_1445_, 0);
v_isSharedCheck_1465_ = !lean_is_exclusive(v___x_1445_);
if (v_isSharedCheck_1465_ == 0)
{
v___x_1460_ = v___x_1445_;
v_isShared_1461_ = v_isSharedCheck_1465_;
goto v_resetjp_1459_;
}
else
{
lean_inc(v_a_1458_);
lean_dec(v___x_1445_);
v___x_1460_ = lean_box(0);
v_isShared_1461_ = v_isSharedCheck_1465_;
goto v_resetjp_1459_;
}
v_resetjp_1459_:
{
lean_object* v___x_1463_; 
if (v_isShared_1461_ == 0)
{
v___x_1463_ = v___x_1460_;
goto v_reusejp_1462_;
}
else
{
lean_object* v_reuseFailAlloc_1464_; 
v_reuseFailAlloc_1464_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1464_, 0, v_a_1458_);
v___x_1463_ = v_reuseFailAlloc_1464_;
goto v_reusejp_1462_;
}
v_reusejp_1462_:
{
return v___x_1463_;
}
}
}
}
else
{
lean_object* v___x_1466_; lean_object* v___x_1467_; 
lean_dec(v_a_1441_);
lean_del_object(v___x_1438_);
lean_dec_ref(v_alts_1436_);
lean_dec(v_typeName_1434_);
v___x_1466_ = lean_obj_once(&l_Lean_IR_ToIR_lowerCode___closed__5, &l_Lean_IR_ToIR_lowerCode___closed__5_once, _init_l_Lean_IR_ToIR_lowerCode___closed__5);
v___x_1467_ = l_panic___at___00Lean_IR_ToIR_lowerCode_spec__1(v___x_1466_, v_a_1347_, v_a_1348_, v_a_1349_);
return v___x_1467_;
}
}
else
{
lean_object* v_a_1468_; lean_object* v___x_1470_; uint8_t v_isShared_1471_; uint8_t v_isSharedCheck_1475_; 
lean_del_object(v___x_1438_);
lean_dec_ref(v_alts_1436_);
lean_dec(v_typeName_1434_);
v_a_1468_ = lean_ctor_get(v___x_1440_, 0);
v_isSharedCheck_1475_ = !lean_is_exclusive(v___x_1440_);
if (v_isSharedCheck_1475_ == 0)
{
v___x_1470_ = v___x_1440_;
v_isShared_1471_ = v_isSharedCheck_1475_;
goto v_resetjp_1469_;
}
else
{
lean_inc(v_a_1468_);
lean_dec(v___x_1440_);
v___x_1470_ = lean_box(0);
v_isShared_1471_ = v_isSharedCheck_1475_;
goto v_resetjp_1469_;
}
v_resetjp_1469_:
{
lean_object* v___x_1473_; 
if (v_isShared_1471_ == 0)
{
v___x_1473_ = v___x_1470_;
goto v_reusejp_1472_;
}
else
{
lean_object* v_reuseFailAlloc_1474_; 
v_reuseFailAlloc_1474_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1474_, 0, v_a_1468_);
v___x_1473_ = v_reuseFailAlloc_1474_;
goto v_reusejp_1472_;
}
v_reusejp_1472_:
{
return v___x_1473_;
}
}
}
}
}
case 5:
{
lean_object* v_fvarId_1478_; lean_object* v___x_1480_; uint8_t v_isShared_1481_; uint8_t v_isSharedCheck_1502_; 
v_fvarId_1478_ = lean_ctor_get(v_c_1346_, 0);
v_isSharedCheck_1502_ = !lean_is_exclusive(v_c_1346_);
if (v_isSharedCheck_1502_ == 0)
{
v___x_1480_ = v_c_1346_;
v_isShared_1481_ = v_isSharedCheck_1502_;
goto v_resetjp_1479_;
}
else
{
lean_inc(v_fvarId_1478_);
lean_dec(v_c_1346_);
v___x_1480_ = lean_box(0);
v_isShared_1481_ = v_isSharedCheck_1502_;
goto v_resetjp_1479_;
}
v_resetjp_1479_:
{
lean_object* v___x_1482_; 
v___x_1482_ = l_Lean_IR_ToIR_getFVarValue___redArg(v_fvarId_1478_, v_a_1347_);
lean_dec(v_fvarId_1478_);
if (lean_obj_tag(v___x_1482_) == 0)
{
lean_object* v_a_1483_; lean_object* v___x_1485_; uint8_t v_isShared_1486_; uint8_t v_isSharedCheck_1493_; 
v_a_1483_ = lean_ctor_get(v___x_1482_, 0);
v_isSharedCheck_1493_ = !lean_is_exclusive(v___x_1482_);
if (v_isSharedCheck_1493_ == 0)
{
v___x_1485_ = v___x_1482_;
v_isShared_1486_ = v_isSharedCheck_1493_;
goto v_resetjp_1484_;
}
else
{
lean_inc(v_a_1483_);
lean_dec(v___x_1482_);
v___x_1485_ = lean_box(0);
v_isShared_1486_ = v_isSharedCheck_1493_;
goto v_resetjp_1484_;
}
v_resetjp_1484_:
{
lean_object* v___x_1488_; 
if (v_isShared_1481_ == 0)
{
lean_ctor_set_tag(v___x_1480_, 10);
lean_ctor_set(v___x_1480_, 0, v_a_1483_);
v___x_1488_ = v___x_1480_;
goto v_reusejp_1487_;
}
else
{
lean_object* v_reuseFailAlloc_1492_; 
v_reuseFailAlloc_1492_ = lean_alloc_ctor(10, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1492_, 0, v_a_1483_);
v___x_1488_ = v_reuseFailAlloc_1492_;
goto v_reusejp_1487_;
}
v_reusejp_1487_:
{
lean_object* v___x_1490_; 
if (v_isShared_1486_ == 0)
{
lean_ctor_set(v___x_1485_, 0, v___x_1488_);
v___x_1490_ = v___x_1485_;
goto v_reusejp_1489_;
}
else
{
lean_object* v_reuseFailAlloc_1491_; 
v_reuseFailAlloc_1491_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1491_, 0, v___x_1488_);
v___x_1490_ = v_reuseFailAlloc_1491_;
goto v_reusejp_1489_;
}
v_reusejp_1489_:
{
return v___x_1490_;
}
}
}
}
else
{
lean_object* v_a_1494_; lean_object* v___x_1496_; uint8_t v_isShared_1497_; uint8_t v_isSharedCheck_1501_; 
lean_del_object(v___x_1480_);
v_a_1494_ = lean_ctor_get(v___x_1482_, 0);
v_isSharedCheck_1501_ = !lean_is_exclusive(v___x_1482_);
if (v_isSharedCheck_1501_ == 0)
{
v___x_1496_ = v___x_1482_;
v_isShared_1497_ = v_isSharedCheck_1501_;
goto v_resetjp_1495_;
}
else
{
lean_inc(v_a_1494_);
lean_dec(v___x_1482_);
v___x_1496_ = lean_box(0);
v_isShared_1497_ = v_isSharedCheck_1501_;
goto v_resetjp_1495_;
}
v_resetjp_1495_:
{
lean_object* v___x_1499_; 
if (v_isShared_1497_ == 0)
{
v___x_1499_ = v___x_1496_;
goto v_reusejp_1498_;
}
else
{
lean_object* v_reuseFailAlloc_1500_; 
v_reuseFailAlloc_1500_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1500_, 0, v_a_1494_);
v___x_1499_ = v_reuseFailAlloc_1500_;
goto v_reusejp_1498_;
}
v_reusejp_1498_:
{
return v___x_1499_;
}
}
}
}
}
case 6:
{
lean_object* v___x_1504_; uint8_t v_isShared_1505_; uint8_t v_isSharedCheck_1510_; 
v_isSharedCheck_1510_ = !lean_is_exclusive(v_c_1346_);
if (v_isSharedCheck_1510_ == 0)
{
lean_object* v_unused_1511_; 
v_unused_1511_ = lean_ctor_get(v_c_1346_, 0);
lean_dec(v_unused_1511_);
v___x_1504_ = v_c_1346_;
v_isShared_1505_ = v_isSharedCheck_1510_;
goto v_resetjp_1503_;
}
else
{
lean_dec(v_c_1346_);
v___x_1504_ = lean_box(0);
v_isShared_1505_ = v_isSharedCheck_1510_;
goto v_resetjp_1503_;
}
v_resetjp_1503_:
{
lean_object* v___x_1506_; lean_object* v___x_1508_; 
v___x_1506_ = lean_box(12);
if (v_isShared_1505_ == 0)
{
lean_ctor_set_tag(v___x_1504_, 0);
lean_ctor_set(v___x_1504_, 0, v___x_1506_);
v___x_1508_ = v___x_1504_;
goto v_reusejp_1507_;
}
else
{
lean_object* v_reuseFailAlloc_1509_; 
v_reuseFailAlloc_1509_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1509_, 0, v___x_1506_);
v___x_1508_ = v_reuseFailAlloc_1509_;
goto v_reusejp_1507_;
}
v_reusejp_1507_:
{
return v___x_1508_;
}
}
}
case 7:
{
lean_object* v_fvarId_1512_; lean_object* v_i_1513_; lean_object* v_y_1514_; lean_object* v_k_1515_; lean_object* v___x_1517_; uint8_t v_isShared_1518_; uint8_t v_isSharedCheck_1554_; 
v_fvarId_1512_ = lean_ctor_get(v_c_1346_, 0);
v_i_1513_ = lean_ctor_get(v_c_1346_, 1);
v_y_1514_ = lean_ctor_get(v_c_1346_, 2);
v_k_1515_ = lean_ctor_get(v_c_1346_, 3);
v_isSharedCheck_1554_ = !lean_is_exclusive(v_c_1346_);
if (v_isSharedCheck_1554_ == 0)
{
v___x_1517_ = v_c_1346_;
v_isShared_1518_ = v_isSharedCheck_1554_;
goto v_resetjp_1516_;
}
else
{
lean_inc(v_k_1515_);
lean_inc(v_y_1514_);
lean_inc(v_i_1513_);
lean_inc(v_fvarId_1512_);
lean_dec(v_c_1346_);
v___x_1517_ = lean_box(0);
v_isShared_1518_ = v_isSharedCheck_1554_;
goto v_resetjp_1516_;
}
v_resetjp_1516_:
{
lean_object* v___x_1519_; 
v___x_1519_ = l_Lean_IR_ToIR_lowerArg___redArg(v_y_1514_, v_a_1347_);
lean_dec(v_y_1514_);
if (lean_obj_tag(v___x_1519_) == 0)
{
lean_object* v_a_1520_; lean_object* v___x_1521_; 
v_a_1520_ = lean_ctor_get(v___x_1519_, 0);
lean_inc(v_a_1520_);
lean_dec_ref_known(v___x_1519_, 1);
v___x_1521_ = l_Lean_IR_ToIR_getFVarValue___redArg(v_fvarId_1512_, v_a_1347_);
lean_dec(v_fvarId_1512_);
if (lean_obj_tag(v___x_1521_) == 0)
{
lean_object* v_a_1522_; 
v_a_1522_ = lean_ctor_get(v___x_1521_, 0);
lean_inc(v_a_1522_);
lean_dec_ref_known(v___x_1521_, 1);
if (lean_obj_tag(v_a_1522_) == 0)
{
lean_object* v_id_1523_; lean_object* v___x_1524_; 
v_id_1523_ = lean_ctor_get(v_a_1522_, 0);
lean_inc(v_id_1523_);
lean_dec_ref_known(v_a_1522_, 1);
v___x_1524_ = l_Lean_IR_ToIR_lowerCode(v_k_1515_, v_a_1347_, v_a_1348_, v_a_1349_);
if (lean_obj_tag(v___x_1524_) == 0)
{
lean_object* v_a_1525_; lean_object* v___x_1527_; uint8_t v_isShared_1528_; uint8_t v_isSharedCheck_1535_; 
v_a_1525_ = lean_ctor_get(v___x_1524_, 0);
v_isSharedCheck_1535_ = !lean_is_exclusive(v___x_1524_);
if (v_isSharedCheck_1535_ == 0)
{
v___x_1527_ = v___x_1524_;
v_isShared_1528_ = v_isSharedCheck_1535_;
goto v_resetjp_1526_;
}
else
{
lean_inc(v_a_1525_);
lean_dec(v___x_1524_);
v___x_1527_ = lean_box(0);
v_isShared_1528_ = v_isSharedCheck_1535_;
goto v_resetjp_1526_;
}
v_resetjp_1526_:
{
lean_object* v___x_1530_; 
if (v_isShared_1518_ == 0)
{
lean_ctor_set_tag(v___x_1517_, 2);
lean_ctor_set(v___x_1517_, 3, v_a_1525_);
lean_ctor_set(v___x_1517_, 2, v_a_1520_);
lean_ctor_set(v___x_1517_, 0, v_id_1523_);
v___x_1530_ = v___x_1517_;
goto v_reusejp_1529_;
}
else
{
lean_object* v_reuseFailAlloc_1534_; 
v_reuseFailAlloc_1534_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1534_, 0, v_id_1523_);
lean_ctor_set(v_reuseFailAlloc_1534_, 1, v_i_1513_);
lean_ctor_set(v_reuseFailAlloc_1534_, 2, v_a_1520_);
lean_ctor_set(v_reuseFailAlloc_1534_, 3, v_a_1525_);
v___x_1530_ = v_reuseFailAlloc_1534_;
goto v_reusejp_1529_;
}
v_reusejp_1529_:
{
lean_object* v___x_1532_; 
if (v_isShared_1528_ == 0)
{
lean_ctor_set(v___x_1527_, 0, v___x_1530_);
v___x_1532_ = v___x_1527_;
goto v_reusejp_1531_;
}
else
{
lean_object* v_reuseFailAlloc_1533_; 
v_reuseFailAlloc_1533_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1533_, 0, v___x_1530_);
v___x_1532_ = v_reuseFailAlloc_1533_;
goto v_reusejp_1531_;
}
v_reusejp_1531_:
{
return v___x_1532_;
}
}
}
}
else
{
lean_dec(v_id_1523_);
lean_dec(v_a_1520_);
lean_del_object(v___x_1517_);
lean_dec(v_i_1513_);
return v___x_1524_;
}
}
else
{
lean_object* v___x_1536_; lean_object* v___x_1537_; 
lean_dec(v_a_1522_);
lean_dec(v_a_1520_);
lean_del_object(v___x_1517_);
lean_dec_ref(v_k_1515_);
lean_dec(v_i_1513_);
v___x_1536_ = lean_obj_once(&l_Lean_IR_ToIR_lowerCode___closed__6, &l_Lean_IR_ToIR_lowerCode___closed__6_once, _init_l_Lean_IR_ToIR_lowerCode___closed__6);
v___x_1537_ = l_panic___at___00Lean_IR_ToIR_lowerCode_spec__1(v___x_1536_, v_a_1347_, v_a_1348_, v_a_1349_);
return v___x_1537_;
}
}
else
{
lean_object* v_a_1538_; lean_object* v___x_1540_; uint8_t v_isShared_1541_; uint8_t v_isSharedCheck_1545_; 
lean_dec(v_a_1520_);
lean_del_object(v___x_1517_);
lean_dec_ref(v_k_1515_);
lean_dec(v_i_1513_);
v_a_1538_ = lean_ctor_get(v___x_1521_, 0);
v_isSharedCheck_1545_ = !lean_is_exclusive(v___x_1521_);
if (v_isSharedCheck_1545_ == 0)
{
v___x_1540_ = v___x_1521_;
v_isShared_1541_ = v_isSharedCheck_1545_;
goto v_resetjp_1539_;
}
else
{
lean_inc(v_a_1538_);
lean_dec(v___x_1521_);
v___x_1540_ = lean_box(0);
v_isShared_1541_ = v_isSharedCheck_1545_;
goto v_resetjp_1539_;
}
v_resetjp_1539_:
{
lean_object* v___x_1543_; 
if (v_isShared_1541_ == 0)
{
v___x_1543_ = v___x_1540_;
goto v_reusejp_1542_;
}
else
{
lean_object* v_reuseFailAlloc_1544_; 
v_reuseFailAlloc_1544_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1544_, 0, v_a_1538_);
v___x_1543_ = v_reuseFailAlloc_1544_;
goto v_reusejp_1542_;
}
v_reusejp_1542_:
{
return v___x_1543_;
}
}
}
}
else
{
lean_object* v_a_1546_; lean_object* v___x_1548_; uint8_t v_isShared_1549_; uint8_t v_isSharedCheck_1553_; 
lean_del_object(v___x_1517_);
lean_dec_ref(v_k_1515_);
lean_dec(v_i_1513_);
lean_dec(v_fvarId_1512_);
v_a_1546_ = lean_ctor_get(v___x_1519_, 0);
v_isSharedCheck_1553_ = !lean_is_exclusive(v___x_1519_);
if (v_isSharedCheck_1553_ == 0)
{
v___x_1548_ = v___x_1519_;
v_isShared_1549_ = v_isSharedCheck_1553_;
goto v_resetjp_1547_;
}
else
{
lean_inc(v_a_1546_);
lean_dec(v___x_1519_);
v___x_1548_ = lean_box(0);
v_isShared_1549_ = v_isSharedCheck_1553_;
goto v_resetjp_1547_;
}
v_resetjp_1547_:
{
lean_object* v___x_1551_; 
if (v_isShared_1549_ == 0)
{
v___x_1551_ = v___x_1548_;
goto v_reusejp_1550_;
}
else
{
lean_object* v_reuseFailAlloc_1552_; 
v_reuseFailAlloc_1552_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1552_, 0, v_a_1546_);
v___x_1551_ = v_reuseFailAlloc_1552_;
goto v_reusejp_1550_;
}
v_reusejp_1550_:
{
return v___x_1551_;
}
}
}
}
}
case 8:
{
lean_object* v_fvarId_1555_; lean_object* v_i_1556_; lean_object* v_y_1557_; lean_object* v_k_1558_; lean_object* v___x_1560_; uint8_t v_isShared_1561_; uint8_t v_isSharedCheck_1600_; 
v_fvarId_1555_ = lean_ctor_get(v_c_1346_, 0);
v_i_1556_ = lean_ctor_get(v_c_1346_, 1);
v_y_1557_ = lean_ctor_get(v_c_1346_, 2);
v_k_1558_ = lean_ctor_get(v_c_1346_, 3);
v_isSharedCheck_1600_ = !lean_is_exclusive(v_c_1346_);
if (v_isSharedCheck_1600_ == 0)
{
v___x_1560_ = v_c_1346_;
v_isShared_1561_ = v_isSharedCheck_1600_;
goto v_resetjp_1559_;
}
else
{
lean_inc(v_k_1558_);
lean_inc(v_y_1557_);
lean_inc(v_i_1556_);
lean_inc(v_fvarId_1555_);
lean_dec(v_c_1346_);
v___x_1560_ = lean_box(0);
v_isShared_1561_ = v_isSharedCheck_1600_;
goto v_resetjp_1559_;
}
v_resetjp_1559_:
{
lean_object* v___x_1562_; 
v___x_1562_ = l_Lean_IR_ToIR_getFVarValue___redArg(v_y_1557_, v_a_1347_);
lean_dec(v_y_1557_);
if (lean_obj_tag(v___x_1562_) == 0)
{
lean_object* v_a_1563_; 
v_a_1563_ = lean_ctor_get(v___x_1562_, 0);
lean_inc(v_a_1563_);
lean_dec_ref_known(v___x_1562_, 1);
if (lean_obj_tag(v_a_1563_) == 0)
{
lean_object* v_id_1564_; lean_object* v___x_1565_; 
v_id_1564_ = lean_ctor_get(v_a_1563_, 0);
lean_inc(v_id_1564_);
lean_dec_ref_known(v_a_1563_, 1);
v___x_1565_ = l_Lean_IR_ToIR_getFVarValue___redArg(v_fvarId_1555_, v_a_1347_);
lean_dec(v_fvarId_1555_);
if (lean_obj_tag(v___x_1565_) == 0)
{
lean_object* v_a_1566_; 
v_a_1566_ = lean_ctor_get(v___x_1565_, 0);
lean_inc(v_a_1566_);
lean_dec_ref_known(v___x_1565_, 1);
if (lean_obj_tag(v_a_1566_) == 0)
{
lean_object* v_id_1567_; lean_object* v___x_1568_; 
v_id_1567_ = lean_ctor_get(v_a_1566_, 0);
lean_inc(v_id_1567_);
lean_dec_ref_known(v_a_1566_, 1);
v___x_1568_ = l_Lean_IR_ToIR_lowerCode(v_k_1558_, v_a_1347_, v_a_1348_, v_a_1349_);
if (lean_obj_tag(v___x_1568_) == 0)
{
lean_object* v_a_1569_; lean_object* v___x_1571_; uint8_t v_isShared_1572_; uint8_t v_isSharedCheck_1579_; 
v_a_1569_ = lean_ctor_get(v___x_1568_, 0);
v_isSharedCheck_1579_ = !lean_is_exclusive(v___x_1568_);
if (v_isSharedCheck_1579_ == 0)
{
v___x_1571_ = v___x_1568_;
v_isShared_1572_ = v_isSharedCheck_1579_;
goto v_resetjp_1570_;
}
else
{
lean_inc(v_a_1569_);
lean_dec(v___x_1568_);
v___x_1571_ = lean_box(0);
v_isShared_1572_ = v_isSharedCheck_1579_;
goto v_resetjp_1570_;
}
v_resetjp_1570_:
{
lean_object* v___x_1574_; 
if (v_isShared_1561_ == 0)
{
lean_ctor_set_tag(v___x_1560_, 4);
lean_ctor_set(v___x_1560_, 3, v_a_1569_);
lean_ctor_set(v___x_1560_, 2, v_id_1564_);
lean_ctor_set(v___x_1560_, 0, v_id_1567_);
v___x_1574_ = v___x_1560_;
goto v_reusejp_1573_;
}
else
{
lean_object* v_reuseFailAlloc_1578_; 
v_reuseFailAlloc_1578_ = lean_alloc_ctor(4, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1578_, 0, v_id_1567_);
lean_ctor_set(v_reuseFailAlloc_1578_, 1, v_i_1556_);
lean_ctor_set(v_reuseFailAlloc_1578_, 2, v_id_1564_);
lean_ctor_set(v_reuseFailAlloc_1578_, 3, v_a_1569_);
v___x_1574_ = v_reuseFailAlloc_1578_;
goto v_reusejp_1573_;
}
v_reusejp_1573_:
{
lean_object* v___x_1576_; 
if (v_isShared_1572_ == 0)
{
lean_ctor_set(v___x_1571_, 0, v___x_1574_);
v___x_1576_ = v___x_1571_;
goto v_reusejp_1575_;
}
else
{
lean_object* v_reuseFailAlloc_1577_; 
v_reuseFailAlloc_1577_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1577_, 0, v___x_1574_);
v___x_1576_ = v_reuseFailAlloc_1577_;
goto v_reusejp_1575_;
}
v_reusejp_1575_:
{
return v___x_1576_;
}
}
}
}
else
{
lean_dec(v_id_1567_);
lean_dec(v_id_1564_);
lean_del_object(v___x_1560_);
lean_dec(v_i_1556_);
return v___x_1568_;
}
}
else
{
lean_object* v___x_1580_; lean_object* v___x_1581_; 
lean_dec(v_a_1566_);
lean_dec(v_id_1564_);
lean_del_object(v___x_1560_);
lean_dec_ref(v_k_1558_);
lean_dec(v_i_1556_);
v___x_1580_ = lean_obj_once(&l_Lean_IR_ToIR_lowerCode___closed__7, &l_Lean_IR_ToIR_lowerCode___closed__7_once, _init_l_Lean_IR_ToIR_lowerCode___closed__7);
v___x_1581_ = l_panic___at___00Lean_IR_ToIR_lowerCode_spec__1(v___x_1580_, v_a_1347_, v_a_1348_, v_a_1349_);
return v___x_1581_;
}
}
else
{
lean_object* v_a_1582_; lean_object* v___x_1584_; uint8_t v_isShared_1585_; uint8_t v_isSharedCheck_1589_; 
lean_dec(v_id_1564_);
lean_del_object(v___x_1560_);
lean_dec_ref(v_k_1558_);
lean_dec(v_i_1556_);
v_a_1582_ = lean_ctor_get(v___x_1565_, 0);
v_isSharedCheck_1589_ = !lean_is_exclusive(v___x_1565_);
if (v_isSharedCheck_1589_ == 0)
{
v___x_1584_ = v___x_1565_;
v_isShared_1585_ = v_isSharedCheck_1589_;
goto v_resetjp_1583_;
}
else
{
lean_inc(v_a_1582_);
lean_dec(v___x_1565_);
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
else
{
lean_object* v___x_1590_; lean_object* v___x_1591_; 
lean_dec(v_a_1563_);
lean_del_object(v___x_1560_);
lean_dec_ref(v_k_1558_);
lean_dec(v_i_1556_);
lean_dec(v_fvarId_1555_);
v___x_1590_ = lean_obj_once(&l_Lean_IR_ToIR_lowerCode___closed__8, &l_Lean_IR_ToIR_lowerCode___closed__8_once, _init_l_Lean_IR_ToIR_lowerCode___closed__8);
v___x_1591_ = l_panic___at___00Lean_IR_ToIR_lowerCode_spec__1(v___x_1590_, v_a_1347_, v_a_1348_, v_a_1349_);
return v___x_1591_;
}
}
else
{
lean_object* v_a_1592_; lean_object* v___x_1594_; uint8_t v_isShared_1595_; uint8_t v_isSharedCheck_1599_; 
lean_del_object(v___x_1560_);
lean_dec_ref(v_k_1558_);
lean_dec(v_i_1556_);
lean_dec(v_fvarId_1555_);
v_a_1592_ = lean_ctor_get(v___x_1562_, 0);
v_isSharedCheck_1599_ = !lean_is_exclusive(v___x_1562_);
if (v_isSharedCheck_1599_ == 0)
{
v___x_1594_ = v___x_1562_;
v_isShared_1595_ = v_isSharedCheck_1599_;
goto v_resetjp_1593_;
}
else
{
lean_inc(v_a_1592_);
lean_dec(v___x_1562_);
v___x_1594_ = lean_box(0);
v_isShared_1595_ = v_isSharedCheck_1599_;
goto v_resetjp_1593_;
}
v_resetjp_1593_:
{
lean_object* v___x_1597_; 
if (v_isShared_1595_ == 0)
{
v___x_1597_ = v___x_1594_;
goto v_reusejp_1596_;
}
else
{
lean_object* v_reuseFailAlloc_1598_; 
v_reuseFailAlloc_1598_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1598_, 0, v_a_1592_);
v___x_1597_ = v_reuseFailAlloc_1598_;
goto v_reusejp_1596_;
}
v_reusejp_1596_:
{
return v___x_1597_;
}
}
}
}
}
case 9:
{
lean_object* v_fvarId_1601_; lean_object* v_i_1602_; lean_object* v_offset_1603_; lean_object* v_y_1604_; lean_object* v_ty_1605_; lean_object* v_k_1606_; lean_object* v___x_1608_; uint8_t v_isShared_1609_; uint8_t v_isSharedCheck_1649_; 
v_fvarId_1601_ = lean_ctor_get(v_c_1346_, 0);
v_i_1602_ = lean_ctor_get(v_c_1346_, 1);
v_offset_1603_ = lean_ctor_get(v_c_1346_, 2);
v_y_1604_ = lean_ctor_get(v_c_1346_, 3);
v_ty_1605_ = lean_ctor_get(v_c_1346_, 4);
v_k_1606_ = lean_ctor_get(v_c_1346_, 5);
v_isSharedCheck_1649_ = !lean_is_exclusive(v_c_1346_);
if (v_isSharedCheck_1649_ == 0)
{
v___x_1608_ = v_c_1346_;
v_isShared_1609_ = v_isSharedCheck_1649_;
goto v_resetjp_1607_;
}
else
{
lean_inc(v_k_1606_);
lean_inc(v_ty_1605_);
lean_inc(v_y_1604_);
lean_inc(v_offset_1603_);
lean_inc(v_i_1602_);
lean_inc(v_fvarId_1601_);
lean_dec(v_c_1346_);
v___x_1608_ = lean_box(0);
v_isShared_1609_ = v_isSharedCheck_1649_;
goto v_resetjp_1607_;
}
v_resetjp_1607_:
{
lean_object* v___x_1610_; 
v___x_1610_ = l_Lean_IR_ToIR_getFVarValue___redArg(v_y_1604_, v_a_1347_);
lean_dec(v_y_1604_);
if (lean_obj_tag(v___x_1610_) == 0)
{
lean_object* v_a_1611_; 
v_a_1611_ = lean_ctor_get(v___x_1610_, 0);
lean_inc(v_a_1611_);
lean_dec_ref_known(v___x_1610_, 1);
if (lean_obj_tag(v_a_1611_) == 0)
{
lean_object* v_id_1612_; lean_object* v___x_1613_; 
v_id_1612_ = lean_ctor_get(v_a_1611_, 0);
lean_inc(v_id_1612_);
lean_dec_ref_known(v_a_1611_, 1);
v___x_1613_ = l_Lean_IR_ToIR_getFVarValue___redArg(v_fvarId_1601_, v_a_1347_);
lean_dec(v_fvarId_1601_);
if (lean_obj_tag(v___x_1613_) == 0)
{
lean_object* v_a_1614_; 
v_a_1614_ = lean_ctor_get(v___x_1613_, 0);
lean_inc(v_a_1614_);
lean_dec_ref_known(v___x_1613_, 1);
if (lean_obj_tag(v_a_1614_) == 0)
{
lean_object* v_id_1615_; lean_object* v___x_1616_; 
v_id_1615_ = lean_ctor_get(v_a_1614_, 0);
lean_inc(v_id_1615_);
lean_dec_ref_known(v_a_1614_, 1);
v___x_1616_ = l_Lean_IR_ToIR_lowerCode(v_k_1606_, v_a_1347_, v_a_1348_, v_a_1349_);
if (lean_obj_tag(v___x_1616_) == 0)
{
lean_object* v_a_1617_; lean_object* v___x_1619_; uint8_t v_isShared_1620_; uint8_t v_isSharedCheck_1628_; 
v_a_1617_ = lean_ctor_get(v___x_1616_, 0);
v_isSharedCheck_1628_ = !lean_is_exclusive(v___x_1616_);
if (v_isSharedCheck_1628_ == 0)
{
v___x_1619_ = v___x_1616_;
v_isShared_1620_ = v_isSharedCheck_1628_;
goto v_resetjp_1618_;
}
else
{
lean_inc(v_a_1617_);
lean_dec(v___x_1616_);
v___x_1619_ = lean_box(0);
v_isShared_1620_ = v_isSharedCheck_1628_;
goto v_resetjp_1618_;
}
v_resetjp_1618_:
{
lean_object* v___x_1621_; lean_object* v___x_1623_; 
v___x_1621_ = l_Lean_IR_toIRType(v_ty_1605_);
lean_dec_ref(v_ty_1605_);
if (v_isShared_1609_ == 0)
{
lean_ctor_set_tag(v___x_1608_, 5);
lean_ctor_set(v___x_1608_, 5, v_a_1617_);
lean_ctor_set(v___x_1608_, 4, v___x_1621_);
lean_ctor_set(v___x_1608_, 3, v_id_1612_);
lean_ctor_set(v___x_1608_, 0, v_id_1615_);
v___x_1623_ = v___x_1608_;
goto v_reusejp_1622_;
}
else
{
lean_object* v_reuseFailAlloc_1627_; 
v_reuseFailAlloc_1627_ = lean_alloc_ctor(5, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1627_, 0, v_id_1615_);
lean_ctor_set(v_reuseFailAlloc_1627_, 1, v_i_1602_);
lean_ctor_set(v_reuseFailAlloc_1627_, 2, v_offset_1603_);
lean_ctor_set(v_reuseFailAlloc_1627_, 3, v_id_1612_);
lean_ctor_set(v_reuseFailAlloc_1627_, 4, v___x_1621_);
lean_ctor_set(v_reuseFailAlloc_1627_, 5, v_a_1617_);
v___x_1623_ = v_reuseFailAlloc_1627_;
goto v_reusejp_1622_;
}
v_reusejp_1622_:
{
lean_object* v___x_1625_; 
if (v_isShared_1620_ == 0)
{
lean_ctor_set(v___x_1619_, 0, v___x_1623_);
v___x_1625_ = v___x_1619_;
goto v_reusejp_1624_;
}
else
{
lean_object* v_reuseFailAlloc_1626_; 
v_reuseFailAlloc_1626_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1626_, 0, v___x_1623_);
v___x_1625_ = v_reuseFailAlloc_1626_;
goto v_reusejp_1624_;
}
v_reusejp_1624_:
{
return v___x_1625_;
}
}
}
}
else
{
lean_dec(v_id_1615_);
lean_dec(v_id_1612_);
lean_del_object(v___x_1608_);
lean_dec_ref(v_ty_1605_);
lean_dec(v_offset_1603_);
lean_dec(v_i_1602_);
return v___x_1616_;
}
}
else
{
lean_object* v___x_1629_; lean_object* v___x_1630_; 
lean_dec(v_a_1614_);
lean_dec(v_id_1612_);
lean_del_object(v___x_1608_);
lean_dec_ref(v_k_1606_);
lean_dec_ref(v_ty_1605_);
lean_dec(v_offset_1603_);
lean_dec(v_i_1602_);
v___x_1629_ = lean_obj_once(&l_Lean_IR_ToIR_lowerCode___closed__9, &l_Lean_IR_ToIR_lowerCode___closed__9_once, _init_l_Lean_IR_ToIR_lowerCode___closed__9);
v___x_1630_ = l_panic___at___00Lean_IR_ToIR_lowerCode_spec__1(v___x_1629_, v_a_1347_, v_a_1348_, v_a_1349_);
return v___x_1630_;
}
}
else
{
lean_object* v_a_1631_; lean_object* v___x_1633_; uint8_t v_isShared_1634_; uint8_t v_isSharedCheck_1638_; 
lean_dec(v_id_1612_);
lean_del_object(v___x_1608_);
lean_dec_ref(v_k_1606_);
lean_dec_ref(v_ty_1605_);
lean_dec(v_offset_1603_);
lean_dec(v_i_1602_);
v_a_1631_ = lean_ctor_get(v___x_1613_, 0);
v_isSharedCheck_1638_ = !lean_is_exclusive(v___x_1613_);
if (v_isSharedCheck_1638_ == 0)
{
v___x_1633_ = v___x_1613_;
v_isShared_1634_ = v_isSharedCheck_1638_;
goto v_resetjp_1632_;
}
else
{
lean_inc(v_a_1631_);
lean_dec(v___x_1613_);
v___x_1633_ = lean_box(0);
v_isShared_1634_ = v_isSharedCheck_1638_;
goto v_resetjp_1632_;
}
v_resetjp_1632_:
{
lean_object* v___x_1636_; 
if (v_isShared_1634_ == 0)
{
v___x_1636_ = v___x_1633_;
goto v_reusejp_1635_;
}
else
{
lean_object* v_reuseFailAlloc_1637_; 
v_reuseFailAlloc_1637_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1637_, 0, v_a_1631_);
v___x_1636_ = v_reuseFailAlloc_1637_;
goto v_reusejp_1635_;
}
v_reusejp_1635_:
{
return v___x_1636_;
}
}
}
}
else
{
lean_object* v___x_1639_; lean_object* v___x_1640_; 
lean_dec(v_a_1611_);
lean_del_object(v___x_1608_);
lean_dec_ref(v_k_1606_);
lean_dec_ref(v_ty_1605_);
lean_dec(v_offset_1603_);
lean_dec(v_i_1602_);
lean_dec(v_fvarId_1601_);
v___x_1639_ = lean_obj_once(&l_Lean_IR_ToIR_lowerCode___closed__10, &l_Lean_IR_ToIR_lowerCode___closed__10_once, _init_l_Lean_IR_ToIR_lowerCode___closed__10);
v___x_1640_ = l_panic___at___00Lean_IR_ToIR_lowerCode_spec__1(v___x_1639_, v_a_1347_, v_a_1348_, v_a_1349_);
return v___x_1640_;
}
}
else
{
lean_object* v_a_1641_; lean_object* v___x_1643_; uint8_t v_isShared_1644_; uint8_t v_isSharedCheck_1648_; 
lean_del_object(v___x_1608_);
lean_dec_ref(v_k_1606_);
lean_dec_ref(v_ty_1605_);
lean_dec(v_offset_1603_);
lean_dec(v_i_1602_);
lean_dec(v_fvarId_1601_);
v_a_1641_ = lean_ctor_get(v___x_1610_, 0);
v_isSharedCheck_1648_ = !lean_is_exclusive(v___x_1610_);
if (v_isSharedCheck_1648_ == 0)
{
v___x_1643_ = v___x_1610_;
v_isShared_1644_ = v_isSharedCheck_1648_;
goto v_resetjp_1642_;
}
else
{
lean_inc(v_a_1641_);
lean_dec(v___x_1610_);
v___x_1643_ = lean_box(0);
v_isShared_1644_ = v_isSharedCheck_1648_;
goto v_resetjp_1642_;
}
v_resetjp_1642_:
{
lean_object* v___x_1646_; 
if (v_isShared_1644_ == 0)
{
v___x_1646_ = v___x_1643_;
goto v_reusejp_1645_;
}
else
{
lean_object* v_reuseFailAlloc_1647_; 
v_reuseFailAlloc_1647_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1647_, 0, v_a_1641_);
v___x_1646_ = v_reuseFailAlloc_1647_;
goto v_reusejp_1645_;
}
v_reusejp_1645_:
{
return v___x_1646_;
}
}
}
}
}
case 10:
{
lean_object* v_fvarId_1650_; lean_object* v_cidx_1651_; lean_object* v_k_1652_; lean_object* v___x_1654_; uint8_t v_isShared_1655_; uint8_t v_isSharedCheck_1681_; 
v_fvarId_1650_ = lean_ctor_get(v_c_1346_, 0);
v_cidx_1651_ = lean_ctor_get(v_c_1346_, 1);
v_k_1652_ = lean_ctor_get(v_c_1346_, 2);
v_isSharedCheck_1681_ = !lean_is_exclusive(v_c_1346_);
if (v_isSharedCheck_1681_ == 0)
{
v___x_1654_ = v_c_1346_;
v_isShared_1655_ = v_isSharedCheck_1681_;
goto v_resetjp_1653_;
}
else
{
lean_inc(v_k_1652_);
lean_inc(v_cidx_1651_);
lean_inc(v_fvarId_1650_);
lean_dec(v_c_1346_);
v___x_1654_ = lean_box(0);
v_isShared_1655_ = v_isSharedCheck_1681_;
goto v_resetjp_1653_;
}
v_resetjp_1653_:
{
lean_object* v___x_1656_; 
v___x_1656_ = l_Lean_IR_ToIR_getFVarValue___redArg(v_fvarId_1650_, v_a_1347_);
lean_dec(v_fvarId_1650_);
if (lean_obj_tag(v___x_1656_) == 0)
{
lean_object* v_a_1657_; 
v_a_1657_ = lean_ctor_get(v___x_1656_, 0);
lean_inc(v_a_1657_);
lean_dec_ref_known(v___x_1656_, 1);
if (lean_obj_tag(v_a_1657_) == 0)
{
lean_object* v_id_1658_; lean_object* v___x_1659_; 
v_id_1658_ = lean_ctor_get(v_a_1657_, 0);
lean_inc(v_id_1658_);
lean_dec_ref_known(v_a_1657_, 1);
v___x_1659_ = l_Lean_IR_ToIR_lowerCode(v_k_1652_, v_a_1347_, v_a_1348_, v_a_1349_);
if (lean_obj_tag(v___x_1659_) == 0)
{
lean_object* v_a_1660_; lean_object* v___x_1662_; uint8_t v_isShared_1663_; uint8_t v_isSharedCheck_1670_; 
v_a_1660_ = lean_ctor_get(v___x_1659_, 0);
v_isSharedCheck_1670_ = !lean_is_exclusive(v___x_1659_);
if (v_isSharedCheck_1670_ == 0)
{
v___x_1662_ = v___x_1659_;
v_isShared_1663_ = v_isSharedCheck_1670_;
goto v_resetjp_1661_;
}
else
{
lean_inc(v_a_1660_);
lean_dec(v___x_1659_);
v___x_1662_ = lean_box(0);
v_isShared_1663_ = v_isSharedCheck_1670_;
goto v_resetjp_1661_;
}
v_resetjp_1661_:
{
lean_object* v___x_1665_; 
if (v_isShared_1655_ == 0)
{
lean_ctor_set_tag(v___x_1654_, 3);
lean_ctor_set(v___x_1654_, 2, v_a_1660_);
lean_ctor_set(v___x_1654_, 0, v_id_1658_);
v___x_1665_ = v___x_1654_;
goto v_reusejp_1664_;
}
else
{
lean_object* v_reuseFailAlloc_1669_; 
v_reuseFailAlloc_1669_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1669_, 0, v_id_1658_);
lean_ctor_set(v_reuseFailAlloc_1669_, 1, v_cidx_1651_);
lean_ctor_set(v_reuseFailAlloc_1669_, 2, v_a_1660_);
v___x_1665_ = v_reuseFailAlloc_1669_;
goto v_reusejp_1664_;
}
v_reusejp_1664_:
{
lean_object* v___x_1667_; 
if (v_isShared_1663_ == 0)
{
lean_ctor_set(v___x_1662_, 0, v___x_1665_);
v___x_1667_ = v___x_1662_;
goto v_reusejp_1666_;
}
else
{
lean_object* v_reuseFailAlloc_1668_; 
v_reuseFailAlloc_1668_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1668_, 0, v___x_1665_);
v___x_1667_ = v_reuseFailAlloc_1668_;
goto v_reusejp_1666_;
}
v_reusejp_1666_:
{
return v___x_1667_;
}
}
}
}
else
{
lean_dec(v_id_1658_);
lean_del_object(v___x_1654_);
lean_dec(v_cidx_1651_);
return v___x_1659_;
}
}
else
{
lean_object* v___x_1671_; lean_object* v___x_1672_; 
lean_dec(v_a_1657_);
lean_del_object(v___x_1654_);
lean_dec_ref(v_k_1652_);
lean_dec(v_cidx_1651_);
v___x_1671_ = lean_obj_once(&l_Lean_IR_ToIR_lowerCode___closed__11, &l_Lean_IR_ToIR_lowerCode___closed__11_once, _init_l_Lean_IR_ToIR_lowerCode___closed__11);
v___x_1672_ = l_panic___at___00Lean_IR_ToIR_lowerCode_spec__1(v___x_1671_, v_a_1347_, v_a_1348_, v_a_1349_);
return v___x_1672_;
}
}
else
{
lean_object* v_a_1673_; lean_object* v___x_1675_; uint8_t v_isShared_1676_; uint8_t v_isSharedCheck_1680_; 
lean_del_object(v___x_1654_);
lean_dec_ref(v_k_1652_);
lean_dec(v_cidx_1651_);
v_a_1673_ = lean_ctor_get(v___x_1656_, 0);
v_isSharedCheck_1680_ = !lean_is_exclusive(v___x_1656_);
if (v_isSharedCheck_1680_ == 0)
{
v___x_1675_ = v___x_1656_;
v_isShared_1676_ = v_isSharedCheck_1680_;
goto v_resetjp_1674_;
}
else
{
lean_inc(v_a_1673_);
lean_dec(v___x_1656_);
v___x_1675_ = lean_box(0);
v_isShared_1676_ = v_isSharedCheck_1680_;
goto v_resetjp_1674_;
}
v_resetjp_1674_:
{
lean_object* v___x_1678_; 
if (v_isShared_1676_ == 0)
{
v___x_1678_ = v___x_1675_;
goto v_reusejp_1677_;
}
else
{
lean_object* v_reuseFailAlloc_1679_; 
v_reuseFailAlloc_1679_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1679_, 0, v_a_1673_);
v___x_1678_ = v_reuseFailAlloc_1679_;
goto v_reusejp_1677_;
}
v_reusejp_1677_:
{
return v___x_1678_;
}
}
}
}
}
case 11:
{
lean_object* v_fvarId_1682_; lean_object* v_n_1683_; uint8_t v_check_1684_; uint8_t v_persistent_1685_; lean_object* v_k_1686_; lean_object* v___x_1688_; uint8_t v_isShared_1689_; uint8_t v_isSharedCheck_1715_; 
v_fvarId_1682_ = lean_ctor_get(v_c_1346_, 0);
v_n_1683_ = lean_ctor_get(v_c_1346_, 1);
v_check_1684_ = lean_ctor_get_uint8(v_c_1346_, sizeof(void*)*3);
v_persistent_1685_ = lean_ctor_get_uint8(v_c_1346_, sizeof(void*)*3 + 1);
v_k_1686_ = lean_ctor_get(v_c_1346_, 2);
v_isSharedCheck_1715_ = !lean_is_exclusive(v_c_1346_);
if (v_isSharedCheck_1715_ == 0)
{
v___x_1688_ = v_c_1346_;
v_isShared_1689_ = v_isSharedCheck_1715_;
goto v_resetjp_1687_;
}
else
{
lean_inc(v_k_1686_);
lean_inc(v_n_1683_);
lean_inc(v_fvarId_1682_);
lean_dec(v_c_1346_);
v___x_1688_ = lean_box(0);
v_isShared_1689_ = v_isSharedCheck_1715_;
goto v_resetjp_1687_;
}
v_resetjp_1687_:
{
lean_object* v___x_1690_; 
v___x_1690_ = l_Lean_IR_ToIR_getFVarValue___redArg(v_fvarId_1682_, v_a_1347_);
lean_dec(v_fvarId_1682_);
if (lean_obj_tag(v___x_1690_) == 0)
{
lean_object* v_a_1691_; 
v_a_1691_ = lean_ctor_get(v___x_1690_, 0);
lean_inc(v_a_1691_);
lean_dec_ref_known(v___x_1690_, 1);
if (lean_obj_tag(v_a_1691_) == 0)
{
lean_object* v_id_1692_; lean_object* v___x_1693_; 
v_id_1692_ = lean_ctor_get(v_a_1691_, 0);
lean_inc(v_id_1692_);
lean_dec_ref_known(v_a_1691_, 1);
v___x_1693_ = l_Lean_IR_ToIR_lowerCode(v_k_1686_, v_a_1347_, v_a_1348_, v_a_1349_);
if (lean_obj_tag(v___x_1693_) == 0)
{
lean_object* v_a_1694_; lean_object* v___x_1696_; uint8_t v_isShared_1697_; uint8_t v_isSharedCheck_1704_; 
v_a_1694_ = lean_ctor_get(v___x_1693_, 0);
v_isSharedCheck_1704_ = !lean_is_exclusive(v___x_1693_);
if (v_isSharedCheck_1704_ == 0)
{
v___x_1696_ = v___x_1693_;
v_isShared_1697_ = v_isSharedCheck_1704_;
goto v_resetjp_1695_;
}
else
{
lean_inc(v_a_1694_);
lean_dec(v___x_1693_);
v___x_1696_ = lean_box(0);
v_isShared_1697_ = v_isSharedCheck_1704_;
goto v_resetjp_1695_;
}
v_resetjp_1695_:
{
lean_object* v___x_1699_; 
if (v_isShared_1689_ == 0)
{
lean_ctor_set_tag(v___x_1688_, 6);
lean_ctor_set(v___x_1688_, 2, v_a_1694_);
lean_ctor_set(v___x_1688_, 0, v_id_1692_);
v___x_1699_ = v___x_1688_;
goto v_reusejp_1698_;
}
else
{
lean_object* v_reuseFailAlloc_1703_; 
v_reuseFailAlloc_1703_ = lean_alloc_ctor(6, 3, 2);
lean_ctor_set(v_reuseFailAlloc_1703_, 0, v_id_1692_);
lean_ctor_set(v_reuseFailAlloc_1703_, 1, v_n_1683_);
lean_ctor_set(v_reuseFailAlloc_1703_, 2, v_a_1694_);
lean_ctor_set_uint8(v_reuseFailAlloc_1703_, sizeof(void*)*3, v_check_1684_);
lean_ctor_set_uint8(v_reuseFailAlloc_1703_, sizeof(void*)*3 + 1, v_persistent_1685_);
v___x_1699_ = v_reuseFailAlloc_1703_;
goto v_reusejp_1698_;
}
v_reusejp_1698_:
{
lean_object* v___x_1701_; 
if (v_isShared_1697_ == 0)
{
lean_ctor_set(v___x_1696_, 0, v___x_1699_);
v___x_1701_ = v___x_1696_;
goto v_reusejp_1700_;
}
else
{
lean_object* v_reuseFailAlloc_1702_; 
v_reuseFailAlloc_1702_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1702_, 0, v___x_1699_);
v___x_1701_ = v_reuseFailAlloc_1702_;
goto v_reusejp_1700_;
}
v_reusejp_1700_:
{
return v___x_1701_;
}
}
}
}
else
{
lean_dec(v_id_1692_);
lean_del_object(v___x_1688_);
lean_dec(v_n_1683_);
return v___x_1693_;
}
}
else
{
lean_object* v___x_1705_; lean_object* v___x_1706_; 
lean_dec(v_a_1691_);
lean_del_object(v___x_1688_);
lean_dec_ref(v_k_1686_);
lean_dec(v_n_1683_);
v___x_1705_ = lean_obj_once(&l_Lean_IR_ToIR_lowerCode___closed__12, &l_Lean_IR_ToIR_lowerCode___closed__12_once, _init_l_Lean_IR_ToIR_lowerCode___closed__12);
v___x_1706_ = l_panic___at___00Lean_IR_ToIR_lowerCode_spec__1(v___x_1705_, v_a_1347_, v_a_1348_, v_a_1349_);
return v___x_1706_;
}
}
else
{
lean_object* v_a_1707_; lean_object* v___x_1709_; uint8_t v_isShared_1710_; uint8_t v_isSharedCheck_1714_; 
lean_del_object(v___x_1688_);
lean_dec_ref(v_k_1686_);
lean_dec(v_n_1683_);
v_a_1707_ = lean_ctor_get(v___x_1690_, 0);
v_isSharedCheck_1714_ = !lean_is_exclusive(v___x_1690_);
if (v_isSharedCheck_1714_ == 0)
{
v___x_1709_ = v___x_1690_;
v_isShared_1710_ = v_isSharedCheck_1714_;
goto v_resetjp_1708_;
}
else
{
lean_inc(v_a_1707_);
lean_dec(v___x_1690_);
v___x_1709_ = lean_box(0);
v_isShared_1710_ = v_isSharedCheck_1714_;
goto v_resetjp_1708_;
}
v_resetjp_1708_:
{
lean_object* v___x_1712_; 
if (v_isShared_1710_ == 0)
{
v___x_1712_ = v___x_1709_;
goto v_reusejp_1711_;
}
else
{
lean_object* v_reuseFailAlloc_1713_; 
v_reuseFailAlloc_1713_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1713_, 0, v_a_1707_);
v___x_1712_ = v_reuseFailAlloc_1713_;
goto v_reusejp_1711_;
}
v_reusejp_1711_:
{
return v___x_1712_;
}
}
}
}
}
case 12:
{
lean_object* v_fvarId_1716_; lean_object* v_n_1717_; uint8_t v_check_1718_; uint8_t v_persistent_1719_; lean_object* v_k_1720_; lean_object* v___x_1721_; 
v_fvarId_1716_ = lean_ctor_get(v_c_1346_, 0);
lean_inc(v_fvarId_1716_);
v_n_1717_ = lean_ctor_get(v_c_1346_, 1);
lean_inc(v_n_1717_);
v_check_1718_ = lean_ctor_get_uint8(v_c_1346_, sizeof(void*)*4);
v_persistent_1719_ = lean_ctor_get_uint8(v_c_1346_, sizeof(void*)*4 + 1);
v_k_1720_ = lean_ctor_get(v_c_1346_, 3);
lean_inc_ref(v_k_1720_);
lean_dec_ref_known(v_c_1346_, 4);
v___x_1721_ = l_Lean_IR_ToIR_getFVarValue___redArg(v_fvarId_1716_, v_a_1347_);
lean_dec(v_fvarId_1716_);
if (lean_obj_tag(v___x_1721_) == 0)
{
lean_object* v_a_1722_; 
v_a_1722_ = lean_ctor_get(v___x_1721_, 0);
lean_inc(v_a_1722_);
lean_dec_ref_known(v___x_1721_, 1);
if (lean_obj_tag(v_a_1722_) == 0)
{
lean_object* v_id_1723_; lean_object* v___x_1724_; 
v_id_1723_ = lean_ctor_get(v_a_1722_, 0);
lean_inc(v_id_1723_);
lean_dec_ref_known(v_a_1722_, 1);
v___x_1724_ = l_Lean_IR_ToIR_lowerCode(v_k_1720_, v_a_1347_, v_a_1348_, v_a_1349_);
if (lean_obj_tag(v___x_1724_) == 0)
{
lean_object* v_a_1725_; lean_object* v___x_1727_; uint8_t v_isShared_1728_; uint8_t v_isSharedCheck_1733_; 
v_a_1725_ = lean_ctor_get(v___x_1724_, 0);
v_isSharedCheck_1733_ = !lean_is_exclusive(v___x_1724_);
if (v_isSharedCheck_1733_ == 0)
{
v___x_1727_ = v___x_1724_;
v_isShared_1728_ = v_isSharedCheck_1733_;
goto v_resetjp_1726_;
}
else
{
lean_inc(v_a_1725_);
lean_dec(v___x_1724_);
v___x_1727_ = lean_box(0);
v_isShared_1728_ = v_isSharedCheck_1733_;
goto v_resetjp_1726_;
}
v_resetjp_1726_:
{
lean_object* v___x_1729_; lean_object* v___x_1731_; 
v___x_1729_ = lean_alloc_ctor(7, 3, 2);
lean_ctor_set(v___x_1729_, 0, v_id_1723_);
lean_ctor_set(v___x_1729_, 1, v_n_1717_);
lean_ctor_set(v___x_1729_, 2, v_a_1725_);
lean_ctor_set_uint8(v___x_1729_, sizeof(void*)*3, v_check_1718_);
lean_ctor_set_uint8(v___x_1729_, sizeof(void*)*3 + 1, v_persistent_1719_);
if (v_isShared_1728_ == 0)
{
lean_ctor_set(v___x_1727_, 0, v___x_1729_);
v___x_1731_ = v___x_1727_;
goto v_reusejp_1730_;
}
else
{
lean_object* v_reuseFailAlloc_1732_; 
v_reuseFailAlloc_1732_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1732_, 0, v___x_1729_);
v___x_1731_ = v_reuseFailAlloc_1732_;
goto v_reusejp_1730_;
}
v_reusejp_1730_:
{
return v___x_1731_;
}
}
}
else
{
lean_dec(v_id_1723_);
lean_dec(v_n_1717_);
return v___x_1724_;
}
}
else
{
lean_object* v___x_1734_; lean_object* v___x_1735_; 
lean_dec(v_a_1722_);
lean_dec_ref(v_k_1720_);
lean_dec(v_n_1717_);
v___x_1734_ = lean_obj_once(&l_Lean_IR_ToIR_lowerCode___closed__13, &l_Lean_IR_ToIR_lowerCode___closed__13_once, _init_l_Lean_IR_ToIR_lowerCode___closed__13);
v___x_1735_ = l_panic___at___00Lean_IR_ToIR_lowerCode_spec__1(v___x_1734_, v_a_1347_, v_a_1348_, v_a_1349_);
return v___x_1735_;
}
}
else
{
lean_object* v_a_1736_; lean_object* v___x_1738_; uint8_t v_isShared_1739_; uint8_t v_isSharedCheck_1743_; 
lean_dec_ref(v_k_1720_);
lean_dec(v_n_1717_);
v_a_1736_ = lean_ctor_get(v___x_1721_, 0);
v_isSharedCheck_1743_ = !lean_is_exclusive(v___x_1721_);
if (v_isSharedCheck_1743_ == 0)
{
v___x_1738_ = v___x_1721_;
v_isShared_1739_ = v_isSharedCheck_1743_;
goto v_resetjp_1737_;
}
else
{
lean_inc(v_a_1736_);
lean_dec(v___x_1721_);
v___x_1738_ = lean_box(0);
v_isShared_1739_ = v_isSharedCheck_1743_;
goto v_resetjp_1737_;
}
v_resetjp_1737_:
{
lean_object* v___x_1741_; 
if (v_isShared_1739_ == 0)
{
v___x_1741_ = v___x_1738_;
goto v_reusejp_1740_;
}
else
{
lean_object* v_reuseFailAlloc_1742_; 
v_reuseFailAlloc_1742_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1742_, 0, v_a_1736_);
v___x_1741_ = v_reuseFailAlloc_1742_;
goto v_reusejp_1740_;
}
v_reusejp_1740_:
{
return v___x_1741_;
}
}
}
}
default: 
{
lean_object* v_fvarId_1744_; lean_object* v_k_1745_; lean_object* v___x_1747_; uint8_t v_isShared_1748_; uint8_t v_isSharedCheck_1774_; 
v_fvarId_1744_ = lean_ctor_get(v_c_1346_, 0);
v_k_1745_ = lean_ctor_get(v_c_1346_, 1);
v_isSharedCheck_1774_ = !lean_is_exclusive(v_c_1346_);
if (v_isSharedCheck_1774_ == 0)
{
v___x_1747_ = v_c_1346_;
v_isShared_1748_ = v_isSharedCheck_1774_;
goto v_resetjp_1746_;
}
else
{
lean_inc(v_k_1745_);
lean_inc(v_fvarId_1744_);
lean_dec(v_c_1346_);
v___x_1747_ = lean_box(0);
v_isShared_1748_ = v_isSharedCheck_1774_;
goto v_resetjp_1746_;
}
v_resetjp_1746_:
{
lean_object* v___x_1749_; 
v___x_1749_ = l_Lean_IR_ToIR_getFVarValue___redArg(v_fvarId_1744_, v_a_1347_);
lean_dec(v_fvarId_1744_);
if (lean_obj_tag(v___x_1749_) == 0)
{
lean_object* v_a_1750_; 
v_a_1750_ = lean_ctor_get(v___x_1749_, 0);
lean_inc(v_a_1750_);
lean_dec_ref_known(v___x_1749_, 1);
if (lean_obj_tag(v_a_1750_) == 0)
{
lean_object* v_id_1751_; lean_object* v___x_1752_; 
v_id_1751_ = lean_ctor_get(v_a_1750_, 0);
lean_inc(v_id_1751_);
lean_dec_ref_known(v_a_1750_, 1);
v___x_1752_ = l_Lean_IR_ToIR_lowerCode(v_k_1745_, v_a_1347_, v_a_1348_, v_a_1349_);
if (lean_obj_tag(v___x_1752_) == 0)
{
lean_object* v_a_1753_; lean_object* v___x_1755_; uint8_t v_isShared_1756_; uint8_t v_isSharedCheck_1763_; 
v_a_1753_ = lean_ctor_get(v___x_1752_, 0);
v_isSharedCheck_1763_ = !lean_is_exclusive(v___x_1752_);
if (v_isSharedCheck_1763_ == 0)
{
v___x_1755_ = v___x_1752_;
v_isShared_1756_ = v_isSharedCheck_1763_;
goto v_resetjp_1754_;
}
else
{
lean_inc(v_a_1753_);
lean_dec(v___x_1752_);
v___x_1755_ = lean_box(0);
v_isShared_1756_ = v_isSharedCheck_1763_;
goto v_resetjp_1754_;
}
v_resetjp_1754_:
{
lean_object* v___x_1758_; 
if (v_isShared_1748_ == 0)
{
lean_ctor_set_tag(v___x_1747_, 8);
lean_ctor_set(v___x_1747_, 1, v_a_1753_);
lean_ctor_set(v___x_1747_, 0, v_id_1751_);
v___x_1758_ = v___x_1747_;
goto v_reusejp_1757_;
}
else
{
lean_object* v_reuseFailAlloc_1762_; 
v_reuseFailAlloc_1762_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1762_, 0, v_id_1751_);
lean_ctor_set(v_reuseFailAlloc_1762_, 1, v_a_1753_);
v___x_1758_ = v_reuseFailAlloc_1762_;
goto v_reusejp_1757_;
}
v_reusejp_1757_:
{
lean_object* v___x_1760_; 
if (v_isShared_1756_ == 0)
{
lean_ctor_set(v___x_1755_, 0, v___x_1758_);
v___x_1760_ = v___x_1755_;
goto v_reusejp_1759_;
}
else
{
lean_object* v_reuseFailAlloc_1761_; 
v_reuseFailAlloc_1761_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1761_, 0, v___x_1758_);
v___x_1760_ = v_reuseFailAlloc_1761_;
goto v_reusejp_1759_;
}
v_reusejp_1759_:
{
return v___x_1760_;
}
}
}
}
else
{
lean_dec(v_id_1751_);
lean_del_object(v___x_1747_);
return v___x_1752_;
}
}
else
{
lean_object* v___x_1764_; lean_object* v___x_1765_; 
lean_dec(v_a_1750_);
lean_del_object(v___x_1747_);
lean_dec_ref(v_k_1745_);
v___x_1764_ = lean_obj_once(&l_Lean_IR_ToIR_lowerCode___closed__14, &l_Lean_IR_ToIR_lowerCode___closed__14_once, _init_l_Lean_IR_ToIR_lowerCode___closed__14);
v___x_1765_ = l_panic___at___00Lean_IR_ToIR_lowerCode_spec__1(v___x_1764_, v_a_1347_, v_a_1348_, v_a_1349_);
return v___x_1765_;
}
}
else
{
lean_object* v_a_1766_; lean_object* v___x_1768_; uint8_t v_isShared_1769_; uint8_t v_isSharedCheck_1773_; 
lean_del_object(v___x_1747_);
lean_dec_ref(v_k_1745_);
v_a_1766_ = lean_ctor_get(v___x_1749_, 0);
v_isSharedCheck_1773_ = !lean_is_exclusive(v___x_1749_);
if (v_isSharedCheck_1773_ == 0)
{
v___x_1768_ = v___x_1749_;
v_isShared_1769_ = v_isSharedCheck_1773_;
goto v_resetjp_1767_;
}
else
{
lean_inc(v_a_1766_);
lean_dec(v___x_1749_);
v___x_1768_ = lean_box(0);
v_isShared_1769_ = v_isSharedCheck_1773_;
goto v_resetjp_1767_;
}
v_resetjp_1767_:
{
lean_object* v___x_1771_; 
if (v_isShared_1769_ == 0)
{
v___x_1771_ = v___x_1768_;
goto v_reusejp_1770_;
}
else
{
lean_object* v_reuseFailAlloc_1772_; 
v_reuseFailAlloc_1772_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1772_, 0, v_a_1766_);
v___x_1771_ = v_reuseFailAlloc_1772_;
goto v_reusejp_1770_;
}
v_reusejp_1770_:
{
return v___x_1771_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_mkErased___redArg(lean_object* v_decl_1775_, lean_object* v_k_1776_, lean_object* v_a_1777_, lean_object* v_a_1778_, lean_object* v_a_1779_){
_start:
{
lean_object* v_fvarId_1781_; lean_object* v___x_1782_; 
v_fvarId_1781_ = lean_ctor_get(v_decl_1775_, 0);
lean_inc(v_fvarId_1781_);
lean_dec_ref(v_decl_1775_);
v___x_1782_ = l_Lean_IR_ToIR_bindErased___redArg(v_fvarId_1781_, v_a_1777_);
if (lean_obj_tag(v___x_1782_) == 0)
{
lean_object* v___x_1783_; 
lean_dec_ref_known(v___x_1782_, 1);
v___x_1783_ = l_Lean_IR_ToIR_lowerCode(v_k_1776_, v_a_1777_, v_a_1778_, v_a_1779_);
return v___x_1783_;
}
else
{
lean_object* v_a_1784_; lean_object* v___x_1786_; uint8_t v_isShared_1787_; uint8_t v_isSharedCheck_1791_; 
lean_dec_ref(v_k_1776_);
v_a_1784_ = lean_ctor_get(v___x_1782_, 0);
v_isSharedCheck_1791_ = !lean_is_exclusive(v___x_1782_);
if (v_isSharedCheck_1791_ == 0)
{
v___x_1786_ = v___x_1782_;
v_isShared_1787_ = v_isSharedCheck_1791_;
goto v_resetjp_1785_;
}
else
{
lean_inc(v_a_1784_);
lean_dec(v___x_1782_);
v___x_1786_ = lean_box(0);
v_isShared_1787_ = v_isSharedCheck_1791_;
goto v_resetjp_1785_;
}
v_resetjp_1785_:
{
lean_object* v___x_1789_; 
if (v_isShared_1787_ == 0)
{
v___x_1789_ = v___x_1786_;
goto v_reusejp_1788_;
}
else
{
lean_object* v_reuseFailAlloc_1790_; 
v_reuseFailAlloc_1790_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1790_, 0, v_a_1784_);
v___x_1789_ = v_reuseFailAlloc_1790_;
goto v_reusejp_1788_;
}
v_reusejp_1788_:
{
return v___x_1789_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_mkErased___redArg___boxed(lean_object* v_decl_1792_, lean_object* v_k_1793_, lean_object* v_a_1794_, lean_object* v_a_1795_, lean_object* v_a_1796_, lean_object* v_a_1797_){
_start:
{
lean_object* v_res_1798_; 
v_res_1798_ = l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_mkErased___redArg(v_decl_1792_, v_k_1793_, v_a_1794_, v_a_1795_, v_a_1796_);
lean_dec(v_a_1796_);
lean_dec_ref(v_a_1795_);
lean_dec(v_a_1794_);
return v_res_1798_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_withGetFVarValue___boxed(lean_object* v_decl_1799_, lean_object* v_k_1800_, lean_object* v_fvarId_1801_, lean_object* v_f_1802_, lean_object* v_a_1803_, lean_object* v_a_1804_, lean_object* v_a_1805_, lean_object* v_a_1806_){
_start:
{
lean_object* v_res_1807_; 
v_res_1807_ = l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_withGetFVarValue(v_decl_1799_, v_k_1800_, v_fvarId_1801_, v_f_1802_, v_a_1803_, v_a_1804_, v_a_1805_);
lean_dec(v_a_1805_);
lean_dec_ref(v_a_1804_);
lean_dec(v_a_1803_);
lean_dec(v_fvarId_1801_);
return v_res_1807_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__4___boxed(lean_object* v_sz_1808_, lean_object* v_i_1809_, lean_object* v_bs_1810_, lean_object* v___y_1811_, lean_object* v___y_1812_, lean_object* v___y_1813_, lean_object* v___y_1814_){
_start:
{
size_t v_sz_boxed_1815_; size_t v_i_boxed_1816_; lean_object* v_res_1817_; 
v_sz_boxed_1815_ = lean_unbox_usize(v_sz_1808_);
lean_dec(v_sz_1808_);
v_i_boxed_1816_ = lean_unbox_usize(v_i_1809_);
lean_dec(v_i_1809_);
v_res_1817_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__4(v_sz_boxed_1815_, v_i_boxed_1816_, v_bs_1810_, v___y_1811_, v___y_1812_, v___y_1813_);
lean_dec(v___y_1813_);
lean_dec_ref(v___y_1812_);
lean_dec(v___y_1811_);
return v_res_1817_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerAlt___boxed(lean_object* v_a_1818_, lean_object* v_a_1819_, lean_object* v_a_1820_, lean_object* v_a_1821_, lean_object* v_a_1822_){
_start:
{
lean_object* v_res_1823_; 
v_res_1823_ = l_Lean_IR_ToIR_lowerAlt(v_a_1818_, v_a_1819_, v_a_1820_, v_a_1821_);
lean_dec(v_a_1821_);
lean_dec_ref(v_a_1820_);
lean_dec(v_a_1819_);
return v_res_1823_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerLet___boxed(lean_object* v_decl_1824_, lean_object* v_k_1825_, lean_object* v_a_1826_, lean_object* v_a_1827_, lean_object* v_a_1828_, lean_object* v_a_1829_){
_start:
{
lean_object* v_res_1830_; 
v_res_1830_ = l_Lean_IR_ToIR_lowerLet(v_decl_1824_, v_k_1825_, v_a_1826_, v_a_1827_, v_a_1828_);
lean_dec(v_a_1828_);
lean_dec_ref(v_a_1827_);
lean_dec(v_a_1826_);
return v_res_1830_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerCode___boxed(lean_object* v_c_1831_, lean_object* v_a_1832_, lean_object* v_a_1833_, lean_object* v_a_1834_, lean_object* v_a_1835_){
_start:
{
lean_object* v_res_1836_; 
v_res_1836_ = l_Lean_IR_ToIR_lowerCode(v_c_1831_, v_a_1832_, v_a_1833_, v_a_1834_);
lean_dec(v_a_1834_);
lean_dec_ref(v_a_1833_);
lean_dec(v_a_1832_);
return v_res_1836_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_mkErased(lean_object* v_decl_1837_, lean_object* v_k_1838_, lean_object* v_x_1839_, lean_object* v_a_1840_, lean_object* v_a_1841_, lean_object* v_a_1842_){
_start:
{
lean_object* v___x_1844_; 
v___x_1844_ = l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_mkErased___redArg(v_decl_1837_, v_k_1838_, v_a_1840_, v_a_1841_, v_a_1842_);
return v___x_1844_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_mkErased___boxed(lean_object* v_decl_1845_, lean_object* v_k_1846_, lean_object* v_x_1847_, lean_object* v_a_1848_, lean_object* v_a_1849_, lean_object* v_a_1850_, lean_object* v_a_1851_){
_start:
{
lean_object* v_res_1852_; 
v_res_1852_ = l___private_Lean_Compiler_IR_ToIR_0__Lean_IR_ToIR_lowerLet_mkErased(v_decl_1845_, v_k_1846_, v_x_1847_, v_a_1848_, v_a_1849_, v_a_1850_);
lean_dec(v_a_1850_);
lean_dec_ref(v_a_1849_);
lean_dec(v_a_1848_);
return v_res_1852_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__2(size_t v_sz_1853_, size_t v_i_1854_, lean_object* v_bs_1855_, lean_object* v___y_1856_, lean_object* v___y_1857_, lean_object* v___y_1858_){
_start:
{
lean_object* v___x_1860_; 
v___x_1860_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__2___redArg(v_sz_1853_, v_i_1854_, v_bs_1855_, v___y_1856_);
return v___x_1860_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__2___boxed(lean_object* v_sz_1861_, lean_object* v_i_1862_, lean_object* v_bs_1863_, lean_object* v___y_1864_, lean_object* v___y_1865_, lean_object* v___y_1866_, lean_object* v___y_1867_){
_start:
{
size_t v_sz_boxed_1868_; size_t v_i_boxed_1869_; lean_object* v_res_1870_; 
v_sz_boxed_1868_ = lean_unbox_usize(v_sz_1861_);
lean_dec(v_sz_1861_);
v_i_boxed_1869_ = lean_unbox_usize(v_i_1862_);
lean_dec(v_i_1862_);
v_res_1870_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__2(v_sz_boxed_1868_, v_i_boxed_1869_, v_bs_1863_, v___y_1864_, v___y_1865_, v___y_1866_);
lean_dec(v___y_1866_);
lean_dec_ref(v___y_1865_);
lean_dec(v___y_1864_);
return v_res_1870_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__3(size_t v_sz_1871_, size_t v_i_1872_, lean_object* v_bs_1873_, lean_object* v___y_1874_, lean_object* v___y_1875_, lean_object* v___y_1876_){
_start:
{
lean_object* v___x_1878_; 
v___x_1878_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__3___redArg(v_sz_1871_, v_i_1872_, v_bs_1873_, v___y_1874_);
return v___x_1878_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__3___boxed(lean_object* v_sz_1879_, lean_object* v_i_1880_, lean_object* v_bs_1881_, lean_object* v___y_1882_, lean_object* v___y_1883_, lean_object* v___y_1884_, lean_object* v___y_1885_){
_start:
{
size_t v_sz_boxed_1886_; size_t v_i_boxed_1887_; lean_object* v_res_1888_; 
v_sz_boxed_1886_ = lean_unbox_usize(v_sz_1879_);
lean_dec(v_sz_1879_);
v_i_boxed_1887_ = lean_unbox_usize(v_i_1880_);
lean_dec(v_i_1880_);
v_res_1888_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__3(v_sz_boxed_1886_, v_i_boxed_1887_, v_bs_1881_, v___y_1882_, v___y_1883_, v___y_1884_);
lean_dec(v___y_1884_);
lean_dec_ref(v___y_1883_);
lean_dec(v___y_1882_);
return v_res_1888_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerDecl(lean_object* v_d_1889_, lean_object* v_a_1890_, lean_object* v_a_1891_, lean_object* v_a_1892_){
_start:
{
lean_object* v_toSignature_1894_; lean_object* v_value_1895_; lean_object* v_name_1896_; lean_object* v_type_1897_; lean_object* v_params_1898_; size_t v_sz_1899_; size_t v___x_1900_; lean_object* v___x_1901_; 
v_toSignature_1894_ = lean_ctor_get(v_d_1889_, 0);
lean_inc_ref(v_toSignature_1894_);
v_value_1895_ = lean_ctor_get(v_d_1889_, 1);
lean_inc_ref(v_value_1895_);
lean_dec_ref(v_d_1889_);
v_name_1896_ = lean_ctor_get(v_toSignature_1894_, 0);
lean_inc(v_name_1896_);
v_type_1897_ = lean_ctor_get(v_toSignature_1894_, 2);
lean_inc_ref(v_type_1897_);
v_params_1898_ = lean_ctor_get(v_toSignature_1894_, 3);
lean_inc_ref(v_params_1898_);
lean_dec_ref(v_toSignature_1894_);
v_sz_1899_ = lean_array_size(v_params_1898_);
v___x_1900_ = ((size_t)0ULL);
v___x_1901_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_ToIR_lowerCode_spec__2___redArg(v_sz_1899_, v___x_1900_, v_params_1898_, v_a_1890_);
if (lean_obj_tag(v___x_1901_) == 0)
{
lean_object* v_a_1902_; lean_object* v___x_1904_; uint8_t v_isShared_1905_; uint8_t v_isSharedCheck_1966_; 
v_a_1902_ = lean_ctor_get(v___x_1901_, 0);
v_isSharedCheck_1966_ = !lean_is_exclusive(v___x_1901_);
if (v_isSharedCheck_1966_ == 0)
{
v___x_1904_ = v___x_1901_;
v_isShared_1905_ = v_isSharedCheck_1966_;
goto v_resetjp_1903_;
}
else
{
lean_inc(v_a_1902_);
lean_dec(v___x_1901_);
v___x_1904_ = lean_box(0);
v_isShared_1905_ = v_isSharedCheck_1966_;
goto v_resetjp_1903_;
}
v_resetjp_1903_:
{
lean_object* v___x_1906_; 
v___x_1906_ = l_Lean_IR_toIRType(v_type_1897_);
lean_dec_ref(v_type_1897_);
if (lean_obj_tag(v_value_1895_) == 0)
{
lean_object* v_code_1907_; lean_object* v___x_1909_; uint8_t v_isShared_1910_; uint8_t v_isSharedCheck_1941_; 
lean_del_object(v___x_1904_);
v_code_1907_ = lean_ctor_get(v_value_1895_, 0);
v_isSharedCheck_1941_ = !lean_is_exclusive(v_value_1895_);
if (v_isSharedCheck_1941_ == 0)
{
v___x_1909_ = v_value_1895_;
v_isShared_1910_ = v_isSharedCheck_1941_;
goto v_resetjp_1908_;
}
else
{
lean_inc(v_code_1907_);
lean_dec(v_value_1895_);
v___x_1909_ = lean_box(0);
v_isShared_1910_ = v_isSharedCheck_1941_;
goto v_resetjp_1908_;
}
v_resetjp_1908_:
{
lean_object* v___x_1911_; 
v___x_1911_ = l_Lean_IR_ToIR_lowerCode(v_code_1907_, v_a_1890_, v_a_1891_, v_a_1892_);
if (lean_obj_tag(v___x_1911_) == 0)
{
lean_object* v_a_1912_; lean_object* v___x_1914_; uint8_t v_isShared_1915_; uint8_t v_isSharedCheck_1932_; 
v_a_1912_ = lean_ctor_get(v___x_1911_, 0);
v_isSharedCheck_1932_ = !lean_is_exclusive(v___x_1911_);
if (v_isSharedCheck_1932_ == 0)
{
v___x_1914_ = v___x_1911_;
v_isShared_1915_ = v_isSharedCheck_1932_;
goto v_resetjp_1913_;
}
else
{
lean_inc(v_a_1912_);
lean_dec(v___x_1911_);
v___x_1914_ = lean_box(0);
v_isShared_1915_ = v_isSharedCheck_1932_;
goto v_resetjp_1913_;
}
v_resetjp_1913_:
{
lean_object* v___x_1916_; lean_object* v_nextJpId_1917_; lean_object* v___x_1918_; lean_object* v___x_1919_; lean_object* v___x_1920_; lean_object* v_nextVarId_1921_; lean_object* v___x_1922_; lean_object* v___x_1923_; lean_object* v___x_1924_; lean_object* v___x_1925_; lean_object* v___x_1927_; 
v___x_1916_ = lean_st_ref_get(v_a_1890_);
v_nextJpId_1917_ = lean_ctor_get(v___x_1916_, 3);
lean_inc(v_nextJpId_1917_);
lean_dec(v___x_1916_);
v___x_1918_ = lean_unsigned_to_nat(1u);
v___x_1919_ = lean_nat_sub(v_nextJpId_1917_, v___x_1918_);
lean_dec(v_nextJpId_1917_);
v___x_1920_ = lean_st_ref_get(v_a_1890_);
v_nextVarId_1921_ = lean_ctor_get(v___x_1920_, 2);
lean_inc(v_nextVarId_1921_);
lean_dec(v___x_1920_);
v___x_1922_ = lean_nat_sub(v_nextVarId_1921_, v___x_1918_);
lean_dec(v_nextVarId_1921_);
v___x_1923_ = lean_box(0);
v___x_1924_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1924_, 0, v___x_1923_);
lean_ctor_set(v___x_1924_, 1, v___x_1919_);
lean_ctor_set(v___x_1924_, 2, v___x_1922_);
v___x_1925_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1925_, 0, v_name_1896_);
lean_ctor_set(v___x_1925_, 1, v_a_1902_);
lean_ctor_set(v___x_1925_, 2, v___x_1906_);
lean_ctor_set(v___x_1925_, 3, v_a_1912_);
lean_ctor_set(v___x_1925_, 4, v___x_1924_);
if (v_isShared_1910_ == 0)
{
lean_ctor_set_tag(v___x_1909_, 1);
lean_ctor_set(v___x_1909_, 0, v___x_1925_);
v___x_1927_ = v___x_1909_;
goto v_reusejp_1926_;
}
else
{
lean_object* v_reuseFailAlloc_1931_; 
v_reuseFailAlloc_1931_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1931_, 0, v___x_1925_);
v___x_1927_ = v_reuseFailAlloc_1931_;
goto v_reusejp_1926_;
}
v_reusejp_1926_:
{
lean_object* v___x_1929_; 
if (v_isShared_1915_ == 0)
{
lean_ctor_set(v___x_1914_, 0, v___x_1927_);
v___x_1929_ = v___x_1914_;
goto v_reusejp_1928_;
}
else
{
lean_object* v_reuseFailAlloc_1930_; 
v_reuseFailAlloc_1930_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1930_, 0, v___x_1927_);
v___x_1929_ = v_reuseFailAlloc_1930_;
goto v_reusejp_1928_;
}
v_reusejp_1928_:
{
return v___x_1929_;
}
}
}
}
else
{
lean_object* v_a_1933_; lean_object* v___x_1935_; uint8_t v_isShared_1936_; uint8_t v_isSharedCheck_1940_; 
lean_del_object(v___x_1909_);
lean_dec(v___x_1906_);
lean_dec(v_a_1902_);
lean_dec(v_name_1896_);
v_a_1933_ = lean_ctor_get(v___x_1911_, 0);
v_isSharedCheck_1940_ = !lean_is_exclusive(v___x_1911_);
if (v_isSharedCheck_1940_ == 0)
{
v___x_1935_ = v___x_1911_;
v_isShared_1936_ = v_isSharedCheck_1940_;
goto v_resetjp_1934_;
}
else
{
lean_inc(v_a_1933_);
lean_dec(v___x_1911_);
v___x_1935_ = lean_box(0);
v_isShared_1936_ = v_isSharedCheck_1940_;
goto v_resetjp_1934_;
}
v_resetjp_1934_:
{
lean_object* v___x_1938_; 
if (v_isShared_1936_ == 0)
{
v___x_1938_ = v___x_1935_;
goto v_reusejp_1937_;
}
else
{
lean_object* v_reuseFailAlloc_1939_; 
v_reuseFailAlloc_1939_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1939_, 0, v_a_1933_);
v___x_1938_ = v_reuseFailAlloc_1939_;
goto v_reusejp_1937_;
}
v_reusejp_1937_:
{
return v___x_1938_;
}
}
}
}
}
else
{
lean_object* v_externAttrData_1942_; lean_object* v___x_1944_; uint8_t v_isShared_1945_; uint8_t v_isSharedCheck_1965_; 
v_externAttrData_1942_ = lean_ctor_get(v_value_1895_, 0);
v_isSharedCheck_1965_ = !lean_is_exclusive(v_value_1895_);
if (v_isSharedCheck_1965_ == 0)
{
v___x_1944_ = v_value_1895_;
v_isShared_1945_ = v_isSharedCheck_1965_;
goto v_resetjp_1943_;
}
else
{
lean_inc(v_externAttrData_1942_);
lean_dec(v_value_1895_);
v___x_1944_ = lean_box(0);
v_isShared_1945_ = v_isSharedCheck_1965_;
goto v_resetjp_1943_;
}
v_resetjp_1943_:
{
uint8_t v___x_1946_; 
v___x_1946_ = l_List_isEmpty___redArg(v_externAttrData_1942_);
if (v___x_1946_ == 0)
{
lean_object* v___x_1947_; lean_object* v___x_1949_; 
v___x_1947_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_1947_, 0, v_name_1896_);
lean_ctor_set(v___x_1947_, 1, v_a_1902_);
lean_ctor_set(v___x_1947_, 2, v___x_1906_);
lean_ctor_set(v___x_1947_, 3, v_externAttrData_1942_);
if (v_isShared_1945_ == 0)
{
lean_ctor_set(v___x_1944_, 0, v___x_1947_);
v___x_1949_ = v___x_1944_;
goto v_reusejp_1948_;
}
else
{
lean_object* v_reuseFailAlloc_1953_; 
v_reuseFailAlloc_1953_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1953_, 0, v___x_1947_);
v___x_1949_ = v_reuseFailAlloc_1953_;
goto v_reusejp_1948_;
}
v_reusejp_1948_:
{
lean_object* v___x_1951_; 
if (v_isShared_1905_ == 0)
{
lean_ctor_set(v___x_1904_, 0, v___x_1949_);
v___x_1951_ = v___x_1904_;
goto v_reusejp_1950_;
}
else
{
lean_object* v_reuseFailAlloc_1952_; 
v_reuseFailAlloc_1952_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1952_, 0, v___x_1949_);
v___x_1951_ = v_reuseFailAlloc_1952_;
goto v_reusejp_1950_;
}
v_reusejp_1950_:
{
return v___x_1951_;
}
}
}
else
{
lean_object* v___x_1954_; lean_object* v___x_1955_; lean_object* v___x_1957_; uint8_t v_isShared_1958_; uint8_t v_isSharedCheck_1963_; 
lean_del_object(v___x_1944_);
lean_dec(v_externAttrData_1942_);
lean_del_object(v___x_1904_);
v___x_1954_ = l_Lean_IR_mkDummyExternDecl(v_name_1896_, v_a_1902_, v___x_1906_);
v___x_1955_ = l_Lean_IR_ToIR_addDecl___redArg(v___x_1954_, v_a_1892_);
v_isSharedCheck_1963_ = !lean_is_exclusive(v___x_1955_);
if (v_isSharedCheck_1963_ == 0)
{
lean_object* v_unused_1964_; 
v_unused_1964_ = lean_ctor_get(v___x_1955_, 0);
lean_dec(v_unused_1964_);
v___x_1957_ = v___x_1955_;
v_isShared_1958_ = v_isSharedCheck_1963_;
goto v_resetjp_1956_;
}
else
{
lean_dec(v___x_1955_);
v___x_1957_ = lean_box(0);
v_isShared_1958_ = v_isSharedCheck_1963_;
goto v_resetjp_1956_;
}
v_resetjp_1956_:
{
lean_object* v___x_1959_; lean_object* v___x_1961_; 
v___x_1959_ = lean_box(0);
if (v_isShared_1958_ == 0)
{
lean_ctor_set(v___x_1957_, 0, v___x_1959_);
v___x_1961_ = v___x_1957_;
goto v_reusejp_1960_;
}
else
{
lean_object* v_reuseFailAlloc_1962_; 
v_reuseFailAlloc_1962_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1962_, 0, v___x_1959_);
v___x_1961_ = v_reuseFailAlloc_1962_;
goto v_reusejp_1960_;
}
v_reusejp_1960_:
{
return v___x_1961_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_1967_; lean_object* v___x_1969_; uint8_t v_isShared_1970_; uint8_t v_isSharedCheck_1974_; 
lean_dec_ref(v_type_1897_);
lean_dec(v_name_1896_);
lean_dec_ref(v_value_1895_);
v_a_1967_ = lean_ctor_get(v___x_1901_, 0);
v_isSharedCheck_1974_ = !lean_is_exclusive(v___x_1901_);
if (v_isSharedCheck_1974_ == 0)
{
v___x_1969_ = v___x_1901_;
v_isShared_1970_ = v_isSharedCheck_1974_;
goto v_resetjp_1968_;
}
else
{
lean_inc(v_a_1967_);
lean_dec(v___x_1901_);
v___x_1969_ = lean_box(0);
v_isShared_1970_ = v_isSharedCheck_1974_;
goto v_resetjp_1968_;
}
v_resetjp_1968_:
{
lean_object* v___x_1972_; 
if (v_isShared_1970_ == 0)
{
v___x_1972_ = v___x_1969_;
goto v_reusejp_1971_;
}
else
{
lean_object* v_reuseFailAlloc_1973_; 
v_reuseFailAlloc_1973_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1973_, 0, v_a_1967_);
v___x_1972_ = v_reuseFailAlloc_1973_;
goto v_reusejp_1971_;
}
v_reusejp_1971_:
{
return v___x_1972_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_ToIR_lowerDecl___boxed(lean_object* v_d_1975_, lean_object* v_a_1976_, lean_object* v_a_1977_, lean_object* v_a_1978_, lean_object* v_a_1979_){
_start:
{
lean_object* v_res_1980_; 
v_res_1980_ = l_Lean_IR_ToIR_lowerDecl(v_d_1975_, v_a_1976_, v_a_1977_, v_a_1978_);
lean_dec(v_a_1978_);
lean_dec_ref(v_a_1977_);
lean_dec(v_a_1976_);
return v_res_1980_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_IR_toIR_spec__0(lean_object* v_as_1981_, size_t v_sz_1982_, size_t v_i_1983_, lean_object* v_b_1984_, lean_object* v___y_1985_, lean_object* v___y_1986_){
_start:
{
lean_object* v_a_1989_; uint8_t v___x_1993_; 
v___x_1993_ = lean_usize_dec_lt(v_i_1983_, v_sz_1982_);
if (v___x_1993_ == 0)
{
lean_object* v___x_1994_; 
v___x_1994_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1994_, 0, v_b_1984_);
return v___x_1994_;
}
else
{
lean_object* v_a_1995_; lean_object* v___x_1996_; lean_object* v___x_1997_; 
v_a_1995_ = lean_array_uget_borrowed(v_as_1981_, v_i_1983_);
lean_inc(v_a_1995_);
v___x_1996_ = lean_alloc_closure((void*)(l_Lean_IR_ToIR_lowerDecl___boxed), 5, 1);
lean_closure_set(v___x_1996_, 0, v_a_1995_);
v___x_1997_ = l_Lean_IR_ToIR_M_run___redArg(v___x_1996_, v___y_1985_, v___y_1986_);
if (lean_obj_tag(v___x_1997_) == 0)
{
lean_object* v_a_1998_; 
v_a_1998_ = lean_ctor_get(v___x_1997_, 0);
lean_inc(v_a_1998_);
lean_dec_ref_known(v___x_1997_, 1);
if (lean_obj_tag(v_a_1998_) == 1)
{
lean_object* v_val_1999_; lean_object* v___x_2000_; 
v_val_1999_ = lean_ctor_get(v_a_1998_, 0);
lean_inc(v_val_1999_);
lean_dec_ref_known(v_a_1998_, 1);
v___x_2000_ = lean_array_push(v_b_1984_, v_val_1999_);
v_a_1989_ = v___x_2000_;
goto v___jp_1988_;
}
else
{
lean_dec(v_a_1998_);
v_a_1989_ = v_b_1984_;
goto v___jp_1988_;
}
}
else
{
lean_object* v_a_2001_; lean_object* v___x_2003_; uint8_t v_isShared_2004_; uint8_t v_isSharedCheck_2008_; 
lean_dec_ref(v_b_1984_);
v_a_2001_ = lean_ctor_get(v___x_1997_, 0);
v_isSharedCheck_2008_ = !lean_is_exclusive(v___x_1997_);
if (v_isSharedCheck_2008_ == 0)
{
v___x_2003_ = v___x_1997_;
v_isShared_2004_ = v_isSharedCheck_2008_;
goto v_resetjp_2002_;
}
else
{
lean_inc(v_a_2001_);
lean_dec(v___x_1997_);
v___x_2003_ = lean_box(0);
v_isShared_2004_ = v_isSharedCheck_2008_;
goto v_resetjp_2002_;
}
v_resetjp_2002_:
{
lean_object* v___x_2006_; 
if (v_isShared_2004_ == 0)
{
v___x_2006_ = v___x_2003_;
goto v_reusejp_2005_;
}
else
{
lean_object* v_reuseFailAlloc_2007_; 
v_reuseFailAlloc_2007_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2007_, 0, v_a_2001_);
v___x_2006_ = v_reuseFailAlloc_2007_;
goto v_reusejp_2005_;
}
v_reusejp_2005_:
{
return v___x_2006_;
}
}
}
}
v___jp_1988_:
{
size_t v___x_1990_; size_t v___x_1991_; 
v___x_1990_ = ((size_t)1ULL);
v___x_1991_ = lean_usize_add(v_i_1983_, v___x_1990_);
v_i_1983_ = v___x_1991_;
v_b_1984_ = v_a_1989_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_IR_toIR_spec__0___boxed(lean_object* v_as_2009_, lean_object* v_sz_2010_, lean_object* v_i_2011_, lean_object* v_b_2012_, lean_object* v___y_2013_, lean_object* v___y_2014_, lean_object* v___y_2015_){
_start:
{
size_t v_sz_boxed_2016_; size_t v_i_boxed_2017_; lean_object* v_res_2018_; 
v_sz_boxed_2016_ = lean_unbox_usize(v_sz_2010_);
lean_dec(v_sz_2010_);
v_i_boxed_2017_ = lean_unbox_usize(v_i_2011_);
lean_dec(v_i_2011_);
v_res_2018_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_IR_toIR_spec__0(v_as_2009_, v_sz_boxed_2016_, v_i_boxed_2017_, v_b_2012_, v___y_2013_, v___y_2014_);
lean_dec(v___y_2014_);
lean_dec_ref(v___y_2013_);
lean_dec_ref(v_as_2009_);
return v_res_2018_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_toIR(lean_object* v_decls_2021_, lean_object* v_a_2022_, lean_object* v_a_2023_){
_start:
{
lean_object* v_irDecls_2025_; size_t v_sz_2026_; size_t v___x_2027_; lean_object* v___x_2028_; 
v_irDecls_2025_ = ((lean_object*)(l_Lean_IR_toIR___closed__0));
v_sz_2026_ = lean_array_size(v_decls_2021_);
v___x_2027_ = ((size_t)0ULL);
v___x_2028_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_IR_toIR_spec__0(v_decls_2021_, v_sz_2026_, v___x_2027_, v_irDecls_2025_, v_a_2022_, v_a_2023_);
return v___x_2028_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_toIR___boxed(lean_object* v_decls_2029_, lean_object* v_a_2030_, lean_object* v_a_2031_, lean_object* v_a_2032_){
_start:
{
lean_object* v_res_2033_; 
v_res_2033_ = l_Lean_IR_toIR(v_decls_2029_, v_a_2030_, v_a_2031_);
lean_dec(v_a_2031_);
lean_dec_ref(v_a_2030_);
lean_dec_ref(v_decls_2029_);
return v_res_2033_;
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
