// Lean compiler output
// Module: Lean.Compiler.LCNF.ElimDeadBranches
// Imports: public import Lean.Compiler.LCNF.InferType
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
uint8_t l_Lean_instBEqFVarId_beq(lean_object*, lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_SimplePersistentEnvExtension_replayOfFilter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_fswap(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Name_quickLt(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_mk(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_registerSimplePersistentEnvExtension___redArg(lean_object*);
lean_object* l_Lean_Name_toString(lean_object*, uint8_t);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Std_Format_join(lean_object*);
lean_object* lean_string_length(lean_object*);
lean_object* lean_nat_to_int(lean_object*);
uint64_t l_Lean_instHashableFVarId_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_HashMap_instInhabited___redArg();
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedInductiveVal_default;
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_InductiveVal_numCtors(lean_object*);
lean_object* l_List_head_x21___redArg(lean_object*, lean_object*);
lean_object* l_List_lengthTR___redArg(lean_object*);
extern lean_object* l_Std_Format_defWidth;
lean_object* l_Std_Format_pretty(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
extern lean_object* l_Lean_NameSet_empty;
size_t lean_array_size(lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
uint8_t l_Lean_NameSet_contains(lean_object*, lean_object*);
lean_object* l_Lean_NameSet_insert(lean_object*, lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_getPhase___redArg(lean_object*);
lean_object* l_Lean_Compiler_LCNF_getDeclAt_x3f(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_Decl_getArity___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_instInhabited___redArg();
lean_object* lean_thunk_pure(lean_object*);
lean_object* l_Lean_instInhabitedPersistentEnvExtensionState___redArg(lean_object*);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* lean_thunk_get_own(lean_object*);
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* l_Lean_PersistentEnvExtension_getModuleEntries___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_PersistentEnvExtension_getModuleIREntries___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_findFunDecl_x3f___redArg(uint8_t, lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_getFunDecl(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_zip___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_attachCodeDecls___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_Decl_size(uint8_t, lean_object*);
lean_object* l_instDecidableEqNat___boxed(lean_object*, lean_object*);
lean_object* l_Nat_decLt___boxed(lean_object*, lean_object*);
lean_object* l_String_decidableLT___boxed(lean_object*, lean_object*);
uint8_t l_Prod_Lex_instDecidableRelOfDecidableEq___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_instInhabitedDecl_default___redArg();
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Compiler_LCNF_mkAuxLetDecl(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadEIO___redArg();
lean_object* l_StateRefT_x27_instMonad___redArg(lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_instInhabited___redArg();
lean_object* l_instInhabitedReaderT___redArg___lam__0___boxed(lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
lean_object* l_Lean_Compiler_LCNF_instInhabitedCode_default__1___redArg();
lean_object* l_Lean_Compiler_LCNF_eraseCode___redArg(uint8_t, lean_object*, lean_object*);
lean_object* l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_getBinderName(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* l_Lean_MessageData_ofFormat(lean_object*);
lean_object* l_Lean_Compiler_LCNF_getPurity___redArg(lean_object*);
lean_object* l_Lean_Compiler_LCNF_LCtx_toLocalContext(lean_object*, uint8_t);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
double lean_float_of_nat(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_replaceFVars(uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_String_quote(lean_object*);
lean_object* l_Std_Format_fill(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_id___boxed(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* l_Lean_MessageData_ofList(lean_object*);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
lean_object* lean_io_mono_nanos_now();
double lean_float_div(double, double);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_toArray___redArg(lean_object*);
extern lean_object* l_Lean_trace_profiler;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_append___redArg(lean_object*, lean_object*);
double lean_float_sub(double, double);
uint8_t lean_float_decLt(double, double);
extern lean_object* l_Lean_trace_profiler_useHeartbeats;
extern lean_object* l_Lean_trace_profiler_threshold;
lean_object* lean_io_get_num_heartbeats();
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l_Array_binSearchAux___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_bot_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_bot_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_top_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_top_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_ctor_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_ctor_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_choice_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_choice_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_instInhabitedValue_default;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_instInhabitedValue;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_maxValueDepth;
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_beq_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_UnreachableBranches_Value_beq(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_any___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_beq_spec__0(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_all___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_beq_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_all___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_beq_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_any___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_beq_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_beq_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_beq___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_beq_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_beq_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Compiler_LCNF_UnreachableBranches_Value_instBEq___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_UnreachableBranches_Value_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_instBEq___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_UnreachableBranches_Value_instBEq___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_instBEq = (const lean_object*)&l_Lean_Compiler_LCNF_UnreachableBranches_Value_instBEq___closed__0_value;
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat_spec__3_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat_spec__3(lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 1, .m_data = "⊥"};
static const lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__0_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__0_value)}};
static const lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__1_value;
static const lean_string_object l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 1, .m_data = "⊤"};
static const lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__2 = (const lean_object*)&l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__2_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__2_value)}};
static const lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__3 = (const lean_object*)&l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__3_value;
static const lean_string_object l_List_mapTR_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = " "};
static const lean_object* l_List_mapTR_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat_spec__0___closed__0 = (const lean_object*)&l_List_mapTR_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat_spec__0___closed__0_value;
static const lean_ctor_object l_List_mapTR_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_mapTR_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat_spec__0___closed__0_value)}};
static const lean_object* l_List_mapTR_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat_spec__0___closed__1 = (const lean_object*)&l_List_mapTR_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat_spec__0___closed__1_value;
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat_spec__0(lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "("};
static const lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__4 = (const lean_object*)&l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__4_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__6;
static lean_once_cell_t l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__7;
static const lean_ctor_object l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__4_value)}};
static const lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__8 = (const lean_object*)&l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__8_value;
static const lean_string_object l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ")"};
static const lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__5 = (const lean_object*)&l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__5_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__5_value)}};
static const lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__9 = (const lean_object*)&l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__9_value;
static const lean_string_object l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = " | "};
static const lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__10 = (const lean_object*)&l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__10_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__10_value)}};
static const lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__11 = (const lean_object*)&l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__11_value;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat(lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_instRepr___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_instRepr___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Compiler_LCNF_UnreachableBranches_Value_instRepr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_UnreachableBranches_Value_instRepr___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_instRepr___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_UnreachableBranches_Value_instRepr___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_instRepr = (const lean_object*)&l_Lean_Compiler_LCNF_UnreachableBranches_Value_instRepr___closed__0_value;
static const lean_closure_object l_panic___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor_spec__0___closed__0 = (const lean_object*)&l_panic___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor_spec__0___closed__0_value;
static const lean_closure_object l_panic___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor_spec__0___closed__1 = (const lean_object*)&l_panic___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor_spec__0___closed__1_value;
static const lean_closure_object l_panic___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor_spec__0___closed__2 = (const lean_object*)&l_panic___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor_spec__0___closed__2_value;
static const lean_closure_object l_panic___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor_spec__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor_spec__0___closed__3 = (const lean_object*)&l_panic___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor_spec__0___closed__3_value;
static const lean_closure_object l_panic___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor_spec__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor_spec__0___closed__4 = (const lean_object*)&l_panic___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor_spec__0___closed__4_value;
static const lean_closure_object l_panic___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor_spec__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor_spec__0___closed__5 = (const lean_object*)&l_panic___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor_spec__0___closed__5_value;
static const lean_closure_object l_panic___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor_spec__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor_spec__0___closed__6 = (const lean_object*)&l_panic___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor_spec__0___closed__6_value;
LEAN_EXPORT lean_object* l_panic___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor_spec__0(lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "Lean.Compiler.LCNF.ElimDeadBranches"};
static const lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor___closed__0_value;
static const lean_string_object l_Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 61, .m_capacity = 61, .m_length = 60, .m_data = "Lean.Compiler.LCNF.UnreachableBranches.Value.inductValOfCtor"};
static const lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor___closed__1_value;
static const lean_string_object l_Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor___closed__2 = (const lean_object*)&l_Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor___closed__2_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor___closed__3;
static lean_once_cell_t l_Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor___closed__4;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_merge_inductHasNumCtors(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_merge_inductHasNumCtors___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_merge_eligible___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_merge_eligible___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_merge_eligible(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_merge_eligible___boxed(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_merge_cleanup_spec__2(lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_merge_cleanup_spec__0(lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_merge_cleanup_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_all___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_merge_cleanup_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_List_all___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_merge_cleanup_spec__1___boxed(lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_merge_cleanup___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 106, .m_capacity = 106, .m_length = 105, .m_data = "_private.Lean.Compiler.LCNF.ElimDeadBranches.0.Lean.Compiler.LCNF.UnreachableBranches.Value.merge.cleanup"};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_merge_cleanup___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_merge_cleanup___closed__0_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_merge_cleanup___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_merge_cleanup___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_merge_cleanup(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_merge_cleanup___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0_spec__0_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0_spec__0(lean_object*, lean_object*);
static const lean_string_object l_List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "[]"};
static const lean_object* l_List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0___redArg___closed__0 = (const lean_object*)&l_List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0___redArg___closed__0_value;
static const lean_ctor_object l_List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0___redArg___closed__0_value)}};
static const lean_object* l_List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0___redArg___closed__1 = (const lean_object*)&l_List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0___redArg___closed__1_value;
static const lean_string_object l_List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "["};
static const lean_object* l_List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0___redArg___closed__2 = (const lean_object*)&l_List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0___redArg___closed__2_value;
static const lean_string_object l_List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* l_List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0___redArg___closed__3 = (const lean_object*)&l_List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0___redArg___closed__3_value;
static const lean_ctor_object l_List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0___redArg___closed__3_value)}};
static const lean_object* l_List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0___redArg___closed__4 = (const lean_object*)&l_List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0___redArg___closed__4_value;
static const lean_ctor_object l_List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0___redArg___closed__4_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0___redArg___closed__5 = (const lean_object*)&l_List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0___redArg___closed__5_value;
static const lean_string_object l_List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "]"};
static const lean_object* l_List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0___redArg___closed__6 = (const lean_object*)&l_List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0___redArg___closed__6_value;
static lean_once_cell_t l_List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0___redArg___closed__7;
static lean_once_cell_t l_List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0___redArg___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0___redArg___closed__8;
static const lean_ctor_object l_List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0___redArg___closed__2_value)}};
static const lean_object* l_List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0___redArg___closed__9 = (const lean_object*)&l_List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0___redArg___closed__9_value;
static const lean_ctor_object l_List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0___redArg___closed__6_value)}};
static const lean_object* l_List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0___redArg___closed__10 = (const lean_object*)&l_List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0___redArg___closed__10_value;
LEAN_EXPORT lean_object* l_List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0___redArg(lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 55, .m_capacity = 55, .m_length = 54, .m_data = "Lean.Compiler.LCNF.UnreachableBranches.Value.addChoice"};
static const lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice___closed__0_value;
static const lean_string_object l_Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "invalid addChoice "};
static const lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice___closed__1_value;
static const lean_string_object l_Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = " into "};
static const lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice___closed__2 = (const lean_object*)&l_Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice___closed__2_value;
static const lean_array_object l_Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice___closed__3 = (const lean_object*)&l_Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_merge(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_merge_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_merge_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_merge___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_elem___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_truncate_go_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_elem___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_truncate_go_spec__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_truncate_go_spec__0(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_truncate_go(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_truncate_go_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_truncate_go_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_truncate_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_truncate_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_truncate(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_truncate___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_widening(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_widening___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_any___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_containsCtor_spec__0(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_UnreachableBranches_Value_containsCtor(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_containsCtor___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_any___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_containsCtor_spec__0___boxed(lean_object*, lean_object*);
static const lean_ctor_object l_List_forIn_x27_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_getCtorArgs_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_List_forIn_x27_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_getCtorArgs_spec__0___redArg___closed__0 = (const lean_object*)&l_List_forIn_x27_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_getCtorArgs_spec__0___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_getCtorArgs_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_getCtorArgs_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_getCtorArgs(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_getCtorArgs___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_getCtorArgs_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_getCtorArgs_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_ofNat_goSmall___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Nat"};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_ofNat_goSmall___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_ofNat_goSmall___closed__0_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_ofNat_goSmall___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "zero"};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_ofNat_goSmall___closed__1 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_ofNat_goSmall___closed__1_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_ofNat_goSmall___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_ofNat_goSmall___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_ofNat_goSmall___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_ofNat_goSmall___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_ofNat_goSmall___closed__1_value),LEAN_SCALAR_PTR_LITERAL(51, 81, 163, 94, 71, 156, 90, 186)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_ofNat_goSmall___closed__2 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_ofNat_goSmall___closed__2_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_ofNat_goSmall___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_ofNat_goSmall___closed__2_value),((lean_object*)&l_Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice___closed__3_value)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_ofNat_goSmall___closed__3 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_ofNat_goSmall___closed__3_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_ofNat_goSmall___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "succ"};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_ofNat_goSmall___closed__4 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_ofNat_goSmall___closed__4_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_ofNat_goSmall___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_ofNat_goSmall___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_ofNat_goSmall___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_ofNat_goSmall___closed__5_value_aux_0),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_ofNat_goSmall___closed__4_value),LEAN_SCALAR_PTR_LITERAL(93, 165, 73, 246, 125, 40, 156, 223)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_ofNat_goSmall___closed__5 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_ofNat_goSmall___closed__5_value;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_ofNat_goSmall(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_ofNat_goSmall___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_ofNat(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_ofNat___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_ofLCNFLit(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_ofLCNFLit___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_proj(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_proj_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_proj_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_proj___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_UnreachableBranches_Value_isLiteral(lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_isLiteral_spec__0(lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_isLiteral_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_isLiteral___boxed(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_getNatConstant_spec__0(lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_getNatConstant___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 118, .m_capacity = 118, .m_length = 117, .m_data = "_private.Lean.Compiler.LCNF.ElimDeadBranches.0.Lean.Compiler.LCNF.UnreachableBranches.Value.getLiteral.getNatConstant"};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_getNatConstant___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_getNatConstant___closed__0_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_getNatConstant___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "Not a well formed Nat constant Value"};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_getNatConstant___closed__1 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_getNatConstant___closed__1_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_getNatConstant___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_getNatConstant___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_getNatConstant(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_getNatConstant___boxed(lean_object*);
static lean_once_cell_t l_panic___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go_spec__0___closed__0;
static const lean_closure_object l_panic___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go_spec__0___closed__1 = (const lean_object*)&l_panic___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go_spec__0___closed__1_value;
static const lean_closure_object l_panic___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go_spec__0___closed__2 = (const lean_object*)&l_panic___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go_spec__0___closed__2_value;
static lean_once_cell_t l_panic___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go_spec__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go_spec__0___closed__3;
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go_spec__2(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_x"};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go___closed__0_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go___closed__0_value),LEAN_SCALAR_PTR_LITERAL(181, 1, 28, 251, 11, 9, 217, 106)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go___closed__1 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go___closed__1_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 106, .m_capacity = 106, .m_length = 105, .m_data = "_private.Lean.Compiler.LCNF.ElimDeadBranches.0.Lean.Compiler.LCNF.UnreachableBranches.Value.getLiteral.go"};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go___closed__2 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go___closed__2_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go___closed__3;
static const lean_array_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go___closed__4 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go___closed__4_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go___closed__5 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go___closed__5_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go___closed__5_value)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go___closed__6 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go___closed__6_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go___closed__7;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go_spec__1(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_decLt(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_decLt___boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_findAtSorted_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_decLt___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_findAtSorted_x3f___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_findAtSorted_x3f___closed__0_value;
static const lean_closure_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_findAtSorted_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_id___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_findAtSorted_x3f___closed__1 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_findAtSorted_x3f___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_findAtSorted_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_findAtSorted_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__0_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_(lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0_spec__0___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__1_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__1_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2____boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7_spec__11___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7_spec__11___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7_spec__10___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7_spec__10___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1___redArg___lam__0, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1___redArg___closed__0 = (const lean_object*)&l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1___redArg___closed__0_value;
static const lean_array_object l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1___redArg___closed__1 = (const lean_object*)&l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1___redArg___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__2___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__2___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__2_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__2_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__2___closed__0_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__2___closed__0_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__2___closed__0_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__2_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__2_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2____boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__3___closed__0_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__3___closed__0_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__3___closed__1_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__3___closed__1_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__3_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__3_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__6_spec__9_spec__11___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__6_spec__9___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__6___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__6___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__6___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__6_spec__10___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__6_spec__10___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__4_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_(lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__0_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__1_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2____boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__2_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2____boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__3_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__3_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2____boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__3_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__3_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__4_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__5_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__5_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__5_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Compiler"};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "LCNF"};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__8_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "UnreachableBranches"};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__8_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__8_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__9_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "functionSummariesExt"};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__9_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__9_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__10_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__5_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__10_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__10_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value_aux_0),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(68, 195, 72, 11, 109, 136, 143, 118)}};
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__10_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__10_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value_aux_1),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(229, 76, 245, 57, 5, 8, 44, 184)}};
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__10_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__10_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value_aux_2),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__8_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(198, 130, 135, 69, 155, 14, 96, 131)}};
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__10_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__10_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value_aux_3),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__9_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(210, 217, 249, 17, 195, 152, 212, 89)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__10_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__10_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__11_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__11_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__11_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__12_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*4, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_SimplePersistentEnvExtension_replayOfFilter___boxed, .m_arity = 7, .m_num_fixed = 4, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value)} };
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__12_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__12_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__13_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__12_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__13_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__13_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__14_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*7 + 8, .m_other = 7, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__10_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__3_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__11_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__13_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__14_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__14_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__6(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__6_spec__9(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__6_spec__10(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__6_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__6_spec__9_spec__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7_spec__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_functionSummariesExt;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_addFunctionSummary___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_addFunctionSummary(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0_spec__0___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f___closed__0;
static lean_once_cell_t l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f___closed__1;
static lean_once_cell_t l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f___closed__2;
static lean_once_cell_t l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f___closed__3;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Compiler_LCNF_UnreachableBranches_getAssignment___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_getAssignment___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_getAssignment___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_getAssignment___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_getAssignment(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_getAssignment___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_getFunVal___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_getFunVal___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_getFunVal(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_getFunVal___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_findFunVal_x3f_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_findFunVal_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_findFunVal_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_findFunVal_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_findFunVal_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_findFunVal_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_modifyAssignment___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_modifyAssignment___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_modifyAssignment(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_modifyAssignment___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_findVarValue___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_findVarValue___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_findVarValue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_findVarValue___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_findArgValue___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_findArgValue___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_findArgValue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_findArgValue___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__1_spec__2_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__1___redArg(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__1_spec__2_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_resetVarAssignment___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_resetVarAssignment___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_resetVarAssignment___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_resetVarAssignment(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_resetVarAssignment___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_updateCurrFnSummary___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_updateCurrFnSummary___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_updateCurrFnSummary(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_updateCurrFnSummary___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__1___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__0___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__1(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsTop_spec__0___redArg(lean_object*, size_t, size_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsTop_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsTop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsTop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsTop_spec__0(lean_object*, size_t, size_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsTop_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams_spec__0___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__1___redArg(size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__7___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__6___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__2(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpFunCall(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__8(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_interpCode(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_handleFunVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_handleFunArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_handleFunArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpFunCall___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_handleFunVar___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_interpCode___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__1(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__6(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__7(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0___redArg___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__1___boxed(lean_object*, lean_object*);
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "Analyzing "};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___lam__0___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___lam__0___closed__0_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___lam__0___closed__1;
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__5___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__4(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__4___boxed(lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__3___redArg(lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2_spec__3(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static double l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2___closed__0;
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "<exception thrown while producing trace node message>"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2___closed__1 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2___closed__1_value;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2___closed__2;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static double l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__0_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static double l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__1;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "elimDeadBranches"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__2 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__2_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(253, 55, 142, 128, 91, 63, 88, 28)}};
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__3_value_aux_0),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(94, 80, 110, 205, 32, 43, 118, 213)}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__3 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__3_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__4 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__4_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__5 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__5_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__5_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__6 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__6_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__7;
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_inferStep(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_inferStep___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_addTrace___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__1___redArg___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__1___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__0___closed__0;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__0___closed__1;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_UnreachableBranches_inferMain___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Termination after "};
static const lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_inferMain___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_UnreachableBranches_inferMain___closed__0_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_UnreachableBranches_inferMain___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_inferMain___closed__1;
static const lean_string_object l_Lean_Compiler_LCNF_UnreachableBranches_inferMain___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = " steps"};
static const lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_inferMain___closed__2 = (const lean_object*)&l_Lean_Compiler_LCNF_UnreachableBranches_inferMain___closed__2_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_UnreachableBranches_inferMain___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_inferMain___closed__3;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_inferMain(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_inferMain___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__0___closed__0;
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__4___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__3_spec__4(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__3___closed__0 = (const lean_object*)&l_Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__3___closed__0_value;
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "Lean.Compiler.LCNF.Basic"};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go___closed__0_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.updateFunImp"};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go___closed__1 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go___closed__1_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go___closed__2;
static const lean_string_object l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "Threw away cases "};
static const lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__5___closed__0 = (const lean_object*)&l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__5___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__5___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = " branch "};
static const lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__5___closed__1 = (const lean_object*)&l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__5___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__4(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__3___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__4(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__1(uint8_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Prod_repr___at___00Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2_spec__2___redArg(lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2_spec__3_spec__4_spec__7(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2_spec__3_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2_spec__3(lean_object*, lean_object*);
static const lean_string_object l_Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "#["};
static const lean_object* l_Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2___closed__0 = (const lean_object*)&l_Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2___closed__0_value;
static lean_once_cell_t l_Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2___closed__1;
static lean_once_cell_t l_Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2___closed__2;
static const lean_ctor_object l_Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2___closed__0_value)}};
static const lean_object* l_Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2___closed__3 = (const lean_object*)&l_Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2___closed__3_value;
static const lean_string_object l_Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "#[]"};
static const lean_object* l_Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2___closed__4 = (const lean_object*)&l_Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2___closed__4_value;
static const lean_ctor_object l_Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2___closed__4_value)}};
static const lean_object* l_Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2___closed__5 = (const lean_object*)&l_Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2___closed__5_value;
LEAN_EXPORT lean_object* l_Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2(lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_UnreachableBranches_elimDead___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "Eliminating "};
static const lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_elimDead___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_UnreachableBranches_elimDead___closed__0_value;
static const lean_string_object l_Lean_Compiler_LCNF_UnreachableBranches_elimDead___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = " with "};
static const lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_elimDead___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_UnreachableBranches_elimDead___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_elimDead(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_elimDead___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Prod_repr___at___00Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Prod_repr___at___00Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2_spec__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__1(lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_Decl_elimDeadBranches___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "Analyzing block: "};
static const lean_object* l_Lean_Compiler_LCNF_Decl_elimDeadBranches___lam__0___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_Decl_elimDeadBranches___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_Decl_elimDeadBranches___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_Decl_elimDeadBranches___lam__0___closed__1;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Decl_elimDeadBranches___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Decl_elimDeadBranches___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__2___redArg___closed__0;
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__4___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5_spec__5___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Nat_decLt___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5_spec__5___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5_spec__5___redArg___closed__0_value;
static const lean_closure_object l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5_spec__5___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_String_decidableLT___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5_spec__5___redArg___closed__1 = (const lean_object*)&l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5_spec__5___redArg___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5___redArg___lam__0(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Compiler_LCNF_Decl_elimDeadBranches___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_Decl_elimDeadBranches___closed__0;
static lean_once_cell_t l_Lean_Compiler_LCNF_Decl_elimDeadBranches___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_Decl_elimDeadBranches___closed__1;
static const lean_array_object l_Lean_Compiler_LCNF_Decl_elimDeadBranches___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Compiler_LCNF_Decl_elimDeadBranches___closed__2 = (const lean_object*)&l_Lean_Compiler_LCNF_Decl_elimDeadBranches___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Decl_elimDeadBranches(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Decl_elimDeadBranches___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__4(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Compiler_LCNF_elimDeadBranches___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(160, 204, 232, 255, 130, 130, 66, 205)}};
static const lean_object* l_Lean_Compiler_LCNF_elimDeadBranches___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_elimDeadBranches___closed__0_value;
static const lean_closure_object l_Lean_Compiler_LCNF_elimDeadBranches___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_Decl_elimDeadBranches___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_elimDeadBranches___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_elimDeadBranches___closed__1_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_elimDeadBranches___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 8, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_elimDeadBranches___closed__0_value),((lean_object*)&l_Lean_Compiler_LCNF_elimDeadBranches___closed__1_value),LEAN_SCALAR_PTR_LITERAL(1, 1, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Compiler_LCNF_elimDeadBranches___closed__2 = (const lean_object*)&l_Lean_Compiler_LCNF_elimDeadBranches___closed__2_value;
LEAN_EXPORT const lean_object* l_Lean_Compiler_LCNF_elimDeadBranches = (const lean_object*)&l_Lean_Compiler_LCNF_elimDeadBranches___closed__2_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__5_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(72, 245, 227, 28, 172, 102, 215, 20)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(225, 25, 15, 1, 146, 18, 87, 58)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "ElimDeadBranches"};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(61, 48, 204, 64, 9, 167, 133, 249)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(200, 150, 161, 93, 149, 239, 245, 119)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__5_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(161, 115, 55, 70, 37, 185, 29, 189)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(207, 112, 73, 71, 157, 233, 191, 127)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(162, 232, 253, 11, 187, 111, 207, 156)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "initFn"};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(23, 23, 231, 170, 231, 155, 87, 99)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_@"};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(210, 213, 22, 254, 230, 125, 90, 112)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__5_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(211, 11, 80, 195, 104, 227, 74, 88)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(181, 249, 148, 177, 5, 97, 125, 57)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__17_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(96, 90, 29, 229, 248, 57, 61, 64)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__17_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__17_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__18_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__17_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(40, 188, 228, 238, 115, 92, 75, 9)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__18_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__18_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__20_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "_hygCtx"};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__20_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__20_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "_hyg"};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_ctorIdx___impl(lean_object* v_x_1_){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_obj_tag_nat(v_x_1_);
return v___x_2_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_ctorIdx___impl___boxed(lean_object* v_x_3_){
_start:
{
lean_object* v_res_4_; 
v_res_4_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_ctorIdx___impl(v_x_3_);
lean_dec(v_x_3_);
return v_res_4_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_ctorElim___redArg(lean_object* v_t_5_, lean_object* v_k_6_){
_start:
{
switch(lean_obj_tag(v_t_5_))
{
case 2:
{
lean_object* v_i_7_; lean_object* v_vs_8_; lean_object* v___x_9_; 
v_i_7_ = lean_ctor_get(v_t_5_, 0);
lean_inc(v_i_7_);
v_vs_8_ = lean_ctor_get(v_t_5_, 1);
lean_inc_ref(v_vs_8_);
lean_dec_ref_known(v_t_5_, 2);
v___x_9_ = lean_apply_2(v_k_6_, v_i_7_, v_vs_8_);
return v___x_9_;
}
case 3:
{
lean_object* v_vs_10_; lean_object* v___x_11_; 
v_vs_10_ = lean_ctor_get(v_t_5_, 0);
lean_inc(v_vs_10_);
lean_dec_ref_known(v_t_5_, 1);
v___x_11_ = lean_apply_1(v_k_6_, v_vs_10_);
return v___x_11_;
}
default: 
{
lean_dec(v_t_5_);
return v_k_6_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_ctorElim(lean_object* v_motive__1_12_, lean_object* v_ctorIdx_13_, lean_object* v_t_14_, lean_object* v_h_15_, lean_object* v_k_16_){
_start:
{
lean_object* v___x_17_; 
v___x_17_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_ctorElim___redArg(v_t_14_, v_k_16_);
return v___x_17_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_ctorElim___boxed(lean_object* v_motive__1_18_, lean_object* v_ctorIdx_19_, lean_object* v_t_20_, lean_object* v_h_21_, lean_object* v_k_22_){
_start:
{
lean_object* v_res_23_; 
v_res_23_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_ctorElim(v_motive__1_18_, v_ctorIdx_19_, v_t_20_, v_h_21_, v_k_22_);
lean_dec(v_ctorIdx_19_);
return v_res_23_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_bot_elim___redArg(lean_object* v_t_24_, lean_object* v_bot_25_){
_start:
{
lean_object* v___x_26_; 
v___x_26_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_ctorElim___redArg(v_t_24_, v_bot_25_);
return v___x_26_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_bot_elim(lean_object* v_motive__1_27_, lean_object* v_t_28_, lean_object* v_h_29_, lean_object* v_bot_30_){
_start:
{
lean_object* v___x_31_; 
v___x_31_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_ctorElim___redArg(v_t_28_, v_bot_30_);
return v___x_31_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_top_elim___redArg(lean_object* v_t_32_, lean_object* v_top_33_){
_start:
{
lean_object* v___x_34_; 
v___x_34_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_ctorElim___redArg(v_t_32_, v_top_33_);
return v___x_34_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_top_elim(lean_object* v_motive__1_35_, lean_object* v_t_36_, lean_object* v_h_37_, lean_object* v_top_38_){
_start:
{
lean_object* v___x_39_; 
v___x_39_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_ctorElim___redArg(v_t_36_, v_top_38_);
return v___x_39_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_ctor_elim___redArg(lean_object* v_t_40_, lean_object* v_ctor_41_){
_start:
{
lean_object* v___x_42_; 
v___x_42_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_ctorElim___redArg(v_t_40_, v_ctor_41_);
return v___x_42_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_ctor_elim(lean_object* v_motive__1_43_, lean_object* v_t_44_, lean_object* v_h_45_, lean_object* v_ctor_46_){
_start:
{
lean_object* v___x_47_; 
v___x_47_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_ctorElim___redArg(v_t_44_, v_ctor_46_);
return v___x_47_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_choice_elim___redArg(lean_object* v_t_48_, lean_object* v_choice_49_){
_start:
{
lean_object* v___x_50_; 
v___x_50_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_ctorElim___redArg(v_t_48_, v_choice_49_);
return v___x_50_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_choice_elim(lean_object* v_motive__1_51_, lean_object* v_t_52_, lean_object* v_h_53_, lean_object* v_choice_54_){
_start:
{
lean_object* v___x_55_; 
v___x_55_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_ctorElim___redArg(v_t_52_, v_choice_54_);
return v___x_55_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_UnreachableBranches_instInhabitedValue_default(void){
_start:
{
lean_object* v___x_56_; 
v___x_56_ = lean_box(0);
return v___x_56_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_UnreachableBranches_instInhabitedValue(void){
_start:
{
lean_object* v___x_57_; 
v___x_57_ = lean_box(0);
return v___x_57_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_UnreachableBranches_Value_maxValueDepth(void){
_start:
{
lean_object* v___x_58_; 
v___x_58_ = lean_unsigned_to_nat(8u);
return v___x_58_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_beq_spec__2___redArg(lean_object* v_xs_59_, lean_object* v_ys_60_, lean_object* v_x_61_){
_start:
{
lean_object* v_zero_62_; uint8_t v_isZero_63_; 
v_zero_62_ = lean_unsigned_to_nat(0u);
v_isZero_63_ = lean_nat_dec_eq(v_x_61_, v_zero_62_);
if (v_isZero_63_ == 1)
{
lean_dec(v_x_61_);
return v_isZero_63_;
}
else
{
lean_object* v_one_64_; lean_object* v_n_65_; lean_object* v___x_66_; lean_object* v___x_67_; uint8_t v___x_68_; 
v_one_64_ = lean_unsigned_to_nat(1u);
v_n_65_ = lean_nat_sub(v_x_61_, v_one_64_);
lean_dec(v_x_61_);
v___x_66_ = lean_array_fget_borrowed(v_xs_59_, v_n_65_);
v___x_67_ = lean_array_fget_borrowed(v_ys_60_, v_n_65_);
v___x_68_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_beq(v___x_66_, v___x_67_);
if (v___x_68_ == 0)
{
lean_dec(v_n_65_);
return v___x_68_;
}
else
{
v_x_61_ = v_n_65_;
goto _start;
}
}
}
}
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_UnreachableBranches_Value_beq(lean_object* v_x_70_, lean_object* v_x_71_){
_start:
{
switch(lean_obj_tag(v_x_70_))
{
case 0:
{
if (lean_obj_tag(v_x_71_) == 0)
{
uint8_t v___x_72_; 
v___x_72_ = 1;
return v___x_72_;
}
else
{
uint8_t v___x_73_; 
v___x_73_ = 0;
return v___x_73_;
}
}
case 1:
{
if (lean_obj_tag(v_x_71_) == 1)
{
uint8_t v___x_74_; 
v___x_74_ = 1;
return v___x_74_;
}
else
{
uint8_t v___x_75_; 
v___x_75_ = 0;
return v___x_75_;
}
}
case 2:
{
if (lean_obj_tag(v_x_71_) == 2)
{
lean_object* v_i_76_; lean_object* v_vs_77_; lean_object* v_i_78_; lean_object* v_vs_79_; uint8_t v___x_80_; 
v_i_76_ = lean_ctor_get(v_x_70_, 0);
v_vs_77_ = lean_ctor_get(v_x_70_, 1);
v_i_78_ = lean_ctor_get(v_x_71_, 0);
v_vs_79_ = lean_ctor_get(v_x_71_, 1);
v___x_80_ = lean_name_eq(v_i_76_, v_i_78_);
if (v___x_80_ == 0)
{
return v___x_80_;
}
else
{
lean_object* v___x_81_; lean_object* v___x_82_; uint8_t v___x_83_; 
v___x_81_ = lean_array_get_size(v_vs_77_);
v___x_82_ = lean_array_get_size(v_vs_79_);
v___x_83_ = lean_nat_dec_eq(v___x_81_, v___x_82_);
if (v___x_83_ == 0)
{
return v___x_83_;
}
else
{
uint8_t v___x_84_; 
v___x_84_ = l_Array_isEqvAux___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_beq_spec__2___redArg(v_vs_77_, v_vs_79_, v___x_81_);
return v___x_84_;
}
}
}
else
{
uint8_t v___x_85_; 
v___x_85_ = 0;
return v___x_85_;
}
}
default: 
{
if (lean_obj_tag(v_x_71_) == 3)
{
lean_object* v_vs_86_; lean_object* v_vs_87_; uint8_t v___x_88_; 
v_vs_86_ = lean_ctor_get(v_x_70_, 0);
v_vs_87_ = lean_ctor_get(v_x_71_, 0);
v___x_88_ = l_List_all___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_beq_spec__1(v_vs_87_, v_vs_86_);
if (v___x_88_ == 0)
{
return v___x_88_;
}
else
{
uint8_t v___x_89_; 
v___x_89_ = l_List_all___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_beq_spec__1(v_vs_86_, v_vs_87_);
return v___x_89_;
}
}
else
{
uint8_t v___x_90_; 
v___x_90_ = 0;
return v___x_90_;
}
}
}
}
}
LEAN_EXPORT uint8_t l_List_any___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_beq_spec__0(lean_object* v_a_91_, lean_object* v_x_92_){
_start:
{
if (lean_obj_tag(v_x_92_) == 0)
{
uint8_t v___x_93_; 
v___x_93_ = 0;
return v___x_93_;
}
else
{
lean_object* v_head_94_; lean_object* v_tail_95_; uint8_t v___x_96_; 
v_head_94_ = lean_ctor_get(v_x_92_, 0);
v_tail_95_ = lean_ctor_get(v_x_92_, 1);
v___x_96_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_beq(v_a_91_, v_head_94_);
if (v___x_96_ == 0)
{
v_x_92_ = v_tail_95_;
goto _start;
}
else
{
return v___x_96_;
}
}
}
}
LEAN_EXPORT uint8_t l_List_all___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_beq_spec__1(lean_object* v_bs_98_, lean_object* v_x_99_){
_start:
{
if (lean_obj_tag(v_x_99_) == 0)
{
uint8_t v___x_100_; 
v___x_100_ = 1;
return v___x_100_;
}
else
{
lean_object* v_head_101_; lean_object* v_tail_102_; uint8_t v___x_103_; 
v_head_101_ = lean_ctor_get(v_x_99_, 0);
v_tail_102_ = lean_ctor_get(v_x_99_, 1);
v___x_103_ = l_List_any___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_beq_spec__0(v_head_101_, v_bs_98_);
if (v___x_103_ == 0)
{
return v___x_103_;
}
else
{
v_x_99_ = v_tail_102_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_List_all___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_beq_spec__1___boxed(lean_object* v_bs_105_, lean_object* v_x_106_){
_start:
{
uint8_t v_res_107_; lean_object* v_r_108_; 
v_res_107_ = l_List_all___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_beq_spec__1(v_bs_105_, v_x_106_);
lean_dec(v_x_106_);
lean_dec(v_bs_105_);
v_r_108_ = lean_box(v_res_107_);
return v_r_108_;
}
}
LEAN_EXPORT lean_object* l_List_any___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_beq_spec__0___boxed(lean_object* v_a_109_, lean_object* v_x_110_){
_start:
{
uint8_t v_res_111_; lean_object* v_r_112_; 
v_res_111_ = l_List_any___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_beq_spec__0(v_a_109_, v_x_110_);
lean_dec(v_x_110_);
lean_dec(v_a_109_);
v_r_112_ = lean_box(v_res_111_);
return v_r_112_;
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_beq_spec__2___redArg___boxed(lean_object* v_xs_113_, lean_object* v_ys_114_, lean_object* v_x_115_){
_start:
{
uint8_t v_res_116_; lean_object* v_r_117_; 
v_res_116_ = l_Array_isEqvAux___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_beq_spec__2___redArg(v_xs_113_, v_ys_114_, v_x_115_);
lean_dec_ref(v_ys_114_);
lean_dec_ref(v_xs_113_);
v_r_117_ = lean_box(v_res_116_);
return v_r_117_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_beq___boxed(lean_object* v_x_118_, lean_object* v_x_119_){
_start:
{
uint8_t v_res_120_; lean_object* v_r_121_; 
v_res_120_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_beq(v_x_118_, v_x_119_);
lean_dec(v_x_119_);
lean_dec(v_x_118_);
v_r_121_ = lean_box(v_res_120_);
return v_r_121_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_beq_spec__2(lean_object* v_xs_122_, lean_object* v_ys_123_, lean_object* v_hsz_124_, lean_object* v_x_125_, lean_object* v_x_126_){
_start:
{
uint8_t v___x_127_; 
v___x_127_ = l_Array_isEqvAux___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_beq_spec__2___redArg(v_xs_122_, v_ys_123_, v_x_125_);
return v___x_127_;
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_beq_spec__2___boxed(lean_object* v_xs_128_, lean_object* v_ys_129_, lean_object* v_hsz_130_, lean_object* v_x_131_, lean_object* v_x_132_){
_start:
{
uint8_t v_res_133_; lean_object* v_r_134_; 
v_res_133_ = l_Array_isEqvAux___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_beq_spec__2(v_xs_128_, v_ys_129_, v_hsz_130_, v_x_131_, v_x_132_);
lean_dec_ref(v_ys_129_);
lean_dec_ref(v_xs_128_);
v_r_134_ = lean_box(v_res_133_);
return v_r_134_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat_spec__1(lean_object* v_a_137_){
_start:
{
lean_object* v___x_138_; 
v___x_138_ = lean_nat_to_int(v_a_137_);
return v___x_138_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat_spec__3_spec__3(lean_object* v_x_139_, lean_object* v_x_140_, lean_object* v_x_141_){
_start:
{
if (lean_obj_tag(v_x_141_) == 0)
{
lean_dec(v_x_139_);
return v_x_140_;
}
else
{
lean_object* v_head_142_; lean_object* v_tail_143_; lean_object* v___x_145_; uint8_t v_isShared_146_; uint8_t v_isSharedCheck_152_; 
v_head_142_ = lean_ctor_get(v_x_141_, 0);
v_tail_143_ = lean_ctor_get(v_x_141_, 1);
v_isSharedCheck_152_ = !lean_is_exclusive(v_x_141_);
if (v_isSharedCheck_152_ == 0)
{
v___x_145_ = v_x_141_;
v_isShared_146_ = v_isSharedCheck_152_;
goto v_resetjp_144_;
}
else
{
lean_inc(v_tail_143_);
lean_inc(v_head_142_);
lean_dec(v_x_141_);
v___x_145_ = lean_box(0);
v_isShared_146_ = v_isSharedCheck_152_;
goto v_resetjp_144_;
}
v_resetjp_144_:
{
lean_object* v___x_148_; 
lean_inc(v_x_139_);
if (v_isShared_146_ == 0)
{
lean_ctor_set_tag(v___x_145_, 5);
lean_ctor_set(v___x_145_, 1, v_x_139_);
lean_ctor_set(v___x_145_, 0, v_x_140_);
v___x_148_ = v___x_145_;
goto v_reusejp_147_;
}
else
{
lean_object* v_reuseFailAlloc_151_; 
v_reuseFailAlloc_151_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_151_, 0, v_x_140_);
lean_ctor_set(v_reuseFailAlloc_151_, 1, v_x_139_);
v___x_148_ = v_reuseFailAlloc_151_;
goto v_reusejp_147_;
}
v_reusejp_147_:
{
lean_object* v___x_149_; 
v___x_149_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_149_, 0, v___x_148_);
lean_ctor_set(v___x_149_, 1, v_head_142_);
v_x_140_ = v___x_149_;
v_x_141_ = v_tail_143_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat_spec__3(lean_object* v_x_153_, lean_object* v_x_154_){
_start:
{
if (lean_obj_tag(v_x_153_) == 0)
{
lean_object* v___x_155_; 
lean_dec(v_x_154_);
v___x_155_ = lean_box(0);
return v___x_155_;
}
else
{
lean_object* v_tail_156_; 
v_tail_156_ = lean_ctor_get(v_x_153_, 1);
if (lean_obj_tag(v_tail_156_) == 0)
{
lean_object* v_head_157_; 
lean_dec(v_x_154_);
v_head_157_ = lean_ctor_get(v_x_153_, 0);
lean_inc(v_head_157_);
lean_dec_ref_known(v_x_153_, 2);
return v_head_157_;
}
else
{
lean_object* v_head_158_; lean_object* v___x_159_; 
lean_inc_ref(v_tail_156_);
v_head_158_ = lean_ctor_get(v_x_153_, 0);
lean_inc(v_head_158_);
lean_dec_ref_known(v_x_153_, 2);
v___x_159_ = l_List_foldl___at___00Std_Format_joinSep___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat_spec__3_spec__3(v_x_154_, v_head_158_, v_tail_156_);
return v___x_159_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat_spec__0(lean_object* v_a_169_, lean_object* v_a_170_){
_start:
{
if (lean_obj_tag(v_a_169_) == 0)
{
lean_object* v___x_171_; 
v___x_171_ = l_List_reverse___redArg(v_a_170_);
return v___x_171_;
}
else
{
lean_object* v_head_172_; lean_object* v_tail_173_; lean_object* v___x_175_; uint8_t v_isShared_176_; uint8_t v_isSharedCheck_184_; 
v_head_172_ = lean_ctor_get(v_a_169_, 0);
v_tail_173_ = lean_ctor_get(v_a_169_, 1);
v_isSharedCheck_184_ = !lean_is_exclusive(v_a_169_);
if (v_isSharedCheck_184_ == 0)
{
v___x_175_ = v_a_169_;
v_isShared_176_ = v_isSharedCheck_184_;
goto v_resetjp_174_;
}
else
{
lean_inc(v_tail_173_);
lean_inc(v_head_172_);
lean_dec(v_a_169_);
v___x_175_ = lean_box(0);
v_isShared_176_ = v_isSharedCheck_184_;
goto v_resetjp_174_;
}
v_resetjp_174_:
{
lean_object* v___x_177_; lean_object* v___x_178_; lean_object* v___x_179_; lean_object* v___x_181_; 
v___x_177_ = ((lean_object*)(l_List_mapTR_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat_spec__0___closed__1));
v___x_178_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat(v_head_172_);
v___x_179_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_179_, 0, v___x_177_);
lean_ctor_set(v___x_179_, 1, v___x_178_);
if (v_isShared_176_ == 0)
{
lean_ctor_set(v___x_175_, 1, v_a_170_);
lean_ctor_set(v___x_175_, 0, v___x_179_);
v___x_181_ = v___x_175_;
goto v_reusejp_180_;
}
else
{
lean_object* v_reuseFailAlloc_183_; 
v_reuseFailAlloc_183_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_183_, 0, v___x_179_);
lean_ctor_set(v_reuseFailAlloc_183_, 1, v_a_170_);
v___x_181_ = v_reuseFailAlloc_183_;
goto v_reusejp_180_;
}
v_reusejp_180_:
{
v_a_169_ = v_tail_173_;
v_a_170_ = v___x_181_;
goto _start;
}
}
}
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__6(void){
_start:
{
lean_object* v___x_186_; lean_object* v___x_187_; 
v___x_186_ = ((lean_object*)(l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__4));
v___x_187_ = lean_string_length(v___x_186_);
return v___x_187_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__7(void){
_start:
{
lean_object* v___x_188_; lean_object* v___x_189_; 
v___x_188_ = lean_obj_once(&l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__6, &l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__6_once, _init_l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__6);
v___x_189_ = lean_nat_to_int(v___x_188_);
return v___x_189_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat(lean_object* v_x_198_){
_start:
{
switch(lean_obj_tag(v_x_198_))
{
case 0:
{
lean_object* v___x_199_; 
v___x_199_ = ((lean_object*)(l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__1));
return v___x_199_;
}
case 1:
{
lean_object* v___x_200_; 
v___x_200_ = ((lean_object*)(l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__3));
return v___x_200_;
}
case 2:
{
lean_object* v_i_201_; lean_object* v_vs_202_; lean_object* v___x_204_; uint8_t v_isShared_205_; uint8_t v_isSharedCheck_229_; 
v_i_201_ = lean_ctor_get(v_x_198_, 0);
v_vs_202_ = lean_ctor_get(v_x_198_, 1);
v_isSharedCheck_229_ = !lean_is_exclusive(v_x_198_);
if (v_isSharedCheck_229_ == 0)
{
v___x_204_ = v_x_198_;
v_isShared_205_ = v_isSharedCheck_229_;
goto v_resetjp_203_;
}
else
{
lean_inc(v_vs_202_);
lean_inc(v_i_201_);
lean_dec(v_x_198_);
v___x_204_ = lean_box(0);
v_isShared_205_ = v_isSharedCheck_229_;
goto v_resetjp_203_;
}
v_resetjp_203_:
{
lean_object* v___x_206_; lean_object* v___x_207_; uint8_t v___x_208_; 
v___x_206_ = lean_array_get_size(v_vs_202_);
v___x_207_ = lean_unsigned_to_nat(0u);
v___x_208_ = lean_nat_dec_eq(v___x_206_, v___x_207_);
if (v___x_208_ == 0)
{
uint8_t v___x_209_; lean_object* v___x_210_; lean_object* v___x_211_; lean_object* v___x_212_; lean_object* v___x_213_; lean_object* v___x_214_; lean_object* v___x_215_; lean_object* v___x_217_; 
v___x_209_ = 1;
v___x_210_ = l_Lean_Name_toString(v_i_201_, v___x_209_);
v___x_211_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_211_, 0, v___x_210_);
v___x_212_ = lean_array_to_list(v_vs_202_);
v___x_213_ = lean_box(0);
v___x_214_ = l_List_mapTR_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat_spec__0(v___x_212_, v___x_213_);
v___x_215_ = l_Std_Format_join(v___x_214_);
if (v_isShared_205_ == 0)
{
lean_ctor_set_tag(v___x_204_, 5);
lean_ctor_set(v___x_204_, 1, v___x_215_);
lean_ctor_set(v___x_204_, 0, v___x_211_);
v___x_217_ = v___x_204_;
goto v_reusejp_216_;
}
else
{
lean_object* v_reuseFailAlloc_226_; 
v_reuseFailAlloc_226_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_226_, 0, v___x_211_);
lean_ctor_set(v_reuseFailAlloc_226_, 1, v___x_215_);
v___x_217_ = v_reuseFailAlloc_226_;
goto v_reusejp_216_;
}
v_reusejp_216_:
{
lean_object* v___x_218_; lean_object* v___x_219_; lean_object* v___x_220_; lean_object* v___x_221_; lean_object* v___x_222_; lean_object* v___x_223_; uint8_t v___x_224_; lean_object* v___x_225_; 
v___x_218_ = lean_obj_once(&l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__7, &l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__7_once, _init_l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__7);
v___x_219_ = ((lean_object*)(l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__8));
v___x_220_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_220_, 0, v___x_219_);
lean_ctor_set(v___x_220_, 1, v___x_217_);
v___x_221_ = ((lean_object*)(l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__9));
v___x_222_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_222_, 0, v___x_220_);
lean_ctor_set(v___x_222_, 1, v___x_221_);
v___x_223_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_223_, 0, v___x_218_);
lean_ctor_set(v___x_223_, 1, v___x_222_);
v___x_224_ = 0;
v___x_225_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_225_, 0, v___x_223_);
lean_ctor_set_uint8(v___x_225_, sizeof(void*)*1, v___x_224_);
return v___x_225_;
}
}
else
{
lean_object* v___x_227_; lean_object* v___x_228_; 
lean_del_object(v___x_204_);
lean_dec_ref(v_vs_202_);
v___x_227_ = l_Lean_Name_toString(v_i_201_, v___x_208_);
v___x_228_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_228_, 0, v___x_227_);
return v___x_228_;
}
}
}
default: 
{
lean_object* v_vs_230_; lean_object* v___x_231_; lean_object* v___x_232_; lean_object* v___x_233_; lean_object* v___x_234_; lean_object* v___x_235_; lean_object* v___x_236_; lean_object* v___x_237_; lean_object* v___x_238_; lean_object* v___x_239_; lean_object* v___x_240_; uint8_t v___x_241_; lean_object* v___x_242_; 
v_vs_230_ = lean_ctor_get(v_x_198_, 0);
lean_inc(v_vs_230_);
lean_dec_ref_known(v_x_198_, 1);
v___x_231_ = lean_box(0);
v___x_232_ = l_List_mapTR_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat_spec__2(v_vs_230_, v___x_231_);
v___x_233_ = ((lean_object*)(l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__11));
v___x_234_ = l_Std_Format_joinSep___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat_spec__3(v___x_232_, v___x_233_);
v___x_235_ = lean_obj_once(&l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__7, &l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__7_once, _init_l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__7);
v___x_236_ = ((lean_object*)(l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__8));
v___x_237_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_237_, 0, v___x_236_);
lean_ctor_set(v___x_237_, 1, v___x_234_);
v___x_238_ = ((lean_object*)(l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__9));
v___x_239_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_239_, 0, v___x_237_);
lean_ctor_set(v___x_239_, 1, v___x_238_);
v___x_240_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_240_, 0, v___x_235_);
lean_ctor_set(v___x_240_, 1, v___x_239_);
v___x_241_ = 0;
v___x_242_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_242_, 0, v___x_240_);
lean_ctor_set_uint8(v___x_242_, sizeof(void*)*1, v___x_241_);
return v___x_242_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat_spec__2(lean_object* v_a_243_, lean_object* v_a_244_){
_start:
{
if (lean_obj_tag(v_a_243_) == 0)
{
lean_object* v___x_245_; 
v___x_245_ = l_List_reverse___redArg(v_a_244_);
return v___x_245_;
}
else
{
lean_object* v_head_246_; lean_object* v_tail_247_; lean_object* v___x_249_; uint8_t v_isShared_250_; uint8_t v_isSharedCheck_256_; 
v_head_246_ = lean_ctor_get(v_a_243_, 0);
v_tail_247_ = lean_ctor_get(v_a_243_, 1);
v_isSharedCheck_256_ = !lean_is_exclusive(v_a_243_);
if (v_isSharedCheck_256_ == 0)
{
v___x_249_ = v_a_243_;
v_isShared_250_ = v_isSharedCheck_256_;
goto v_resetjp_248_;
}
else
{
lean_inc(v_tail_247_);
lean_inc(v_head_246_);
lean_dec(v_a_243_);
v___x_249_ = lean_box(0);
v_isShared_250_ = v_isSharedCheck_256_;
goto v_resetjp_248_;
}
v_resetjp_248_:
{
lean_object* v___x_251_; lean_object* v___x_253_; 
v___x_251_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat(v_head_246_);
if (v_isShared_250_ == 0)
{
lean_ctor_set(v___x_249_, 1, v_a_244_);
lean_ctor_set(v___x_249_, 0, v___x_251_);
v___x_253_ = v___x_249_;
goto v_reusejp_252_;
}
else
{
lean_object* v_reuseFailAlloc_255_; 
v_reuseFailAlloc_255_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_255_, 0, v___x_251_);
lean_ctor_set(v_reuseFailAlloc_255_, 1, v_a_244_);
v___x_253_ = v_reuseFailAlloc_255_;
goto v_reusejp_252_;
}
v_reusejp_252_:
{
v_a_243_ = v_tail_247_;
v_a_244_ = v___x_253_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_instRepr___lam__0(lean_object* v_v_257_, lean_object* v_x_258_){
_start:
{
lean_object* v___x_259_; 
v___x_259_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat(v_v_257_);
return v___x_259_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_instRepr___lam__0___boxed(lean_object* v_v_260_, lean_object* v_x_261_){
_start:
{
lean_object* v_res_262_; 
v_res_262_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_instRepr___lam__0(v_v_260_, v_x_261_);
lean_dec(v_x_261_);
return v_res_262_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor_spec__0(lean_object* v_msg_272_){
_start:
{
lean_object* v___f_273_; lean_object* v___f_274_; lean_object* v___f_275_; lean_object* v___f_276_; lean_object* v___f_277_; lean_object* v___f_278_; lean_object* v___f_279_; lean_object* v___x_280_; lean_object* v___x_281_; lean_object* v___x_282_; lean_object* v___x_283_; lean_object* v___x_284_; lean_object* v___x_285_; 
v___f_273_ = ((lean_object*)(l_panic___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor_spec__0___closed__0));
v___f_274_ = ((lean_object*)(l_panic___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor_spec__0___closed__1));
v___f_275_ = ((lean_object*)(l_panic___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor_spec__0___closed__2));
v___f_276_ = ((lean_object*)(l_panic___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor_spec__0___closed__3));
v___f_277_ = ((lean_object*)(l_panic___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor_spec__0___closed__4));
v___f_278_ = ((lean_object*)(l_panic___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor_spec__0___closed__5));
v___f_279_ = ((lean_object*)(l_panic___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor_spec__0___closed__6));
v___x_280_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_280_, 0, v___f_273_);
lean_ctor_set(v___x_280_, 1, v___f_274_);
v___x_281_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_281_, 0, v___x_280_);
lean_ctor_set(v___x_281_, 1, v___f_275_);
lean_ctor_set(v___x_281_, 2, v___f_276_);
lean_ctor_set(v___x_281_, 3, v___f_277_);
lean_ctor_set(v___x_281_, 4, v___f_278_);
v___x_282_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_282_, 0, v___x_281_);
lean_ctor_set(v___x_282_, 1, v___f_279_);
v___x_283_ = l_Lean_instInhabitedInductiveVal_default;
v___x_284_ = l_instInhabitedOfMonad___redArg(v___x_282_, v___x_283_);
v___x_285_ = lean_panic_fn_borrowed(v___x_284_, v_msg_272_);
lean_dec(v___x_284_);
return v___x_285_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor___closed__3(void){
_start:
{
lean_object* v___x_289_; lean_object* v___x_290_; lean_object* v___x_291_; lean_object* v___x_292_; lean_object* v___x_293_; lean_object* v___x_294_; 
v___x_289_ = ((lean_object*)(l_Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor___closed__2));
v___x_290_ = lean_unsigned_to_nat(51u);
v___x_291_ = lean_unsigned_to_nat(72u);
v___x_292_ = ((lean_object*)(l_Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor___closed__1));
v___x_293_ = ((lean_object*)(l_Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor___closed__0));
v___x_294_ = l_mkPanicMessageWithDecl(v___x_293_, v___x_292_, v___x_291_, v___x_290_, v___x_289_);
return v___x_294_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor___closed__4(void){
_start:
{
lean_object* v___x_295_; lean_object* v___x_296_; lean_object* v___x_297_; lean_object* v___x_298_; lean_object* v___x_299_; lean_object* v___x_300_; 
v___x_295_ = ((lean_object*)(l_Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor___closed__2));
v___x_296_ = lean_unsigned_to_nat(56u);
v___x_297_ = lean_unsigned_to_nat(73u);
v___x_298_ = ((lean_object*)(l_Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor___closed__1));
v___x_299_ = ((lean_object*)(l_Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor___closed__0));
v___x_300_ = l_mkPanicMessageWithDecl(v___x_299_, v___x_298_, v___x_297_, v___x_296_, v___x_295_);
return v___x_300_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor(lean_object* v_ctorName_301_, lean_object* v_env_302_){
_start:
{
uint8_t v___x_309_; lean_object* v___x_310_; 
v___x_309_ = 0;
v___x_310_ = l_Lean_Environment_find_x3f(v_env_302_, v_ctorName_301_, v___x_309_);
if (lean_obj_tag(v___x_310_) == 1)
{
lean_object* v_val_311_; 
v_val_311_ = lean_ctor_get(v___x_310_, 0);
lean_inc(v_val_311_);
lean_dec_ref_known(v___x_310_, 1);
if (lean_obj_tag(v_val_311_) == 6)
{
lean_object* v_val_312_; lean_object* v_induct_313_; lean_object* v___x_314_; 
v_val_312_ = lean_ctor_get(v_val_311_, 0);
lean_inc_ref(v_val_312_);
lean_dec_ref_known(v_val_311_, 1);
v_induct_313_ = lean_ctor_get(v_val_312_, 1);
lean_inc(v_induct_313_);
lean_dec_ref(v_val_312_);
v___x_314_ = l_Lean_Environment_find_x3f(v_env_302_, v_induct_313_, v___x_309_);
lean_dec(v_induct_313_);
if (lean_obj_tag(v___x_314_) == 1)
{
lean_object* v_val_315_; 
v_val_315_ = lean_ctor_get(v___x_314_, 0);
lean_inc(v_val_315_);
lean_dec_ref_known(v___x_314_, 1);
if (lean_obj_tag(v_val_315_) == 5)
{
lean_object* v_val_316_; 
v_val_316_ = lean_ctor_get(v_val_315_, 0);
lean_inc_ref(v_val_316_);
lean_dec_ref_known(v_val_315_, 1);
return v_val_316_;
}
else
{
lean_dec(v_val_315_);
goto v___jp_306_;
}
}
else
{
lean_dec(v___x_314_);
goto v___jp_306_;
}
}
else
{
lean_dec(v_val_311_);
goto v___jp_303_;
}
}
else
{
lean_dec(v___x_310_);
goto v___jp_303_;
}
v___jp_303_:
{
lean_object* v___x_304_; lean_object* v___x_305_; 
v___x_304_ = lean_obj_once(&l_Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor___closed__3, &l_Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor___closed__3_once, _init_l_Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor___closed__3);
v___x_305_ = l_panic___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor_spec__0(v___x_304_);
return v___x_305_;
}
v___jp_306_:
{
lean_object* v___x_307_; lean_object* v___x_308_; 
v___x_307_ = lean_obj_once(&l_Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor___closed__4, &l_Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor___closed__4_once, _init_l_Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor___closed__4);
v___x_308_ = l_panic___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor_spec__0(v___x_307_);
return v___x_308_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor___boxed(lean_object* v_ctorName_317_, lean_object* v_env_318_){
_start:
{
lean_object* v_res_319_; 
v_res_319_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor(v_ctorName_317_, v_env_318_);
lean_dec_ref(v_env_318_);
lean_dec(v_ctorName_317_);
return v_res_319_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_merge_inductHasNumCtors(lean_object* v_ctorName_320_, lean_object* v_env_321_, lean_object* v_n_322_){
_start:
{
lean_object* v_induct_323_; lean_object* v___x_324_; uint8_t v___x_325_; 
v_induct_323_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor(v_ctorName_320_, v_env_321_);
v___x_324_ = l_Lean_InductiveVal_numCtors(v_induct_323_);
lean_dec_ref(v_induct_323_);
v___x_325_ = lean_nat_dec_eq(v_n_322_, v___x_324_);
lean_dec(v___x_324_);
return v___x_325_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_merge_inductHasNumCtors___boxed(lean_object* v_ctorName_326_, lean_object* v_env_327_, lean_object* v_n_328_){
_start:
{
uint8_t v_res_329_; lean_object* v_r_330_; 
v_res_329_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_merge_inductHasNumCtors(v_ctorName_326_, v_env_327_, v_n_328_);
lean_dec(v_n_328_);
lean_dec_ref(v_env_327_);
lean_dec(v_ctorName_326_);
v_r_330_ = lean_box(v_res_329_);
return v_r_330_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_merge_eligible___lam__0(uint8_t v___x_331_, lean_object* v_v_332_){
_start:
{
lean_object* v___x_333_; uint8_t v___x_334_; 
v___x_333_ = lean_box(1);
v___x_334_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_beq(v_v_332_, v___x_333_);
if (v___x_334_ == 0)
{
return v___x_331_;
}
else
{
uint8_t v___x_335_; 
v___x_335_ = 0;
return v___x_335_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_merge_eligible___lam__0___boxed(lean_object* v___x_336_, lean_object* v_v_337_){
_start:
{
uint8_t v___x_150__boxed_338_; uint8_t v_res_339_; lean_object* v_r_340_; 
v___x_150__boxed_338_ = lean_unbox(v___x_336_);
v_res_339_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_merge_eligible___lam__0(v___x_150__boxed_338_, v_v_337_);
lean_dec(v_v_337_);
v_r_340_ = lean_box(v_res_339_);
return v_r_340_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_merge_eligible(lean_object* v_value_341_){
_start:
{
if (lean_obj_tag(v_value_341_) == 2)
{
lean_object* v_vs_342_; lean_object* v___x_344_; uint8_t v_isShared_345_; uint8_t v_isSharedCheck_369_; 
v_vs_342_ = lean_ctor_get(v_value_341_, 1);
v_isSharedCheck_369_ = !lean_is_exclusive(v_value_341_);
if (v_isSharedCheck_369_ == 0)
{
lean_object* v_unused_370_; 
v_unused_370_ = lean_ctor_get(v_value_341_, 0);
lean_dec(v_unused_370_);
v___x_344_ = v_value_341_;
v_isShared_345_ = v_isSharedCheck_369_;
goto v_resetjp_343_;
}
else
{
lean_inc(v_vs_342_);
lean_dec(v_value_341_);
v___x_344_ = lean_box(0);
v_isShared_345_ = v_isSharedCheck_369_;
goto v_resetjp_343_;
}
v_resetjp_343_:
{
lean_object* v___x_346_; lean_object* v___x_347_; lean_object* v___f_348_; lean_object* v___f_349_; lean_object* v___f_350_; lean_object* v___f_351_; lean_object* v___f_352_; lean_object* v___f_353_; lean_object* v___f_354_; lean_object* v___x_356_; 
v___x_346_ = lean_unsigned_to_nat(0u);
v___x_347_ = lean_array_get_size(v_vs_342_);
v___f_348_ = ((lean_object*)(l_panic___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor_spec__0___closed__0));
v___f_349_ = ((lean_object*)(l_panic___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor_spec__0___closed__1));
v___f_350_ = ((lean_object*)(l_panic___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor_spec__0___closed__2));
v___f_351_ = ((lean_object*)(l_panic___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor_spec__0___closed__3));
v___f_352_ = ((lean_object*)(l_panic___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor_spec__0___closed__4));
v___f_353_ = ((lean_object*)(l_panic___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor_spec__0___closed__5));
v___f_354_ = ((lean_object*)(l_panic___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor_spec__0___closed__6));
if (v_isShared_345_ == 0)
{
lean_ctor_set_tag(v___x_344_, 0);
lean_ctor_set(v___x_344_, 1, v___f_349_);
lean_ctor_set(v___x_344_, 0, v___f_348_);
v___x_356_ = v___x_344_;
goto v_reusejp_355_;
}
else
{
lean_object* v_reuseFailAlloc_368_; 
v_reuseFailAlloc_368_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_368_, 0, v___f_348_);
lean_ctor_set(v_reuseFailAlloc_368_, 1, v___f_349_);
v___x_356_ = v_reuseFailAlloc_368_;
goto v_reusejp_355_;
}
v_reusejp_355_:
{
lean_object* v___x_357_; lean_object* v___x_358_; uint8_t v___x_359_; 
v___x_357_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_357_, 0, v___x_356_);
lean_ctor_set(v___x_357_, 1, v___f_350_);
lean_ctor_set(v___x_357_, 2, v___f_351_);
lean_ctor_set(v___x_357_, 3, v___f_352_);
lean_ctor_set(v___x_357_, 4, v___f_353_);
v___x_358_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_358_, 0, v___x_357_);
lean_ctor_set(v___x_358_, 1, v___f_354_);
v___x_359_ = lean_nat_dec_lt(v___x_346_, v___x_347_);
if (v___x_359_ == 0)
{
uint8_t v___x_360_; 
lean_dec_ref_known(v___x_358_, 2);
lean_dec_ref(v_vs_342_);
v___x_360_ = 1;
return v___x_360_;
}
else
{
if (v___x_359_ == 0)
{
lean_dec_ref_known(v___x_358_, 2);
lean_dec_ref(v_vs_342_);
return v___x_359_;
}
else
{
lean_object* v___x_361_; lean_object* v___f_362_; size_t v___x_363_; size_t v___x_364_; lean_object* v___x_365_; uint8_t v___x_366_; 
v___x_361_ = lean_box(v___x_359_);
v___f_362_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_merge_eligible___lam__0___boxed), 2, 1);
lean_closure_set(v___f_362_, 0, v___x_361_);
v___x_363_ = ((size_t)0ULL);
v___x_364_ = lean_usize_of_nat(v___x_347_);
v___x_365_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any(lean_box(0), lean_box(0), v___x_358_, v___f_362_, v_vs_342_, v___x_363_, v___x_364_);
v___x_366_ = lean_unbox(v___x_365_);
lean_dec(v___x_365_);
if (v___x_366_ == 0)
{
return v___x_359_;
}
else
{
uint8_t v___x_367_; 
v___x_367_ = 0;
return v___x_367_;
}
}
}
}
}
}
else
{
uint8_t v___x_371_; 
lean_dec(v_value_341_);
v___x_371_ = 0;
return v___x_371_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_merge_eligible___boxed(lean_object* v_value_372_){
_start:
{
uint8_t v_res_373_; lean_object* v_r_374_; 
v_res_373_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_merge_eligible(v_value_372_);
v_r_374_ = lean_box(v_res_373_);
return v_r_374_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_merge_cleanup_spec__2(lean_object* v_msg_375_){
_start:
{
lean_object* v___f_376_; lean_object* v___f_377_; lean_object* v___f_378_; lean_object* v___f_379_; lean_object* v___f_380_; lean_object* v___f_381_; lean_object* v___f_382_; lean_object* v___x_383_; lean_object* v___x_384_; lean_object* v___x_385_; lean_object* v___x_386_; lean_object* v___x_387_; lean_object* v___x_388_; 
v___f_376_ = ((lean_object*)(l_panic___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor_spec__0___closed__0));
v___f_377_ = ((lean_object*)(l_panic___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor_spec__0___closed__1));
v___f_378_ = ((lean_object*)(l_panic___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor_spec__0___closed__2));
v___f_379_ = ((lean_object*)(l_panic___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor_spec__0___closed__3));
v___f_380_ = ((lean_object*)(l_panic___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor_spec__0___closed__4));
v___f_381_ = ((lean_object*)(l_panic___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor_spec__0___closed__5));
v___f_382_ = ((lean_object*)(l_panic___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor_spec__0___closed__6));
v___x_383_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_383_, 0, v___f_376_);
lean_ctor_set(v___x_383_, 1, v___f_377_);
v___x_384_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_384_, 0, v___x_383_);
lean_ctor_set(v___x_384_, 1, v___f_378_);
lean_ctor_set(v___x_384_, 2, v___f_379_);
lean_ctor_set(v___x_384_, 3, v___f_380_);
lean_ctor_set(v___x_384_, 4, v___f_381_);
v___x_385_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_385_, 0, v___x_384_);
lean_ctor_set(v___x_385_, 1, v___f_382_);
v___x_386_ = lean_box(0);
v___x_387_ = l_instInhabitedOfMonad___redArg(v___x_385_, v___x_386_);
v___x_388_ = lean_panic_fn_borrowed(v___x_387_, v_msg_375_);
lean_dec(v___x_387_);
return v___x_388_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_merge_cleanup_spec__0(lean_object* v_as_389_, size_t v_i_390_, size_t v_stop_391_){
_start:
{
uint8_t v___x_392_; 
v___x_392_ = lean_usize_dec_eq(v_i_390_, v_stop_391_);
if (v___x_392_ == 0)
{
lean_object* v___x_393_; lean_object* v___x_394_; uint8_t v___x_395_; 
v___x_393_ = lean_array_uget_borrowed(v_as_389_, v_i_390_);
v___x_394_ = lean_box(1);
v___x_395_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_beq(v___x_393_, v___x_394_);
if (v___x_395_ == 0)
{
uint8_t v___x_396_; 
v___x_396_ = 1;
return v___x_396_;
}
else
{
size_t v___x_397_; size_t v___x_398_; 
v___x_397_ = ((size_t)1ULL);
v___x_398_ = lean_usize_add(v_i_390_, v___x_397_);
v_i_390_ = v___x_398_;
goto _start;
}
}
else
{
uint8_t v___x_400_; 
v___x_400_ = 0;
return v___x_400_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_merge_cleanup_spec__0___boxed(lean_object* v_as_401_, lean_object* v_i_402_, lean_object* v_stop_403_){
_start:
{
size_t v_i_boxed_404_; size_t v_stop_boxed_405_; uint8_t v_res_406_; lean_object* v_r_407_; 
v_i_boxed_404_ = lean_unbox_usize(v_i_402_);
lean_dec(v_i_402_);
v_stop_boxed_405_ = lean_unbox_usize(v_stop_403_);
lean_dec(v_stop_403_);
v_res_406_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_merge_cleanup_spec__0(v_as_401_, v_i_boxed_404_, v_stop_boxed_405_);
lean_dec_ref(v_as_401_);
v_r_407_ = lean_box(v_res_406_);
return v_r_407_;
}
}
LEAN_EXPORT uint8_t l_List_all___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_merge_cleanup_spec__1(lean_object* v_x_408_){
_start:
{
if (lean_obj_tag(v_x_408_) == 0)
{
uint8_t v___x_409_; 
v___x_409_ = 1;
return v___x_409_;
}
else
{
lean_object* v_head_410_; 
v_head_410_ = lean_ctor_get(v_x_408_, 0);
if (lean_obj_tag(v_head_410_) == 2)
{
lean_object* v_tail_411_; lean_object* v_vs_412_; lean_object* v___x_413_; lean_object* v___x_414_; uint8_t v___x_415_; 
v_tail_411_ = lean_ctor_get(v_x_408_, 1);
v_vs_412_ = lean_ctor_get(v_head_410_, 1);
v___x_413_ = lean_unsigned_to_nat(0u);
v___x_414_ = lean_array_get_size(v_vs_412_);
v___x_415_ = lean_nat_dec_lt(v___x_413_, v___x_414_);
if (v___x_415_ == 0)
{
v_x_408_ = v_tail_411_;
goto _start;
}
else
{
size_t v___x_417_; size_t v___x_418_; uint8_t v___x_419_; 
v___x_417_ = ((size_t)0ULL);
v___x_418_ = lean_usize_of_nat(v___x_414_);
v___x_419_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_merge_cleanup_spec__0(v_vs_412_, v___x_417_, v___x_418_);
if (v___x_419_ == 0)
{
v_x_408_ = v_tail_411_;
goto _start;
}
else
{
uint8_t v___x_421_; 
v___x_421_ = 0;
return v___x_421_;
}
}
}
else
{
uint8_t v___x_422_; 
v___x_422_ = 0;
return v___x_422_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_all___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_merge_cleanup_spec__1___boxed(lean_object* v_x_423_){
_start:
{
uint8_t v_res_424_; lean_object* v_r_425_; 
v_res_424_ = l_List_all___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_merge_cleanup_spec__1(v_x_423_);
lean_dec(v_x_423_);
v_r_425_ = lean_box(v_res_424_);
return v_r_425_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_merge_cleanup___closed__1(void){
_start:
{
lean_object* v___x_427_; lean_object* v___x_428_; lean_object* v___x_429_; lean_object* v___x_430_; lean_object* v___x_431_; lean_object* v___x_432_; 
v___x_427_ = ((lean_object*)(l_Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor___closed__2));
v___x_428_ = lean_unsigned_to_nat(42u);
v___x_429_ = lean_unsigned_to_nat(122u);
v___x_430_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_merge_cleanup___closed__0));
v___x_431_ = ((lean_object*)(l_Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor___closed__0));
v___x_432_ = l_mkPanicMessageWithDecl(v___x_431_, v___x_430_, v___x_429_, v___x_428_, v___x_427_);
return v___x_432_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_merge_cleanup(lean_object* v_env_433_, lean_object* v_vs_434_){
_start:
{
uint8_t v___x_435_; 
v___x_435_ = l_List_all___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_merge_cleanup_spec__1(v_vs_434_);
if (v___x_435_ == 0)
{
lean_object* v___x_436_; 
v___x_436_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_436_, 0, v_vs_434_);
return v___x_436_;
}
else
{
lean_object* v___x_437_; lean_object* v___x_438_; 
v___x_437_ = lean_box(0);
v___x_438_ = l_List_head_x21___redArg(v___x_437_, v_vs_434_);
if (lean_obj_tag(v___x_438_) == 2)
{
lean_object* v_i_439_; lean_object* v___x_440_; uint8_t v___x_441_; 
v_i_439_ = lean_ctor_get(v___x_438_, 0);
lean_inc(v_i_439_);
lean_dec_ref_known(v___x_438_, 2);
v___x_440_ = l_List_lengthTR___redArg(v_vs_434_);
v___x_441_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_merge_inductHasNumCtors(v_i_439_, v_env_433_, v___x_440_);
lean_dec(v___x_440_);
lean_dec(v_i_439_);
if (v___x_441_ == 0)
{
lean_object* v___x_442_; 
v___x_442_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_442_, 0, v_vs_434_);
return v___x_442_;
}
else
{
lean_object* v___x_443_; 
lean_dec(v_vs_434_);
v___x_443_ = lean_box(1);
return v___x_443_;
}
}
else
{
lean_object* v___x_444_; lean_object* v___x_445_; 
lean_dec(v___x_438_);
lean_dec(v_vs_434_);
v___x_444_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_merge_cleanup___closed__1, &l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_merge_cleanup___closed__1_once, _init_l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_merge_cleanup___closed__1);
v___x_445_ = l_panic___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_merge_cleanup_spec__2(v___x_444_);
return v___x_445_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_merge_cleanup___boxed(lean_object* v_env_446_, lean_object* v_vs_447_){
_start:
{
lean_object* v_res_448_; 
v_res_448_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_merge_cleanup(v_env_446_, v_vs_447_);
lean_dec_ref(v_env_446_);
return v_res_448_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__1(lean_object* v_msg_449_){
_start:
{
lean_object* v___x_450_; lean_object* v___x_451_; 
v___x_450_ = lean_box(0);
v___x_451_ = lean_panic_fn_borrowed(v___x_450_, v_msg_449_);
return v___x_451_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0_spec__0_spec__3(lean_object* v_x_452_, lean_object* v_x_453_, lean_object* v_x_454_){
_start:
{
if (lean_obj_tag(v_x_454_) == 0)
{
lean_dec(v_x_452_);
return v_x_453_;
}
else
{
lean_object* v_head_455_; lean_object* v_tail_456_; lean_object* v___x_458_; uint8_t v_isShared_459_; uint8_t v_isSharedCheck_466_; 
v_head_455_ = lean_ctor_get(v_x_454_, 0);
v_tail_456_ = lean_ctor_get(v_x_454_, 1);
v_isSharedCheck_466_ = !lean_is_exclusive(v_x_454_);
if (v_isSharedCheck_466_ == 0)
{
v___x_458_ = v_x_454_;
v_isShared_459_ = v_isSharedCheck_466_;
goto v_resetjp_457_;
}
else
{
lean_inc(v_tail_456_);
lean_inc(v_head_455_);
lean_dec(v_x_454_);
v___x_458_ = lean_box(0);
v_isShared_459_ = v_isSharedCheck_466_;
goto v_resetjp_457_;
}
v_resetjp_457_:
{
lean_object* v___x_461_; 
lean_inc(v_x_452_);
if (v_isShared_459_ == 0)
{
lean_ctor_set_tag(v___x_458_, 5);
lean_ctor_set(v___x_458_, 1, v_x_452_);
lean_ctor_set(v___x_458_, 0, v_x_453_);
v___x_461_ = v___x_458_;
goto v_reusejp_460_;
}
else
{
lean_object* v_reuseFailAlloc_465_; 
v_reuseFailAlloc_465_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_465_, 0, v_x_453_);
lean_ctor_set(v_reuseFailAlloc_465_, 1, v_x_452_);
v___x_461_ = v_reuseFailAlloc_465_;
goto v_reusejp_460_;
}
v_reusejp_460_:
{
lean_object* v___x_462_; lean_object* v___x_463_; 
v___x_462_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat(v_head_455_);
v___x_463_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_463_, 0, v___x_461_);
lean_ctor_set(v___x_463_, 1, v___x_462_);
v_x_453_ = v___x_463_;
v_x_454_ = v_tail_456_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0_spec__0(lean_object* v_x_467_, lean_object* v_x_468_){
_start:
{
if (lean_obj_tag(v_x_467_) == 0)
{
lean_object* v___x_469_; 
lean_dec(v_x_468_);
v___x_469_ = lean_box(0);
return v___x_469_;
}
else
{
lean_object* v_tail_470_; 
v_tail_470_ = lean_ctor_get(v_x_467_, 1);
if (lean_obj_tag(v_tail_470_) == 0)
{
lean_object* v_head_471_; lean_object* v___x_472_; 
lean_dec(v_x_468_);
v_head_471_ = lean_ctor_get(v_x_467_, 0);
lean_inc(v_head_471_);
lean_dec_ref_known(v_x_467_, 2);
v___x_472_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat(v_head_471_);
return v___x_472_;
}
else
{
lean_object* v_head_473_; lean_object* v___x_474_; lean_object* v___x_475_; 
lean_inc_ref(v_tail_470_);
v_head_473_ = lean_ctor_get(v_x_467_, 0);
lean_inc(v_head_473_);
lean_dec_ref_known(v_x_467_, 2);
v___x_474_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat(v_head_473_);
v___x_475_ = l_List_foldl___at___00Std_Format_joinSep___at___00List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0_spec__0_spec__3(v_x_468_, v___x_474_, v_tail_470_);
return v___x_475_;
}
}
}
}
static lean_object* _init_l_List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0___redArg___closed__7(void){
_start:
{
lean_object* v___x_487_; lean_object* v___x_488_; 
v___x_487_ = ((lean_object*)(l_List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0___redArg___closed__2));
v___x_488_ = lean_string_length(v___x_487_);
return v___x_488_;
}
}
static lean_object* _init_l_List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0___redArg___closed__8(void){
_start:
{
lean_object* v___x_489_; lean_object* v___x_490_; 
v___x_489_ = lean_obj_once(&l_List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0___redArg___closed__7, &l_List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0___redArg___closed__7_once, _init_l_List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0___redArg___closed__7);
v___x_490_ = lean_nat_to_int(v___x_489_);
return v___x_490_;
}
}
LEAN_EXPORT lean_object* l_List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0___redArg(lean_object* v_a_495_){
_start:
{
if (lean_obj_tag(v_a_495_) == 0)
{
lean_object* v___x_496_; 
v___x_496_ = ((lean_object*)(l_List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0___redArg___closed__1));
return v___x_496_;
}
else
{
lean_object* v___x_497_; lean_object* v___x_498_; lean_object* v___x_499_; lean_object* v___x_500_; lean_object* v___x_501_; lean_object* v___x_502_; lean_object* v___x_503_; lean_object* v___x_504_; uint8_t v___x_505_; lean_object* v___x_506_; 
v___x_497_ = ((lean_object*)(l_List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0___redArg___closed__5));
v___x_498_ = l_Std_Format_joinSep___at___00List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0_spec__0(v_a_495_, v___x_497_);
v___x_499_ = lean_obj_once(&l_List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0___redArg___closed__8, &l_List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0___redArg___closed__8_once, _init_l_List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0___redArg___closed__8);
v___x_500_ = ((lean_object*)(l_List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0___redArg___closed__9));
v___x_501_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_501_, 0, v___x_500_);
lean_ctor_set(v___x_501_, 1, v___x_498_);
v___x_502_ = ((lean_object*)(l_List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0___redArg___closed__10));
v___x_503_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_503_, 0, v___x_501_);
lean_ctor_set(v___x_503_, 1, v___x_502_);
v___x_504_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_504_, 0, v___x_499_);
lean_ctor_set(v___x_504_, 1, v___x_503_);
v___x_505_ = 0;
v___x_506_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_506_, 0, v___x_504_);
lean_ctor_set_uint8(v___x_506_, sizeof(void*)*1, v___x_505_);
return v___x_506_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_merge(lean_object* v_env_512_, lean_object* v_v1_513_, lean_object* v_v2_514_){
_start:
{
lean_object* v___y_516_; lean_object* v___y_517_; lean_object* v___y_522_; lean_object* v_i_523_; lean_object* v_vs_524_; 
switch(lean_obj_tag(v_v1_513_))
{
case 0:
{
switch(lean_obj_tag(v_v2_514_))
{
case 2:
{
lean_object* v_i_531_; lean_object* v_vs_532_; 
v_i_531_ = lean_ctor_get(v_v2_514_, 0);
lean_inc(v_i_531_);
v_vs_532_ = lean_ctor_get(v_v2_514_, 1);
lean_inc_ref(v_vs_532_);
v___y_522_ = v_v2_514_;
v_i_523_ = v_i_531_;
v_vs_524_ = v_vs_532_;
goto v___jp_521_;
}
case 3:
{
lean_object* v_vs_533_; lean_object* v___x_534_; 
v_vs_533_ = lean_ctor_get(v_v2_514_, 0);
lean_inc(v_vs_533_);
lean_dec_ref_known(v_v2_514_, 1);
v___x_534_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_merge_cleanup(v_env_512_, v_vs_533_);
return v___x_534_;
}
default: 
{
return v_v2_514_;
}
}
}
case 1:
{
lean_dec(v_v2_514_);
return v_v1_513_;
}
case 2:
{
switch(lean_obj_tag(v_v2_514_))
{
case 0:
{
lean_object* v_i_535_; lean_object* v_vs_536_; 
v_i_535_ = lean_ctor_get(v_v1_513_, 0);
lean_inc(v_i_535_);
v_vs_536_ = lean_ctor_get(v_v1_513_, 1);
lean_inc_ref(v_vs_536_);
v___y_522_ = v_v1_513_;
v_i_523_ = v_i_535_;
v_vs_524_ = v_vs_536_;
goto v___jp_521_;
}
case 1:
{
lean_dec_ref_known(v_v1_513_, 2);
return v_v2_514_;
}
case 2:
{
lean_object* v_i_537_; lean_object* v_vs_538_; lean_object* v_i_539_; lean_object* v_vs_540_; uint8_t v___x_541_; 
v_i_537_ = lean_ctor_get(v_v1_513_, 0);
v_vs_538_ = lean_ctor_get(v_v1_513_, 1);
v_i_539_ = lean_ctor_get(v_v2_514_, 0);
v_vs_540_ = lean_ctor_get(v_v2_514_, 1);
v___x_541_ = lean_name_eq(v_i_537_, v_i_539_);
if (v___x_541_ == 0)
{
lean_object* v___x_542_; lean_object* v___x_543_; lean_object* v___x_544_; lean_object* v___x_545_; 
v___x_542_ = lean_box(0);
v___x_543_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_543_, 0, v_v2_514_);
lean_ctor_set(v___x_543_, 1, v___x_542_);
v___x_544_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_544_, 0, v_v1_513_);
lean_ctor_set(v___x_544_, 1, v___x_543_);
v___x_545_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_merge_cleanup(v_env_512_, v___x_544_);
return v___x_545_;
}
else
{
lean_object* v___x_547_; uint8_t v_isShared_548_; uint8_t v_isSharedCheck_555_; 
lean_inc_ref(v_vs_540_);
lean_inc_ref(v_vs_538_);
lean_inc(v_i_537_);
lean_dec_ref_known(v_v1_513_, 2);
v_isSharedCheck_555_ = !lean_is_exclusive(v_v2_514_);
if (v_isSharedCheck_555_ == 0)
{
lean_object* v_unused_556_; lean_object* v_unused_557_; 
v_unused_556_ = lean_ctor_get(v_v2_514_, 1);
lean_dec(v_unused_556_);
v_unused_557_ = lean_ctor_get(v_v2_514_, 0);
lean_dec(v_unused_557_);
v___x_547_ = v_v2_514_;
v_isShared_548_ = v_isSharedCheck_555_;
goto v_resetjp_546_;
}
else
{
lean_dec(v_v2_514_);
v___x_547_ = lean_box(0);
v_isShared_548_ = v_isSharedCheck_555_;
goto v_resetjp_546_;
}
v_resetjp_546_:
{
lean_object* v___x_549_; lean_object* v___x_550_; lean_object* v___x_551_; lean_object* v___x_553_; 
v___x_549_ = lean_unsigned_to_nat(0u);
v___x_550_ = ((lean_object*)(l_Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice___closed__3));
v___x_551_ = l_Array_zipWithMAux___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__2(v_env_512_, v_vs_538_, v_vs_540_, v___x_549_, v___x_550_);
lean_dec_ref(v_vs_540_);
lean_dec_ref(v_vs_538_);
lean_inc_ref(v___x_551_);
lean_inc(v_i_537_);
if (v_isShared_548_ == 0)
{
lean_ctor_set(v___x_547_, 1, v___x_551_);
lean_ctor_set(v___x_547_, 0, v_i_537_);
v___x_553_ = v___x_547_;
goto v_reusejp_552_;
}
else
{
lean_object* v_reuseFailAlloc_554_; 
v_reuseFailAlloc_554_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_554_, 0, v_i_537_);
lean_ctor_set(v_reuseFailAlloc_554_, 1, v___x_551_);
v___x_553_ = v_reuseFailAlloc_554_;
goto v_reusejp_552_;
}
v_reusejp_552_:
{
v___y_522_ = v___x_553_;
v_i_523_ = v_i_537_;
v_vs_524_ = v___x_551_;
goto v___jp_521_;
}
}
}
}
default: 
{
lean_object* v_vs_558_; lean_object* v___x_559_; lean_object* v___x_560_; 
v_vs_558_ = lean_ctor_get(v_v2_514_, 0);
lean_inc(v_vs_558_);
lean_dec_ref_known(v_v2_514_, 1);
v___x_559_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice(v_env_512_, v_vs_558_, v_v1_513_);
v___x_560_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_merge_cleanup(v_env_512_, v___x_559_);
return v___x_560_;
}
}
}
default: 
{
switch(lean_obj_tag(v_v2_514_))
{
case 0:
{
lean_object* v_vs_561_; lean_object* v___x_562_; 
v_vs_561_ = lean_ctor_get(v_v1_513_, 0);
lean_inc(v_vs_561_);
lean_dec_ref_known(v_v1_513_, 1);
v___x_562_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_merge_cleanup(v_env_512_, v_vs_561_);
return v___x_562_;
}
case 1:
{
lean_dec_ref_known(v_v1_513_, 1);
return v_v2_514_;
}
case 3:
{
lean_object* v_vs_563_; lean_object* v_vs_564_; lean_object* v___x_565_; lean_object* v___x_566_; 
v_vs_563_ = lean_ctor_get(v_v1_513_, 0);
lean_inc(v_vs_563_);
lean_dec_ref_known(v_v1_513_, 1);
v_vs_564_ = lean_ctor_get(v_v2_514_, 0);
lean_inc(v_vs_564_);
lean_dec_ref_known(v_v2_514_, 1);
v___x_565_ = l_List_foldl___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_merge_spec__4(v_env_512_, v_vs_564_, v_vs_563_);
v___x_566_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_merge_cleanup(v_env_512_, v___x_565_);
return v___x_566_;
}
default: 
{
lean_object* v_vs_567_; lean_object* v___x_568_; lean_object* v___x_569_; 
v_vs_567_ = lean_ctor_get(v_v1_513_, 0);
lean_inc(v_vs_567_);
lean_dec_ref_known(v_v1_513_, 1);
v___x_568_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice(v_env_512_, v_vs_567_, v_v2_514_);
v___x_569_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_merge_cleanup(v_env_512_, v___x_568_);
return v___x_569_;
}
}
}
}
v___jp_515_:
{
lean_object* v___x_518_; uint8_t v___x_519_; 
v___x_518_ = lean_unsigned_to_nat(1u);
v___x_519_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_merge_inductHasNumCtors(v___y_516_, v_env_512_, v___x_518_);
lean_dec(v___y_516_);
if (v___x_519_ == 0)
{
return v___y_517_;
}
else
{
lean_object* v___x_520_; 
lean_dec(v___y_517_);
v___x_520_ = lean_box(1);
return v___x_520_;
}
}
v___jp_521_:
{
lean_object* v___x_525_; lean_object* v___x_526_; uint8_t v___x_527_; 
v___x_525_ = lean_unsigned_to_nat(0u);
v___x_526_ = lean_array_get_size(v_vs_524_);
v___x_527_ = lean_nat_dec_lt(v___x_525_, v___x_526_);
if (v___x_527_ == 0)
{
lean_dec_ref(v_vs_524_);
v___y_516_ = v_i_523_;
v___y_517_ = v___y_522_;
goto v___jp_515_;
}
else
{
size_t v___x_528_; size_t v___x_529_; uint8_t v___x_530_; 
v___x_528_ = ((size_t)0ULL);
v___x_529_ = lean_usize_of_nat(v___x_526_);
v___x_530_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_merge_cleanup_spec__0(v_vs_524_, v___x_528_, v___x_529_);
lean_dec_ref(v_vs_524_);
if (v___x_530_ == 0)
{
v___y_516_ = v_i_523_;
v___y_517_ = v___y_522_;
goto v___jp_515_;
}
else
{
lean_dec(v_i_523_);
return v___y_522_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__2(lean_object* v_env_570_, lean_object* v_as_571_, lean_object* v_bs_572_, lean_object* v_i_573_, lean_object* v_cs_574_){
_start:
{
lean_object* v___x_575_; uint8_t v___x_576_; 
v___x_575_ = lean_array_get_size(v_as_571_);
v___x_576_ = lean_nat_dec_lt(v_i_573_, v___x_575_);
if (v___x_576_ == 0)
{
lean_dec(v_i_573_);
return v_cs_574_;
}
else
{
lean_object* v___x_577_; uint8_t v___x_578_; 
v___x_577_ = lean_array_get_size(v_bs_572_);
v___x_578_ = lean_nat_dec_lt(v_i_573_, v___x_577_);
if (v___x_578_ == 0)
{
lean_dec(v_i_573_);
return v_cs_574_;
}
else
{
lean_object* v_a_579_; lean_object* v_b_580_; lean_object* v___x_581_; lean_object* v___x_582_; lean_object* v___x_583_; lean_object* v___x_584_; 
v_a_579_ = lean_array_fget_borrowed(v_as_571_, v_i_573_);
v_b_580_ = lean_array_fget_borrowed(v_bs_572_, v_i_573_);
lean_inc(v_b_580_);
lean_inc(v_a_579_);
v___x_581_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_merge(v_env_570_, v_a_579_, v_b_580_);
v___x_582_ = lean_unsigned_to_nat(1u);
v___x_583_ = lean_nat_add(v_i_573_, v___x_582_);
lean_dec(v_i_573_);
v___x_584_ = lean_array_push(v_cs_574_, v___x_581_);
v_i_573_ = v___x_583_;
v_cs_574_ = v___x_584_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice(lean_object* v_env_586_, lean_object* v_vs_587_, lean_object* v_v_588_){
_start:
{
if (lean_obj_tag(v_vs_587_) == 0)
{
lean_object* v___x_607_; 
v___x_607_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_607_, 0, v_v_588_);
lean_ctor_set(v___x_607_, 1, v_vs_587_);
return v___x_607_;
}
else
{
lean_object* v_head_608_; 
v_head_608_ = lean_ctor_get(v_vs_587_, 0);
if (lean_obj_tag(v_head_608_) == 2)
{
if (lean_obj_tag(v_v_588_) == 2)
{
lean_object* v_tail_609_; lean_object* v___x_611_; uint8_t v_isShared_612_; uint8_t v_isSharedCheck_637_; 
lean_inc_ref(v_head_608_);
v_tail_609_ = lean_ctor_get(v_vs_587_, 1);
v_isSharedCheck_637_ = !lean_is_exclusive(v_vs_587_);
if (v_isSharedCheck_637_ == 0)
{
lean_object* v_unused_638_; 
v_unused_638_ = lean_ctor_get(v_vs_587_, 0);
lean_dec(v_unused_638_);
v___x_611_ = v_vs_587_;
v_isShared_612_ = v_isSharedCheck_637_;
goto v_resetjp_610_;
}
else
{
lean_inc(v_tail_609_);
lean_dec(v_vs_587_);
v___x_611_ = lean_box(0);
v_isShared_612_ = v_isSharedCheck_637_;
goto v_resetjp_610_;
}
v_resetjp_610_:
{
lean_object* v_i_613_; lean_object* v_vs_614_; lean_object* v_i_615_; lean_object* v_vs_616_; uint8_t v___x_617_; 
v_i_613_ = lean_ctor_get(v_head_608_, 0);
v_vs_614_ = lean_ctor_get(v_head_608_, 1);
v_i_615_ = lean_ctor_get(v_v_588_, 0);
v_vs_616_ = lean_ctor_get(v_v_588_, 1);
v___x_617_ = lean_name_eq(v_i_613_, v_i_615_);
if (v___x_617_ == 0)
{
lean_object* v___x_618_; lean_object* v___x_620_; 
v___x_618_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice(v_env_586_, v_tail_609_, v_v_588_);
if (v_isShared_612_ == 0)
{
lean_ctor_set(v___x_611_, 1, v___x_618_);
v___x_620_ = v___x_611_;
goto v_reusejp_619_;
}
else
{
lean_object* v_reuseFailAlloc_621_; 
v_reuseFailAlloc_621_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_621_, 0, v_head_608_);
lean_ctor_set(v_reuseFailAlloc_621_, 1, v___x_618_);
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
lean_object* v___x_623_; uint8_t v_isShared_624_; uint8_t v_isSharedCheck_634_; 
lean_inc_ref(v_vs_616_);
lean_inc_ref(v_vs_614_);
lean_inc(v_i_613_);
lean_dec_ref_known(v_head_608_, 2);
v_isSharedCheck_634_ = !lean_is_exclusive(v_v_588_);
if (v_isSharedCheck_634_ == 0)
{
lean_object* v_unused_635_; lean_object* v_unused_636_; 
v_unused_635_ = lean_ctor_get(v_v_588_, 1);
lean_dec(v_unused_635_);
v_unused_636_ = lean_ctor_get(v_v_588_, 0);
lean_dec(v_unused_636_);
v___x_623_ = v_v_588_;
v_isShared_624_ = v_isSharedCheck_634_;
goto v_resetjp_622_;
}
else
{
lean_dec(v_v_588_);
v___x_623_ = lean_box(0);
v_isShared_624_ = v_isSharedCheck_634_;
goto v_resetjp_622_;
}
v_resetjp_622_:
{
lean_object* v___x_625_; lean_object* v___x_626_; lean_object* v___x_627_; lean_object* v___x_629_; 
v___x_625_ = lean_unsigned_to_nat(0u);
v___x_626_ = ((lean_object*)(l_Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice___closed__3));
v___x_627_ = l_Array_zipWithMAux___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__2(v_env_586_, v_vs_614_, v_vs_616_, v___x_625_, v___x_626_);
lean_dec_ref(v_vs_616_);
lean_dec_ref(v_vs_614_);
if (v_isShared_624_ == 0)
{
lean_ctor_set(v___x_623_, 1, v___x_627_);
lean_ctor_set(v___x_623_, 0, v_i_613_);
v___x_629_ = v___x_623_;
goto v_reusejp_628_;
}
else
{
lean_object* v_reuseFailAlloc_633_; 
v_reuseFailAlloc_633_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_633_, 0, v_i_613_);
lean_ctor_set(v_reuseFailAlloc_633_, 1, v___x_627_);
v___x_629_ = v_reuseFailAlloc_633_;
goto v_reusejp_628_;
}
v_reusejp_628_:
{
lean_object* v___x_631_; 
if (v_isShared_612_ == 0)
{
lean_ctor_set(v___x_611_, 0, v___x_629_);
v___x_631_ = v___x_611_;
goto v_reusejp_630_;
}
else
{
lean_object* v_reuseFailAlloc_632_; 
v_reuseFailAlloc_632_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_632_, 0, v___x_629_);
lean_ctor_set(v_reuseFailAlloc_632_, 1, v_tail_609_);
v___x_631_ = v_reuseFailAlloc_632_;
goto v_reusejp_630_;
}
v_reusejp_630_:
{
return v___x_631_;
}
}
}
}
}
}
else
{
goto v___jp_589_;
}
}
else
{
goto v___jp_589_;
}
}
v___jp_589_:
{
lean_object* v___x_590_; lean_object* v___x_591_; lean_object* v___x_592_; lean_object* v___x_593_; lean_object* v___x_594_; lean_object* v___x_595_; lean_object* v___x_596_; lean_object* v___x_597_; lean_object* v___x_598_; lean_object* v___x_599_; lean_object* v___x_600_; lean_object* v___x_601_; lean_object* v___x_602_; lean_object* v___x_603_; lean_object* v___x_604_; lean_object* v___x_605_; lean_object* v___x_606_; 
v___x_590_ = ((lean_object*)(l_Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor___closed__0));
v___x_591_ = ((lean_object*)(l_Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice___closed__0));
v___x_592_ = lean_unsigned_to_nat(92u);
v___x_593_ = lean_unsigned_to_nat(12u);
v___x_594_ = ((lean_object*)(l_Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice___closed__1));
v___x_595_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat(v_v_588_);
v___x_596_ = l_Std_Format_defWidth;
v___x_597_ = lean_unsigned_to_nat(0u);
v___x_598_ = l_Std_Format_pretty(v___x_595_, v___x_596_, v___x_597_, v___x_597_);
v___x_599_ = lean_string_append(v___x_594_, v___x_598_);
lean_dec_ref(v___x_598_);
v___x_600_ = ((lean_object*)(l_Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice___closed__2));
v___x_601_ = lean_string_append(v___x_599_, v___x_600_);
v___x_602_ = l_List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0___redArg(v_vs_587_);
v___x_603_ = l_Std_Format_pretty(v___x_602_, v___x_596_, v___x_597_, v___x_597_);
v___x_604_ = lean_string_append(v___x_601_, v___x_603_);
lean_dec_ref(v___x_603_);
v___x_605_ = l_mkPanicMessageWithDecl(v___x_590_, v___x_591_, v___x_592_, v___x_593_, v___x_604_);
lean_dec_ref(v___x_604_);
v___x_606_ = l_panic___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__1(v___x_605_);
return v___x_606_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_merge_spec__4(lean_object* v_env_639_, lean_object* v_x_640_, lean_object* v_x_641_){
_start:
{
if (lean_obj_tag(v_x_641_) == 0)
{
return v_x_640_;
}
else
{
lean_object* v_head_642_; lean_object* v_tail_643_; lean_object* v___x_644_; 
v_head_642_ = lean_ctor_get(v_x_641_, 0);
lean_inc(v_head_642_);
v_tail_643_ = lean_ctor_get(v_x_641_, 1);
lean_inc(v_tail_643_);
lean_dec_ref_known(v_x_641_, 2);
v___x_644_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice(v_env_639_, v_x_640_, v_head_642_);
v_x_640_ = v___x_644_;
v_x_641_ = v_tail_643_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_merge_spec__4___boxed(lean_object* v_env_646_, lean_object* v_x_647_, lean_object* v_x_648_){
_start:
{
lean_object* v_res_649_; 
v_res_649_ = l_List_foldl___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_merge_spec__4(v_env_646_, v_x_647_, v_x_648_);
lean_dec_ref(v_env_646_);
return v_res_649_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__2___boxed(lean_object* v_env_650_, lean_object* v_as_651_, lean_object* v_bs_652_, lean_object* v_i_653_, lean_object* v_cs_654_){
_start:
{
lean_object* v_res_655_; 
v_res_655_ = l_Array_zipWithMAux___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__2(v_env_650_, v_as_651_, v_bs_652_, v_i_653_, v_cs_654_);
lean_dec_ref(v_bs_652_);
lean_dec_ref(v_as_651_);
lean_dec_ref(v_env_650_);
return v_res_655_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice___boxed(lean_object* v_env_656_, lean_object* v_vs_657_, lean_object* v_v_658_){
_start:
{
lean_object* v_res_659_; 
v_res_659_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice(v_env_656_, v_vs_657_, v_v_658_);
lean_dec_ref(v_env_656_);
return v_res_659_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_merge___boxed(lean_object* v_env_660_, lean_object* v_v1_661_, lean_object* v_v2_662_){
_start:
{
lean_object* v_res_663_; 
v_res_663_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_merge(v_env_660_, v_v1_661_, v_v2_662_);
lean_dec_ref(v_env_660_);
return v_res_663_;
}
}
LEAN_EXPORT lean_object* l_List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0(lean_object* v_a_664_, lean_object* v_n_665_){
_start:
{
lean_object* v___x_666_; 
v___x_666_ = l_List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0___redArg(v_a_664_);
return v___x_666_;
}
}
LEAN_EXPORT lean_object* l_List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0___boxed(lean_object* v_a_667_, lean_object* v_n_668_){
_start:
{
lean_object* v_res_669_; 
v_res_669_ = l_List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0(v_a_667_, v_n_668_);
lean_dec(v_n_668_);
return v_res_669_;
}
}
LEAN_EXPORT uint8_t l_List_elem___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_truncate_go_spec__2(lean_object* v_a_670_, lean_object* v_x_671_){
_start:
{
if (lean_obj_tag(v_x_671_) == 0)
{
uint8_t v___x_672_; 
v___x_672_ = 0;
return v___x_672_;
}
else
{
lean_object* v_head_673_; lean_object* v_tail_674_; uint8_t v___x_675_; 
v_head_673_ = lean_ctor_get(v_x_671_, 0);
v_tail_674_ = lean_ctor_get(v_x_671_, 1);
v___x_675_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_beq(v_a_670_, v_head_673_);
if (v___x_675_ == 0)
{
v_x_671_ = v_tail_674_;
goto _start;
}
else
{
return v___x_675_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_elem___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_truncate_go_spec__2___boxed(lean_object* v_a_677_, lean_object* v_x_678_){
_start:
{
uint8_t v_res_679_; lean_object* v_r_680_; 
v_res_679_ = l_List_elem___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_truncate_go_spec__2(v_a_677_, v_x_678_);
lean_dec(v_x_678_);
lean_dec(v_a_677_);
v_r_680_ = lean_box(v_res_679_);
return v_r_680_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_truncate_go_spec__0(lean_object* v_env_681_, lean_object* v_forbiddenTypes_x27_682_, lean_object* v_n_683_, size_t v_sz_684_, size_t v_i_685_, lean_object* v_bs_686_){
_start:
{
uint8_t v___x_687_; 
v___x_687_ = lean_usize_dec_lt(v_i_685_, v_sz_684_);
if (v___x_687_ == 0)
{
lean_dec(v_forbiddenTypes_x27_682_);
return v_bs_686_;
}
else
{
lean_object* v_v_688_; lean_object* v___x_689_; lean_object* v_bs_x27_690_; lean_object* v___x_691_; size_t v___x_692_; size_t v___x_693_; lean_object* v___x_694_; 
v_v_688_ = lean_array_uget(v_bs_686_, v_i_685_);
v___x_689_ = lean_unsigned_to_nat(0u);
v_bs_x27_690_ = lean_array_uset(v_bs_686_, v_i_685_, v___x_689_);
lean_inc(v_forbiddenTypes_x27_682_);
v___x_691_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_truncate_go(v_env_681_, v_v_688_, v_forbiddenTypes_x27_682_, v_n_683_);
v___x_692_ = ((size_t)1ULL);
v___x_693_ = lean_usize_add(v_i_685_, v___x_692_);
v___x_694_ = lean_array_uset(v_bs_x27_690_, v_i_685_, v___x_691_);
v_i_685_ = v___x_693_;
v_bs_686_ = v___x_694_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_truncate_go(lean_object* v_env_696_, lean_object* v_v_697_, lean_object* v_forbiddenTypes_698_, lean_object* v_remainingDepth_699_){
_start:
{
lean_object* v_zero_700_; uint8_t v_isZero_701_; 
v_zero_700_ = lean_unsigned_to_nat(0u);
v_isZero_701_ = lean_nat_dec_eq(v_remainingDepth_699_, v_zero_700_);
if (v_isZero_701_ == 1)
{
lean_object* v___x_702_; 
lean_dec(v_forbiddenTypes_698_);
lean_dec(v_v_697_);
v___x_702_ = lean_box(1);
return v___x_702_;
}
else
{
lean_object* v_one_703_; lean_object* v_n_704_; 
v_one_703_ = lean_unsigned_to_nat(1u);
v_n_704_ = lean_nat_sub(v_remainingDepth_699_, v_one_703_);
switch(lean_obj_tag(v_v_697_))
{
case 2:
{
lean_object* v_i_705_; lean_object* v_vs_706_; lean_object* v___x_708_; uint8_t v_isShared_709_; uint8_t v_isSharedCheck_725_; 
v_i_705_ = lean_ctor_get(v_v_697_, 0);
v_vs_706_ = lean_ctor_get(v_v_697_, 1);
v_isSharedCheck_725_ = !lean_is_exclusive(v_v_697_);
if (v_isSharedCheck_725_ == 0)
{
v___x_708_ = v_v_697_;
v_isShared_709_ = v_isSharedCheck_725_;
goto v_resetjp_707_;
}
else
{
lean_inc(v_vs_706_);
lean_inc(v_i_705_);
lean_dec(v_v_697_);
v___x_708_ = lean_box(0);
v_isShared_709_ = v_isSharedCheck_725_;
goto v_resetjp_707_;
}
v_resetjp_707_:
{
lean_object* v_forbiddenTypes_x27_711_; lean_object* v_induct_718_; lean_object* v_toConstantVal_719_; uint8_t v_isRec_720_; lean_object* v_name_721_; uint8_t v___x_722_; 
v_induct_718_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor(v_i_705_, v_env_696_);
v_toConstantVal_719_ = lean_ctor_get(v_induct_718_, 0);
lean_inc_ref(v_toConstantVal_719_);
v_isRec_720_ = lean_ctor_get_uint8(v_induct_718_, sizeof(void*)*6);
lean_dec_ref(v_induct_718_);
v_name_721_ = lean_ctor_get(v_toConstantVal_719_, 0);
lean_inc(v_name_721_);
lean_dec_ref(v_toConstantVal_719_);
v___x_722_ = l_Lean_NameSet_contains(v_forbiddenTypes_698_, v_name_721_);
if (v___x_722_ == 0)
{
if (v_isRec_720_ == 0)
{
lean_dec(v_name_721_);
v_forbiddenTypes_x27_711_ = v_forbiddenTypes_698_;
goto v___jp_710_;
}
else
{
lean_object* v___x_723_; 
v___x_723_ = l_Lean_NameSet_insert(v_forbiddenTypes_698_, v_name_721_);
v_forbiddenTypes_x27_711_ = v___x_723_;
goto v___jp_710_;
}
}
else
{
lean_object* v___x_724_; 
lean_dec(v_name_721_);
lean_del_object(v___x_708_);
lean_dec_ref(v_vs_706_);
lean_dec(v_i_705_);
lean_dec(v_n_704_);
lean_dec(v_forbiddenTypes_698_);
v___x_724_ = lean_box(1);
return v___x_724_;
}
v___jp_710_:
{
size_t v_sz_712_; size_t v___x_713_; lean_object* v___x_714_; lean_object* v___x_716_; 
v_sz_712_ = lean_array_size(v_vs_706_);
v___x_713_ = ((size_t)0ULL);
v___x_714_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_truncate_go_spec__0(v_env_696_, v_forbiddenTypes_x27_711_, v_n_704_, v_sz_712_, v___x_713_, v_vs_706_);
lean_dec(v_n_704_);
if (v_isShared_709_ == 0)
{
lean_ctor_set(v___x_708_, 1, v___x_714_);
v___x_716_ = v___x_708_;
goto v_reusejp_715_;
}
else
{
lean_object* v_reuseFailAlloc_717_; 
v_reuseFailAlloc_717_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_717_, 0, v_i_705_);
lean_ctor_set(v_reuseFailAlloc_717_, 1, v___x_714_);
v___x_716_ = v_reuseFailAlloc_717_;
goto v_reusejp_715_;
}
v_reusejp_715_:
{
return v___x_716_;
}
}
}
}
case 3:
{
lean_object* v_vs_726_; lean_object* v___x_728_; uint8_t v_isShared_729_; uint8_t v_isSharedCheck_737_; 
v_vs_726_ = lean_ctor_get(v_v_697_, 0);
v_isSharedCheck_737_ = !lean_is_exclusive(v_v_697_);
if (v_isSharedCheck_737_ == 0)
{
v___x_728_ = v_v_697_;
v_isShared_729_ = v_isSharedCheck_737_;
goto v_resetjp_727_;
}
else
{
lean_inc(v_vs_726_);
lean_dec(v_v_697_);
v___x_728_ = lean_box(0);
v_isShared_729_ = v_isSharedCheck_737_;
goto v_resetjp_727_;
}
v_resetjp_727_:
{
lean_object* v___x_730_; lean_object* v_vs_731_; lean_object* v___x_732_; uint8_t v___x_733_; 
v___x_730_ = lean_box(0);
v_vs_731_ = l_List_mapTR_loop___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_truncate_go_spec__1(v_env_696_, v_forbiddenTypes_698_, v_n_704_, v_vs_726_, v___x_730_);
lean_dec(v_n_704_);
v___x_732_ = lean_box(1);
v___x_733_ = l_List_elem___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_truncate_go_spec__2(v___x_732_, v_vs_731_);
if (v___x_733_ == 0)
{
lean_object* v___x_735_; 
if (v_isShared_729_ == 0)
{
lean_ctor_set(v___x_728_, 0, v_vs_731_);
v___x_735_ = v___x_728_;
goto v_reusejp_734_;
}
else
{
lean_object* v_reuseFailAlloc_736_; 
v_reuseFailAlloc_736_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_736_, 0, v_vs_731_);
v___x_735_ = v_reuseFailAlloc_736_;
goto v_reusejp_734_;
}
v_reusejp_734_:
{
return v___x_735_;
}
}
else
{
lean_dec(v_vs_731_);
lean_del_object(v___x_728_);
return v___x_732_;
}
}
}
default: 
{
lean_dec(v_n_704_);
lean_dec(v_forbiddenTypes_698_);
return v_v_697_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_truncate_go_spec__1(lean_object* v_env_738_, lean_object* v_forbiddenTypes_739_, lean_object* v_n_740_, lean_object* v_a_741_, lean_object* v_a_742_){
_start:
{
if (lean_obj_tag(v_a_741_) == 0)
{
lean_object* v___x_743_; 
lean_dec(v_forbiddenTypes_739_);
v___x_743_ = l_List_reverse___redArg(v_a_742_);
return v___x_743_;
}
else
{
lean_object* v_head_744_; lean_object* v_tail_745_; lean_object* v___x_747_; uint8_t v_isShared_748_; uint8_t v_isSharedCheck_754_; 
v_head_744_ = lean_ctor_get(v_a_741_, 0);
v_tail_745_ = lean_ctor_get(v_a_741_, 1);
v_isSharedCheck_754_ = !lean_is_exclusive(v_a_741_);
if (v_isSharedCheck_754_ == 0)
{
v___x_747_ = v_a_741_;
v_isShared_748_ = v_isSharedCheck_754_;
goto v_resetjp_746_;
}
else
{
lean_inc(v_tail_745_);
lean_inc(v_head_744_);
lean_dec(v_a_741_);
v___x_747_ = lean_box(0);
v_isShared_748_ = v_isSharedCheck_754_;
goto v_resetjp_746_;
}
v_resetjp_746_:
{
lean_object* v___x_749_; lean_object* v___x_751_; 
lean_inc(v_forbiddenTypes_739_);
v___x_749_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_truncate_go(v_env_738_, v_head_744_, v_forbiddenTypes_739_, v_n_740_);
if (v_isShared_748_ == 0)
{
lean_ctor_set(v___x_747_, 1, v_a_742_);
lean_ctor_set(v___x_747_, 0, v___x_749_);
v___x_751_ = v___x_747_;
goto v_reusejp_750_;
}
else
{
lean_object* v_reuseFailAlloc_753_; 
v_reuseFailAlloc_753_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_753_, 0, v___x_749_);
lean_ctor_set(v_reuseFailAlloc_753_, 1, v_a_742_);
v___x_751_ = v_reuseFailAlloc_753_;
goto v_reusejp_750_;
}
v_reusejp_750_:
{
v_a_741_ = v_tail_745_;
v_a_742_ = v___x_751_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_truncate_go_spec__1___boxed(lean_object* v_env_755_, lean_object* v_forbiddenTypes_756_, lean_object* v_n_757_, lean_object* v_a_758_, lean_object* v_a_759_){
_start:
{
lean_object* v_res_760_; 
v_res_760_ = l_List_mapTR_loop___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_truncate_go_spec__1(v_env_755_, v_forbiddenTypes_756_, v_n_757_, v_a_758_, v_a_759_);
lean_dec(v_n_757_);
lean_dec_ref(v_env_755_);
return v_res_760_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_truncate_go_spec__0___boxed(lean_object* v_env_761_, lean_object* v_forbiddenTypes_x27_762_, lean_object* v_n_763_, lean_object* v_sz_764_, lean_object* v_i_765_, lean_object* v_bs_766_){
_start:
{
size_t v_sz_boxed_767_; size_t v_i_boxed_768_; lean_object* v_res_769_; 
v_sz_boxed_767_ = lean_unbox_usize(v_sz_764_);
lean_dec(v_sz_764_);
v_i_boxed_768_ = lean_unbox_usize(v_i_765_);
lean_dec(v_i_765_);
v_res_769_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_truncate_go_spec__0(v_env_761_, v_forbiddenTypes_x27_762_, v_n_763_, v_sz_boxed_767_, v_i_boxed_768_, v_bs_766_);
lean_dec(v_n_763_);
lean_dec_ref(v_env_761_);
return v_res_769_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_truncate_go___boxed(lean_object* v_env_770_, lean_object* v_v_771_, lean_object* v_forbiddenTypes_772_, lean_object* v_remainingDepth_773_){
_start:
{
lean_object* v_res_774_; 
v_res_774_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_truncate_go(v_env_770_, v_v_771_, v_forbiddenTypes_772_, v_remainingDepth_773_);
lean_dec(v_remainingDepth_773_);
lean_dec_ref(v_env_770_);
return v_res_774_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_truncate(lean_object* v_env_775_, lean_object* v_v_776_){
_start:
{
lean_object* v___x_777_; lean_object* v___x_778_; lean_object* v___x_779_; 
v___x_777_ = l_Lean_NameSet_empty;
v___x_778_ = lean_unsigned_to_nat(8u);
v___x_779_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_truncate_go(v_env_775_, v_v_776_, v___x_777_, v___x_778_);
return v___x_779_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_truncate___boxed(lean_object* v_env_780_, lean_object* v_v_781_){
_start:
{
lean_object* v_res_782_; 
v_res_782_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_truncate(v_env_780_, v_v_781_);
lean_dec_ref(v_env_780_);
return v_res_782_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_widening(lean_object* v_env_783_, lean_object* v_v1_784_, lean_object* v_v2_785_){
_start:
{
lean_object* v___x_786_; lean_object* v___x_787_; 
v___x_786_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_merge(v_env_783_, v_v1_784_, v_v2_785_);
v___x_787_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_truncate(v_env_783_, v___x_786_);
return v___x_787_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_widening___boxed(lean_object* v_env_788_, lean_object* v_v1_789_, lean_object* v_v2_790_){
_start:
{
lean_object* v_res_791_; 
v_res_791_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_widening(v_env_788_, v_v1_789_, v_v2_790_);
lean_dec_ref(v_env_788_);
return v_res_791_;
}
}
LEAN_EXPORT uint8_t l_List_any___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_containsCtor_spec__0(lean_object* v_x_792_, lean_object* v_x_793_){
_start:
{
if (lean_obj_tag(v_x_793_) == 0)
{
uint8_t v___x_794_; 
v___x_794_ = 0;
return v___x_794_;
}
else
{
lean_object* v_head_795_; lean_object* v_tail_796_; uint8_t v___x_797_; 
v_head_795_ = lean_ctor_get(v_x_793_, 0);
v_tail_796_ = lean_ctor_get(v_x_793_, 1);
v___x_797_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_containsCtor(v_head_795_, v_x_792_);
if (v___x_797_ == 0)
{
v_x_793_ = v_tail_796_;
goto _start;
}
else
{
return v___x_797_;
}
}
}
}
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_UnreachableBranches_Value_containsCtor(lean_object* v_x_799_, lean_object* v_x_800_){
_start:
{
switch(lean_obj_tag(v_x_799_))
{
case 2:
{
lean_object* v_i_801_; uint8_t v___x_802_; 
v_i_801_ = lean_ctor_get(v_x_799_, 0);
v___x_802_ = lean_name_eq(v_i_801_, v_x_800_);
return v___x_802_;
}
case 3:
{
lean_object* v_vs_803_; uint8_t v___x_804_; 
v_vs_803_ = lean_ctor_get(v_x_799_, 0);
v___x_804_ = l_List_any___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_containsCtor_spec__0(v_x_800_, v_vs_803_);
return v___x_804_;
}
default: 
{
uint8_t v___x_805_; 
v___x_805_ = 1;
return v___x_805_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_containsCtor___boxed(lean_object* v_x_806_, lean_object* v_x_807_){
_start:
{
uint8_t v_res_808_; lean_object* v_r_809_; 
v_res_808_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_containsCtor(v_x_806_, v_x_807_);
lean_dec(v_x_807_);
lean_dec(v_x_806_);
v_r_809_ = lean_box(v_res_808_);
return v_r_809_;
}
}
LEAN_EXPORT lean_object* l_List_any___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_containsCtor_spec__0___boxed(lean_object* v_x_810_, lean_object* v_x_811_){
_start:
{
uint8_t v_res_812_; lean_object* v_r_813_; 
v_res_812_ = l_List_any___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_containsCtor_spec__0(v_x_810_, v_x_811_);
lean_dec(v_x_811_);
lean_dec(v_x_810_);
v_r_813_ = lean_box(v_res_812_);
return v_r_813_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_getCtorArgs_spec__0___redArg(lean_object* v_x_817_, lean_object* v_as_x27_818_, lean_object* v_b_819_){
_start:
{
if (lean_obj_tag(v_as_x27_818_) == 0)
{
lean_object* v___x_820_; 
v___x_820_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_820_, 0, v_b_819_);
return v___x_820_;
}
else
{
lean_object* v_head_821_; lean_object* v_tail_822_; lean_object* v___x_823_; lean_object* v___x_824_; 
lean_dec_ref(v_b_819_);
v_head_821_ = lean_ctor_get(v_as_x27_818_, 0);
v_tail_822_ = lean_ctor_get(v_as_x27_818_, 1);
v___x_823_ = lean_box(0);
v___x_824_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_getCtorArgs_spec__0___redArg___closed__0));
if (lean_obj_tag(v_head_821_) == 2)
{
lean_object* v_i_825_; lean_object* v_vs_826_; uint8_t v___x_827_; 
v_i_825_ = lean_ctor_get(v_head_821_, 0);
v_vs_826_ = lean_ctor_get(v_head_821_, 1);
v___x_827_ = lean_name_eq(v_i_825_, v_x_817_);
if (v___x_827_ == 0)
{
v_as_x27_818_ = v_tail_822_;
v_b_819_ = v___x_824_;
goto _start;
}
else
{
lean_object* v___x_829_; lean_object* v___x_830_; lean_object* v___x_831_; 
lean_inc_ref(v_vs_826_);
v___x_829_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_829_, 0, v_vs_826_);
v___x_830_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_830_, 0, v___x_829_);
lean_ctor_set(v___x_830_, 1, v___x_823_);
v___x_831_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_831_, 0, v___x_830_);
return v___x_831_;
}
}
else
{
v_as_x27_818_ = v_tail_822_;
v_b_819_ = v___x_824_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_getCtorArgs_spec__0___redArg___boxed(lean_object* v_x_833_, lean_object* v_as_x27_834_, lean_object* v_b_835_){
_start:
{
lean_object* v_res_836_; 
v_res_836_ = l_List_forIn_x27_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_getCtorArgs_spec__0___redArg(v_x_833_, v_as_x27_834_, v_b_835_);
lean_dec(v_as_x27_834_);
lean_dec(v_x_833_);
return v_res_836_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_getCtorArgs(lean_object* v_x_837_, lean_object* v_x_838_){
_start:
{
switch(lean_obj_tag(v_x_837_))
{
case 2:
{
lean_object* v_i_839_; lean_object* v_vs_840_; uint8_t v___x_841_; 
v_i_839_ = lean_ctor_get(v_x_837_, 0);
v_vs_840_ = lean_ctor_get(v_x_837_, 1);
v___x_841_ = lean_name_eq(v_i_839_, v_x_838_);
if (v___x_841_ == 0)
{
lean_object* v___x_842_; 
v___x_842_ = lean_box(0);
return v___x_842_;
}
else
{
lean_object* v___x_843_; 
lean_inc_ref(v_vs_840_);
v___x_843_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_843_, 0, v_vs_840_);
return v___x_843_;
}
}
case 3:
{
lean_object* v_vs_844_; lean_object* v___x_845_; lean_object* v___x_846_; lean_object* v___x_847_; lean_object* v_val_848_; lean_object* v_fst_849_; 
v_vs_844_ = lean_ctor_get(v_x_837_, 0);
v___x_845_ = lean_box(0);
v___x_846_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_getCtorArgs_spec__0___redArg___closed__0));
v___x_847_ = l_List_forIn_x27_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_getCtorArgs_spec__0___redArg(v_x_838_, v_vs_844_, v___x_846_);
v_val_848_ = lean_ctor_get(v___x_847_, 0);
lean_inc(v_val_848_);
lean_dec(v___x_847_);
v_fst_849_ = lean_ctor_get(v_val_848_, 0);
lean_inc(v_fst_849_);
lean_dec(v_val_848_);
if (lean_obj_tag(v_fst_849_) == 0)
{
return v___x_845_;
}
else
{
return v_fst_849_;
}
}
default: 
{
lean_object* v___x_850_; 
v___x_850_ = lean_box(0);
return v___x_850_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_getCtorArgs___boxed(lean_object* v_x_851_, lean_object* v_x_852_){
_start:
{
lean_object* v_res_853_; 
v_res_853_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_getCtorArgs(v_x_851_, v_x_852_);
lean_dec(v_x_852_);
lean_dec(v_x_851_);
return v_res_853_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_getCtorArgs_spec__0(lean_object* v_x_854_, lean_object* v_as_855_, lean_object* v_as_x27_856_, lean_object* v_b_857_, lean_object* v_a_858_){
_start:
{
lean_object* v___x_859_; 
v___x_859_ = l_List_forIn_x27_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_getCtorArgs_spec__0___redArg(v_x_854_, v_as_x27_856_, v_b_857_);
return v___x_859_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_getCtorArgs_spec__0___boxed(lean_object* v_x_860_, lean_object* v_as_861_, lean_object* v_as_x27_862_, lean_object* v_b_863_, lean_object* v_a_864_){
_start:
{
lean_object* v_res_865_; 
v_res_865_ = l_List_forIn_x27_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_getCtorArgs_spec__0(v_x_860_, v_as_861_, v_as_x27_862_, v_b_863_, v_a_864_);
lean_dec(v_as_x27_862_);
lean_dec(v_as_861_);
lean_dec(v_x_860_);
return v_res_865_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_ofNat_goSmall(lean_object* v_a_878_){
_start:
{
lean_object* v_zero_879_; uint8_t v_isZero_880_; 
v_zero_879_ = lean_unsigned_to_nat(0u);
v_isZero_880_ = lean_nat_dec_eq(v_a_878_, v_zero_879_);
if (v_isZero_880_ == 1)
{
lean_object* v___x_881_; 
v___x_881_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_ofNat_goSmall___closed__3));
return v___x_881_;
}
else
{
lean_object* v_one_882_; lean_object* v_n_883_; lean_object* v___x_884_; lean_object* v___x_885_; lean_object* v___x_886_; lean_object* v___x_887_; lean_object* v___x_888_; 
v_one_882_ = lean_unsigned_to_nat(1u);
v_n_883_ = lean_nat_sub(v_a_878_, v_one_882_);
v___x_884_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_ofNat_goSmall___closed__5));
v___x_885_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_ofNat_goSmall(v_n_883_);
lean_dec(v_n_883_);
v___x_886_ = lean_mk_empty_array_with_capacity(v_one_882_);
v___x_887_ = lean_array_push(v___x_886_, v___x_885_);
v___x_888_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_888_, 0, v___x_884_);
lean_ctor_set(v___x_888_, 1, v___x_887_);
return v___x_888_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_ofNat_goSmall___boxed(lean_object* v_a_889_){
_start:
{
lean_object* v_res_890_; 
v_res_890_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_ofNat_goSmall(v_a_889_);
lean_dec(v_a_889_);
return v_res_890_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_ofNat(lean_object* v_n_891_){
_start:
{
lean_object* v___x_892_; uint8_t v___x_893_; 
v___x_892_ = lean_unsigned_to_nat(8u);
v___x_893_ = lean_nat_dec_lt(v___x_892_, v_n_891_);
if (v___x_893_ == 0)
{
lean_object* v___x_894_; 
v___x_894_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_ofNat_goSmall(v_n_891_);
return v___x_894_;
}
else
{
lean_object* v___x_895_; 
v___x_895_ = lean_box(1);
return v___x_895_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_ofNat___boxed(lean_object* v_n_896_){
_start:
{
lean_object* v_res_897_; 
v_res_897_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_ofNat(v_n_896_);
lean_dec(v_n_896_);
return v_res_897_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_ofLCNFLit(lean_object* v_x_898_){
_start:
{
if (lean_obj_tag(v_x_898_) == 0)
{
lean_object* v_val_899_; lean_object* v___x_900_; 
v_val_899_ = lean_ctor_get(v_x_898_, 0);
v___x_900_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_ofNat(v_val_899_);
return v___x_900_;
}
else
{
lean_object* v___x_901_; 
v___x_901_ = lean_box(1);
return v___x_901_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_ofLCNFLit___boxed(lean_object* v_x_902_){
_start:
{
lean_object* v_res_903_; 
v_res_903_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_ofLCNFLit(v_x_902_);
lean_dec_ref(v_x_902_);
return v_res_903_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_proj(lean_object* v_env_904_, lean_object* v_x_905_, lean_object* v_x_906_){
_start:
{
switch(lean_obj_tag(v_x_905_))
{
case 2:
{
lean_object* v_vs_907_; lean_object* v___x_908_; uint8_t v___x_909_; 
v_vs_907_ = lean_ctor_get(v_x_905_, 1);
v___x_908_ = lean_array_get_size(v_vs_907_);
v___x_909_ = lean_nat_dec_lt(v_x_906_, v___x_908_);
if (v___x_909_ == 0)
{
lean_object* v___x_910_; 
v___x_910_ = lean_box(0);
return v___x_910_;
}
else
{
lean_object* v___x_911_; 
v___x_911_ = lean_array_fget_borrowed(v_vs_907_, v_x_906_);
lean_inc(v___x_911_);
return v___x_911_;
}
}
case 3:
{
lean_object* v_vs_912_; lean_object* v___x_913_; lean_object* v___x_914_; 
v_vs_912_ = lean_ctor_get(v_x_905_, 0);
v___x_913_ = lean_box(0);
v___x_914_ = l_List_foldl___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_proj_spec__0(v_env_904_, v_x_906_, v___x_913_, v_vs_912_);
return v___x_914_;
}
default: 
{
lean_inc(v_x_905_);
return v_x_905_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_proj_spec__0(lean_object* v_env_915_, lean_object* v_x_916_, lean_object* v_x_917_, lean_object* v_x_918_){
_start:
{
if (lean_obj_tag(v_x_918_) == 0)
{
return v_x_917_;
}
else
{
lean_object* v_head_919_; lean_object* v_tail_920_; lean_object* v___x_921_; lean_object* v___x_922_; 
v_head_919_ = lean_ctor_get(v_x_918_, 0);
v_tail_920_ = lean_ctor_get(v_x_918_, 1);
v___x_921_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_proj(v_env_915_, v_head_919_, v_x_916_);
v___x_922_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_widening(v_env_915_, v_x_917_, v___x_921_);
v_x_917_ = v___x_922_;
v_x_918_ = v_tail_920_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_proj_spec__0___boxed(lean_object* v_env_924_, lean_object* v_x_925_, lean_object* v_x_926_, lean_object* v_x_927_){
_start:
{
lean_object* v_res_928_; 
v_res_928_ = l_List_foldl___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_proj_spec__0(v_env_924_, v_x_925_, v_x_926_, v_x_927_);
lean_dec(v_x_927_);
lean_dec(v_x_925_);
lean_dec_ref(v_env_924_);
return v_res_928_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_proj___boxed(lean_object* v_env_929_, lean_object* v_x_930_, lean_object* v_x_931_){
_start:
{
lean_object* v_res_932_; 
v_res_932_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_proj(v_env_929_, v_x_930_, v_x_931_);
lean_dec(v_x_931_);
lean_dec(v_x_930_);
lean_dec_ref(v_env_929_);
return v_res_932_;
}
}
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_UnreachableBranches_Value_isLiteral(lean_object* v_x_933_){
_start:
{
if (lean_obj_tag(v_x_933_) == 2)
{
lean_object* v_vs_934_; lean_object* v___x_935_; lean_object* v___x_936_; uint8_t v___x_937_; 
v_vs_934_ = lean_ctor_get(v_x_933_, 1);
v___x_935_ = lean_unsigned_to_nat(0u);
v___x_936_ = lean_array_get_size(v_vs_934_);
v___x_937_ = lean_nat_dec_lt(v___x_935_, v___x_936_);
if (v___x_937_ == 0)
{
uint8_t v___x_938_; 
v___x_938_ = 1;
return v___x_938_;
}
else
{
if (v___x_937_ == 0)
{
return v___x_937_;
}
else
{
size_t v___x_939_; size_t v___x_940_; uint8_t v___x_941_; 
v___x_939_ = ((size_t)0ULL);
v___x_940_ = lean_usize_of_nat(v___x_936_);
v___x_941_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_isLiteral_spec__0(v_vs_934_, v___x_939_, v___x_940_);
if (v___x_941_ == 0)
{
return v___x_937_;
}
else
{
uint8_t v___x_942_; 
v___x_942_ = 0;
return v___x_942_;
}
}
}
}
else
{
uint8_t v___x_943_; 
v___x_943_ = 0;
return v___x_943_;
}
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_isLiteral_spec__0(lean_object* v_as_944_, size_t v_i_945_, size_t v_stop_946_){
_start:
{
uint8_t v___x_947_; 
v___x_947_ = lean_usize_dec_eq(v_i_945_, v_stop_946_);
if (v___x_947_ == 0)
{
lean_object* v___x_948_; uint8_t v___x_949_; 
v___x_948_ = lean_array_uget_borrowed(v_as_944_, v_i_945_);
v___x_949_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_isLiteral(v___x_948_);
if (v___x_949_ == 0)
{
uint8_t v___x_950_; 
v___x_950_ = 1;
return v___x_950_;
}
else
{
size_t v___x_951_; size_t v___x_952_; 
v___x_951_ = ((size_t)1ULL);
v___x_952_ = lean_usize_add(v_i_945_, v___x_951_);
v_i_945_ = v___x_952_;
goto _start;
}
}
else
{
uint8_t v___x_954_; 
v___x_954_ = 0;
return v___x_954_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_isLiteral_spec__0___boxed(lean_object* v_as_955_, lean_object* v_i_956_, lean_object* v_stop_957_){
_start:
{
size_t v_i_boxed_958_; size_t v_stop_boxed_959_; uint8_t v_res_960_; lean_object* v_r_961_; 
v_i_boxed_958_ = lean_unbox_usize(v_i_956_);
lean_dec(v_i_956_);
v_stop_boxed_959_ = lean_unbox_usize(v_stop_957_);
lean_dec(v_stop_957_);
v_res_960_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_isLiteral_spec__0(v_as_955_, v_i_boxed_958_, v_stop_boxed_959_);
lean_dec_ref(v_as_955_);
v_r_961_ = lean_box(v_res_960_);
return v_r_961_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_isLiteral___boxed(lean_object* v_x_962_){
_start:
{
uint8_t v_res_963_; lean_object* v_r_964_; 
v_res_963_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_isLiteral(v_x_962_);
lean_dec(v_x_962_);
v_r_964_ = lean_box(v_res_963_);
return v_r_964_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_getNatConstant_spec__0(lean_object* v_msg_965_){
_start:
{
lean_object* v___x_966_; lean_object* v___x_967_; 
v___x_966_ = lean_unsigned_to_nat(0u);
v___x_967_ = lean_panic_fn_borrowed(v___x_966_, v_msg_965_);
return v___x_967_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_getNatConstant___closed__2(void){
_start:
{
lean_object* v___x_970_; lean_object* v___x_971_; lean_object* v___x_972_; lean_object* v___x_973_; lean_object* v___x_974_; lean_object* v___x_975_; 
v___x_970_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_getNatConstant___closed__1));
v___x_971_ = lean_unsigned_to_nat(9u);
v___x_972_ = lean_unsigned_to_nat(271u);
v___x_973_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_getNatConstant___closed__0));
v___x_974_ = ((lean_object*)(l_Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor___closed__0));
v___x_975_ = l_mkPanicMessageWithDecl(v___x_974_, v___x_973_, v___x_972_, v___x_971_, v___x_970_);
return v___x_975_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_getNatConstant(lean_object* v_a_976_){
_start:
{
if (lean_obj_tag(v_a_976_) == 2)
{
lean_object* v_i_980_; 
v_i_980_ = lean_ctor_get(v_a_976_, 0);
if (lean_obj_tag(v_i_980_) == 1)
{
lean_object* v_pre_981_; 
v_pre_981_ = lean_ctor_get(v_i_980_, 0);
if (lean_obj_tag(v_pre_981_) == 1)
{
lean_object* v_pre_982_; 
v_pre_982_ = lean_ctor_get(v_pre_981_, 0);
if (lean_obj_tag(v_pre_982_) == 0)
{
lean_object* v_vs_983_; lean_object* v_str_984_; lean_object* v_str_985_; lean_object* v___x_986_; uint8_t v___x_987_; 
v_vs_983_ = lean_ctor_get(v_a_976_, 1);
v_str_984_ = lean_ctor_get(v_i_980_, 1);
v_str_985_ = lean_ctor_get(v_pre_981_, 1);
v___x_986_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_ofNat_goSmall___closed__0));
v___x_987_ = lean_string_dec_eq(v_str_985_, v___x_986_);
if (v___x_987_ == 0)
{
goto v___jp_977_;
}
else
{
lean_object* v___x_988_; uint8_t v___x_989_; 
v___x_988_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_ofNat_goSmall___closed__1));
v___x_989_ = lean_string_dec_eq(v_str_984_, v___x_988_);
if (v___x_989_ == 0)
{
lean_object* v___x_990_; uint8_t v___x_991_; 
v___x_990_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_ofNat_goSmall___closed__4));
v___x_991_ = lean_string_dec_eq(v_str_984_, v___x_990_);
if (v___x_991_ == 0)
{
goto v___jp_977_;
}
else
{
lean_object* v___x_992_; lean_object* v___x_993_; uint8_t v___x_994_; 
v___x_992_ = lean_array_get_size(v_vs_983_);
v___x_993_ = lean_unsigned_to_nat(1u);
v___x_994_ = lean_nat_dec_eq(v___x_992_, v___x_993_);
if (v___x_994_ == 0)
{
goto v___jp_977_;
}
else
{
lean_object* v___x_995_; lean_object* v___x_996_; lean_object* v___x_997_; lean_object* v___x_998_; 
v___x_995_ = lean_unsigned_to_nat(0u);
v___x_996_ = lean_array_fget_borrowed(v_vs_983_, v___x_995_);
v___x_997_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_getNatConstant(v___x_996_);
v___x_998_ = lean_nat_add(v___x_997_, v___x_993_);
lean_dec(v___x_997_);
return v___x_998_;
}
}
}
else
{
lean_object* v___x_999_; lean_object* v___x_1000_; uint8_t v___x_1001_; 
v___x_999_ = lean_array_get_size(v_vs_983_);
v___x_1000_ = lean_unsigned_to_nat(0u);
v___x_1001_ = lean_nat_dec_eq(v___x_999_, v___x_1000_);
if (v___x_1001_ == 0)
{
goto v___jp_977_;
}
else
{
return v___x_1000_;
}
}
}
}
else
{
goto v___jp_977_;
}
}
else
{
goto v___jp_977_;
}
}
else
{
goto v___jp_977_;
}
}
else
{
goto v___jp_977_;
}
v___jp_977_:
{
lean_object* v___x_978_; lean_object* v___x_979_; 
v___x_978_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_getNatConstant___closed__2, &l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_getNatConstant___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_getNatConstant___closed__2);
v___x_979_ = l_panic___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_getNatConstant_spec__0(v___x_978_);
return v___x_979_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_getNatConstant___boxed(lean_object* v_a_1002_){
_start:
{
lean_object* v_res_1003_; 
v_res_1003_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_getNatConstant(v_a_1002_);
lean_dec(v_a_1002_);
return v_res_1003_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go_spec__0___closed__0(void){
_start:
{
lean_object* v___x_1004_; 
v___x_1004_ = l_instMonadEIO___redArg();
return v___x_1004_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go_spec__0___closed__3(void){
_start:
{
lean_object* v___x_1007_; 
v___x_1007_ = l_Array_instInhabited___redArg();
return v___x_1007_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go_spec__0(lean_object* v_msg_1008_, lean_object* v___y_1009_, lean_object* v___y_1010_, lean_object* v___y_1011_, lean_object* v___y_1012_){
_start:
{
lean_object* v___x_1014_; lean_object* v___x_1015_; lean_object* v_toApplicative_1016_; lean_object* v___x_1018_; uint8_t v_isShared_1019_; uint8_t v_isSharedCheck_1051_; 
v___x_1014_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go_spec__0___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go_spec__0___closed__0);
v___x_1015_ = l_StateRefT_x27_instMonad___redArg(v___x_1014_);
v_toApplicative_1016_ = lean_ctor_get(v___x_1015_, 0);
v_isSharedCheck_1051_ = !lean_is_exclusive(v___x_1015_);
if (v_isSharedCheck_1051_ == 0)
{
lean_object* v_unused_1052_; 
v_unused_1052_ = lean_ctor_get(v___x_1015_, 1);
lean_dec(v_unused_1052_);
v___x_1018_ = v___x_1015_;
v_isShared_1019_ = v_isSharedCheck_1051_;
goto v_resetjp_1017_;
}
else
{
lean_inc(v_toApplicative_1016_);
lean_dec(v___x_1015_);
v___x_1018_ = lean_box(0);
v_isShared_1019_ = v_isSharedCheck_1051_;
goto v_resetjp_1017_;
}
v_resetjp_1017_:
{
lean_object* v_toFunctor_1020_; lean_object* v_toSeq_1021_; lean_object* v_toSeqLeft_1022_; lean_object* v_toSeqRight_1023_; lean_object* v___x_1025_; uint8_t v_isShared_1026_; uint8_t v_isSharedCheck_1049_; 
v_toFunctor_1020_ = lean_ctor_get(v_toApplicative_1016_, 0);
v_toSeq_1021_ = lean_ctor_get(v_toApplicative_1016_, 2);
v_toSeqLeft_1022_ = lean_ctor_get(v_toApplicative_1016_, 3);
v_toSeqRight_1023_ = lean_ctor_get(v_toApplicative_1016_, 4);
v_isSharedCheck_1049_ = !lean_is_exclusive(v_toApplicative_1016_);
if (v_isSharedCheck_1049_ == 0)
{
lean_object* v_unused_1050_; 
v_unused_1050_ = lean_ctor_get(v_toApplicative_1016_, 1);
lean_dec(v_unused_1050_);
v___x_1025_ = v_toApplicative_1016_;
v_isShared_1026_ = v_isSharedCheck_1049_;
goto v_resetjp_1024_;
}
else
{
lean_inc(v_toSeqRight_1023_);
lean_inc(v_toSeqLeft_1022_);
lean_inc(v_toSeq_1021_);
lean_inc(v_toFunctor_1020_);
lean_dec(v_toApplicative_1016_);
v___x_1025_ = lean_box(0);
v_isShared_1026_ = v_isSharedCheck_1049_;
goto v_resetjp_1024_;
}
v_resetjp_1024_:
{
lean_object* v___f_1027_; lean_object* v___f_1028_; lean_object* v___f_1029_; lean_object* v___f_1030_; lean_object* v___x_1031_; lean_object* v___f_1032_; lean_object* v___f_1033_; lean_object* v___f_1034_; lean_object* v___x_1036_; 
v___f_1027_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go_spec__0___closed__1));
v___f_1028_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go_spec__0___closed__2));
lean_inc_ref(v_toFunctor_1020_);
v___f_1029_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1029_, 0, v_toFunctor_1020_);
v___f_1030_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1030_, 0, v_toFunctor_1020_);
v___x_1031_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1031_, 0, v___f_1029_);
lean_ctor_set(v___x_1031_, 1, v___f_1030_);
v___f_1032_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1032_, 0, v_toSeqRight_1023_);
v___f_1033_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1033_, 0, v_toSeqLeft_1022_);
v___f_1034_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1034_, 0, v_toSeq_1021_);
if (v_isShared_1026_ == 0)
{
lean_ctor_set(v___x_1025_, 4, v___f_1032_);
lean_ctor_set(v___x_1025_, 3, v___f_1033_);
lean_ctor_set(v___x_1025_, 2, v___f_1034_);
lean_ctor_set(v___x_1025_, 1, v___f_1027_);
lean_ctor_set(v___x_1025_, 0, v___x_1031_);
v___x_1036_ = v___x_1025_;
goto v_reusejp_1035_;
}
else
{
lean_object* v_reuseFailAlloc_1048_; 
v_reuseFailAlloc_1048_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1048_, 0, v___x_1031_);
lean_ctor_set(v_reuseFailAlloc_1048_, 1, v___f_1027_);
lean_ctor_set(v_reuseFailAlloc_1048_, 2, v___f_1034_);
lean_ctor_set(v_reuseFailAlloc_1048_, 3, v___f_1033_);
lean_ctor_set(v_reuseFailAlloc_1048_, 4, v___f_1032_);
v___x_1036_ = v_reuseFailAlloc_1048_;
goto v_reusejp_1035_;
}
v_reusejp_1035_:
{
lean_object* v___x_1038_; 
if (v_isShared_1019_ == 0)
{
lean_ctor_set(v___x_1018_, 1, v___f_1028_);
lean_ctor_set(v___x_1018_, 0, v___x_1036_);
v___x_1038_ = v___x_1018_;
goto v_reusejp_1037_;
}
else
{
lean_object* v_reuseFailAlloc_1047_; 
v_reuseFailAlloc_1047_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1047_, 0, v___x_1036_);
lean_ctor_set(v_reuseFailAlloc_1047_, 1, v___f_1028_);
v___x_1038_ = v_reuseFailAlloc_1047_;
goto v_reusejp_1037_;
}
v_reusejp_1037_:
{
lean_object* v___x_1039_; lean_object* v___x_1040_; lean_object* v___x_1041_; lean_object* v___x_1042_; lean_object* v___x_1043_; lean_object* v___f_1044_; lean_object* v___x_1803__overap_1045_; lean_object* v___x_1046_; 
v___x_1039_ = l_StateRefT_x27_instMonad___redArg(v___x_1038_);
v___x_1040_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go_spec__0___closed__3, &l_panic___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go_spec__0___closed__3_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go_spec__0___closed__3);
v___x_1041_ = lean_box(0);
v___x_1042_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1042_, 0, v___x_1040_);
lean_ctor_set(v___x_1042_, 1, v___x_1041_);
v___x_1043_ = l_instInhabitedOfMonad___redArg(v___x_1039_, v___x_1042_);
v___f_1044_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1044_, 0, v___x_1043_);
v___x_1803__overap_1045_ = lean_panic_fn_borrowed(v___f_1044_, v_msg_1008_);
lean_dec_ref(v___f_1044_);
lean_inc(v___y_1012_);
lean_inc_ref(v___y_1011_);
lean_inc(v___y_1010_);
lean_inc_ref(v___y_1009_);
v___x_1046_ = lean_apply_5(v___x_1803__overap_1045_, v___y_1009_, v___y_1010_, v___y_1011_, v___y_1012_, lean_box(0));
return v___x_1046_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go_spec__0___boxed(lean_object* v_msg_1053_, lean_object* v___y_1054_, lean_object* v___y_1055_, lean_object* v___y_1056_, lean_object* v___y_1057_, lean_object* v___y_1058_){
_start:
{
lean_object* v_res_1059_; 
v_res_1059_ = l_panic___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go_spec__0(v_msg_1053_, v___y_1054_, v___y_1055_, v___y_1056_, v___y_1057_);
lean_dec(v___y_1057_);
lean_dec_ref(v___y_1056_);
lean_dec(v___y_1055_);
lean_dec_ref(v___y_1054_);
return v_res_1059_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go_spec__2(lean_object* v_as_1060_, size_t v_i_1061_, size_t v_stop_1062_, lean_object* v_b_1063_){
_start:
{
uint8_t v___x_1064_; 
v___x_1064_ = lean_usize_dec_eq(v_i_1061_, v_stop_1062_);
if (v___x_1064_ == 0)
{
lean_object* v___x_1065_; lean_object* v_fst_1066_; lean_object* v_snd_1067_; lean_object* v_fst_1068_; lean_object* v_snd_1069_; lean_object* v___x_1071_; uint8_t v_isShared_1072_; uint8_t v_isSharedCheck_1082_; 
v___x_1065_ = lean_array_uget_borrowed(v_as_1060_, v_i_1061_);
v_fst_1066_ = lean_ctor_get(v___x_1065_, 0);
v_snd_1067_ = lean_ctor_get(v___x_1065_, 1);
v_fst_1068_ = lean_ctor_get(v_b_1063_, 0);
v_snd_1069_ = lean_ctor_get(v_b_1063_, 1);
v_isSharedCheck_1082_ = !lean_is_exclusive(v_b_1063_);
if (v_isSharedCheck_1082_ == 0)
{
v___x_1071_ = v_b_1063_;
v_isShared_1072_ = v_isSharedCheck_1082_;
goto v_resetjp_1070_;
}
else
{
lean_inc(v_snd_1069_);
lean_inc(v_fst_1068_);
lean_dec(v_b_1063_);
v___x_1071_ = lean_box(0);
v_isShared_1072_ = v_isSharedCheck_1082_;
goto v_resetjp_1070_;
}
v_resetjp_1070_:
{
lean_object* v___x_1073_; lean_object* v___x_1074_; lean_object* v___x_1075_; lean_object* v___x_1077_; 
v___x_1073_ = l_Array_append___redArg(v_fst_1068_, v_fst_1066_);
lean_inc(v_snd_1067_);
v___x_1074_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1074_, 0, v_snd_1067_);
v___x_1075_ = lean_array_push(v_snd_1069_, v___x_1074_);
if (v_isShared_1072_ == 0)
{
lean_ctor_set(v___x_1071_, 1, v___x_1075_);
lean_ctor_set(v___x_1071_, 0, v___x_1073_);
v___x_1077_ = v___x_1071_;
goto v_reusejp_1076_;
}
else
{
lean_object* v_reuseFailAlloc_1081_; 
v_reuseFailAlloc_1081_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1081_, 0, v___x_1073_);
lean_ctor_set(v_reuseFailAlloc_1081_, 1, v___x_1075_);
v___x_1077_ = v_reuseFailAlloc_1081_;
goto v_reusejp_1076_;
}
v_reusejp_1076_:
{
size_t v___x_1078_; size_t v___x_1079_; 
v___x_1078_ = ((size_t)1ULL);
v___x_1079_ = lean_usize_add(v_i_1061_, v___x_1078_);
v_i_1061_ = v___x_1079_;
v_b_1063_ = v___x_1077_;
goto _start;
}
}
}
else
{
return v_b_1063_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go_spec__2___boxed(lean_object* v_as_1083_, lean_object* v_i_1084_, lean_object* v_stop_1085_, lean_object* v_b_1086_){
_start:
{
size_t v_i_boxed_1087_; size_t v_stop_boxed_1088_; lean_object* v_res_1089_; 
v_i_boxed_1087_ = lean_unbox_usize(v_i_1084_);
lean_dec(v_i_1084_);
v_stop_boxed_1088_ = lean_unbox_usize(v_stop_1085_);
lean_dec(v_stop_1085_);
v_res_1089_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go_spec__2(v_as_1083_, v_i_boxed_1087_, v_stop_boxed_1088_, v_b_1086_);
lean_dec_ref(v_as_1083_);
return v_res_1089_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go___closed__3(void){
_start:
{
lean_object* v___x_1094_; lean_object* v___x_1095_; lean_object* v___x_1096_; lean_object* v___x_1097_; lean_object* v___x_1098_; lean_object* v___x_1099_; 
v___x_1094_ = ((lean_object*)(l_Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor___closed__2));
v___x_1095_ = lean_unsigned_to_nat(65u);
v___x_1096_ = lean_unsigned_to_nat(258u);
v___x_1097_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go___closed__2));
v___x_1098_ = ((lean_object*)(l_Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor___closed__0));
v___x_1099_ = l_mkPanicMessageWithDecl(v___x_1098_, v___x_1097_, v___x_1096_, v___x_1095_, v___x_1094_);
return v___x_1099_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go___closed__7(void){
_start:
{
lean_object* v___x_1106_; lean_object* v___x_1107_; lean_object* v___x_1108_; lean_object* v___x_1109_; lean_object* v___x_1110_; lean_object* v___x_1111_; 
v___x_1106_ = ((lean_object*)(l_Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor___closed__2));
v___x_1107_ = lean_unsigned_to_nat(9u);
v___x_1108_ = lean_unsigned_to_nat(266u);
v___x_1109_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go___closed__2));
v___x_1110_ = ((lean_object*)(l_Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor___closed__0));
v___x_1111_ = l_mkPanicMessageWithDecl(v___x_1110_, v___x_1109_, v___x_1108_, v___x_1107_, v___x_1106_);
return v___x_1111_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go(lean_object* v_a_1112_, lean_object* v_a_1113_, lean_object* v_a_1114_, lean_object* v_a_1115_, lean_object* v_a_1116_){
_start:
{
lean_object* v___y_1119_; lean_object* v___y_1120_; lean_object* v___y_1121_; lean_object* v___y_1122_; lean_object* v___y_1123_; lean_object* v_fst_1124_; lean_object* v_snd_1125_; lean_object* v___y_1152_; lean_object* v___y_1153_; lean_object* v___y_1154_; lean_object* v___y_1155_; 
if (lean_obj_tag(v_a_1112_) == 2)
{
lean_object* v_i_1158_; lean_object* v_vs_1159_; lean_object* v___x_1161_; uint8_t v_isShared_1162_; uint8_t v_isSharedCheck_1279_; 
v_i_1158_ = lean_ctor_get(v_a_1112_, 0);
v_vs_1159_ = lean_ctor_get(v_a_1112_, 1);
v_isSharedCheck_1279_ = !lean_is_exclusive(v_a_1112_);
if (v_isSharedCheck_1279_ == 0)
{
v___x_1161_ = v_a_1112_;
v_isShared_1162_ = v_isSharedCheck_1279_;
goto v_resetjp_1160_;
}
else
{
lean_inc(v_vs_1159_);
lean_inc(v_i_1158_);
lean_dec(v_a_1112_);
v___x_1161_ = lean_box(0);
v_isShared_1162_ = v_isSharedCheck_1279_;
goto v_resetjp_1160_;
}
v_resetjp_1160_:
{
lean_object* v_ctorName_1164_; lean_object* v___y_1165_; lean_object* v___y_1166_; lean_object* v___y_1167_; lean_object* v___y_1168_; 
if (lean_obj_tag(v_i_1158_) == 1)
{
lean_object* v_pre_1201_; 
v_pre_1201_ = lean_ctor_get(v_i_1158_, 0);
if (lean_obj_tag(v_pre_1201_) == 1)
{
lean_object* v_pre_1202_; 
v_pre_1202_ = lean_ctor_get(v_pre_1201_, 0);
if (lean_obj_tag(v_pre_1202_) == 0)
{
lean_object* v_str_1203_; lean_object* v_str_1204_; lean_object* v___x_1205_; uint8_t v___x_1206_; 
v_str_1203_ = lean_ctor_get(v_i_1158_, 1);
v_str_1204_ = lean_ctor_get(v_pre_1201_, 1);
v___x_1205_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_ofNat_goSmall___closed__0));
v___x_1206_ = lean_string_dec_eq(v_str_1204_, v___x_1205_);
if (v___x_1206_ == 0)
{
v_ctorName_1164_ = v_i_1158_;
v___y_1165_ = v_a_1113_;
v___y_1166_ = v_a_1114_;
v___y_1167_ = v_a_1115_;
v___y_1168_ = v_a_1116_;
goto v___jp_1163_;
}
else
{
lean_object* v___x_1207_; uint8_t v___x_1208_; 
lean_inc_ref(v_str_1203_);
lean_inc(v_pre_1202_);
lean_dec_ref_known(v_i_1158_, 2);
v___x_1207_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_ofNat_goSmall___closed__1));
v___x_1208_ = lean_string_dec_eq(v_str_1203_, v___x_1207_);
if (v___x_1208_ == 0)
{
lean_object* v___x_1209_; uint8_t v___x_1210_; 
v___x_1209_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_ofNat_goSmall___closed__4));
v___x_1210_ = lean_string_dec_eq(v_str_1203_, v___x_1209_);
if (v___x_1210_ == 0)
{
lean_object* v___x_1211_; lean_object* v___x_1212_; 
v___x_1211_ = l_Lean_Name_str___override(v_pre_1202_, v___x_1205_);
v___x_1212_ = l_Lean_Name_str___override(v___x_1211_, v_str_1203_);
v_ctorName_1164_ = v___x_1212_;
v___y_1165_ = v_a_1113_;
v___y_1166_ = v_a_1114_;
v___y_1167_ = v_a_1115_;
v___y_1168_ = v_a_1116_;
goto v___jp_1163_;
}
else
{
lean_object* v___x_1213_; lean_object* v___x_1214_; uint8_t v___x_1215_; 
lean_dec_ref(v_str_1203_);
v___x_1213_ = lean_array_get_size(v_vs_1159_);
v___x_1214_ = lean_unsigned_to_nat(1u);
v___x_1215_ = lean_nat_dec_eq(v___x_1213_, v___x_1214_);
if (v___x_1215_ == 0)
{
lean_object* v___x_1216_; lean_object* v___x_1217_; 
v___x_1216_ = l_Lean_Name_str___override(v_pre_1202_, v___x_1205_);
v___x_1217_ = l_Lean_Name_str___override(v___x_1216_, v___x_1209_);
v_ctorName_1164_ = v___x_1217_;
v___y_1165_ = v_a_1113_;
v___y_1166_ = v_a_1114_;
v___y_1167_ = v_a_1115_;
v___y_1168_ = v_a_1116_;
goto v___jp_1163_;
}
else
{
lean_object* v___x_1218_; lean_object* v___x_1219_; lean_object* v___x_1220_; lean_object* v_val_1221_; uint8_t v___x_1222_; lean_object* v___x_1223_; lean_object* v___x_1224_; lean_object* v___x_1225_; lean_object* v___x_1226_; 
lean_del_object(v___x_1161_);
v___x_1218_ = lean_unsigned_to_nat(0u);
v___x_1219_ = lean_array_fget(v_vs_1159_, v___x_1218_);
lean_dec_ref(v_vs_1159_);
v___x_1220_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_getNatConstant(v___x_1219_);
lean_dec(v___x_1219_);
v_val_1221_ = lean_nat_add(v___x_1220_, v___x_1214_);
lean_dec(v___x_1220_);
v___x_1222_ = 0;
v___x_1223_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1223_, 0, v_val_1221_);
v___x_1224_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1224_, 0, v___x_1223_);
v___x_1225_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go___closed__1));
v___x_1226_ = l_Lean_Compiler_LCNF_mkAuxLetDecl(v___x_1222_, v___x_1224_, v___x_1225_, v_a_1113_, v_a_1114_, v_a_1115_, v_a_1116_);
if (lean_obj_tag(v___x_1226_) == 0)
{
lean_object* v_a_1227_; lean_object* v___x_1229_; uint8_t v_isShared_1230_; uint8_t v_isSharedCheck_1239_; 
v_a_1227_ = lean_ctor_get(v___x_1226_, 0);
v_isSharedCheck_1239_ = !lean_is_exclusive(v___x_1226_);
if (v_isSharedCheck_1239_ == 0)
{
v___x_1229_ = v___x_1226_;
v_isShared_1230_ = v_isSharedCheck_1239_;
goto v_resetjp_1228_;
}
else
{
lean_inc(v_a_1227_);
lean_dec(v___x_1226_);
v___x_1229_ = lean_box(0);
v_isShared_1230_ = v_isSharedCheck_1239_;
goto v_resetjp_1228_;
}
v_resetjp_1228_:
{
lean_object* v_fvarId_1231_; lean_object* v___x_1232_; lean_object* v___x_1233_; lean_object* v___x_1234_; lean_object* v___x_1235_; lean_object* v___x_1237_; 
v_fvarId_1231_ = lean_ctor_get(v_a_1227_, 0);
lean_inc(v_fvarId_1231_);
v___x_1232_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1232_, 0, v_a_1227_);
v___x_1233_ = lean_mk_empty_array_with_capacity(v___x_1214_);
v___x_1234_ = lean_array_push(v___x_1233_, v___x_1232_);
v___x_1235_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1235_, 0, v___x_1234_);
lean_ctor_set(v___x_1235_, 1, v_fvarId_1231_);
if (v_isShared_1230_ == 0)
{
lean_ctor_set(v___x_1229_, 0, v___x_1235_);
v___x_1237_ = v___x_1229_;
goto v_reusejp_1236_;
}
else
{
lean_object* v_reuseFailAlloc_1238_; 
v_reuseFailAlloc_1238_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1238_, 0, v___x_1235_);
v___x_1237_ = v_reuseFailAlloc_1238_;
goto v_reusejp_1236_;
}
v_reusejp_1236_:
{
return v___x_1237_;
}
}
}
else
{
lean_object* v_a_1240_; lean_object* v___x_1242_; uint8_t v_isShared_1243_; uint8_t v_isSharedCheck_1247_; 
v_a_1240_ = lean_ctor_get(v___x_1226_, 0);
v_isSharedCheck_1247_ = !lean_is_exclusive(v___x_1226_);
if (v_isSharedCheck_1247_ == 0)
{
v___x_1242_ = v___x_1226_;
v_isShared_1243_ = v_isSharedCheck_1247_;
goto v_resetjp_1241_;
}
else
{
lean_inc(v_a_1240_);
lean_dec(v___x_1226_);
v___x_1242_ = lean_box(0);
v_isShared_1243_ = v_isSharedCheck_1247_;
goto v_resetjp_1241_;
}
v_resetjp_1241_:
{
lean_object* v___x_1245_; 
if (v_isShared_1243_ == 0)
{
v___x_1245_ = v___x_1242_;
goto v_reusejp_1244_;
}
else
{
lean_object* v_reuseFailAlloc_1246_; 
v_reuseFailAlloc_1246_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1246_, 0, v_a_1240_);
v___x_1245_ = v_reuseFailAlloc_1246_;
goto v_reusejp_1244_;
}
v_reusejp_1244_:
{
return v___x_1245_;
}
}
}
}
}
}
else
{
lean_object* v___x_1248_; lean_object* v___x_1249_; uint8_t v___x_1250_; 
lean_dec_ref(v_str_1203_);
v___x_1248_ = lean_array_get_size(v_vs_1159_);
v___x_1249_ = lean_unsigned_to_nat(0u);
v___x_1250_ = lean_nat_dec_eq(v___x_1248_, v___x_1249_);
if (v___x_1250_ == 0)
{
lean_object* v___x_1251_; lean_object* v___x_1252_; 
v___x_1251_ = l_Lean_Name_str___override(v_pre_1202_, v___x_1205_);
v___x_1252_ = l_Lean_Name_str___override(v___x_1251_, v___x_1207_);
v_ctorName_1164_ = v___x_1252_;
v___y_1165_ = v_a_1113_;
v___y_1166_ = v_a_1114_;
v___y_1167_ = v_a_1115_;
v___y_1168_ = v_a_1116_;
goto v___jp_1163_;
}
else
{
uint8_t v___x_1253_; lean_object* v___x_1254_; lean_object* v___x_1255_; lean_object* v___x_1256_; 
lean_del_object(v___x_1161_);
lean_dec_ref(v_vs_1159_);
v___x_1253_ = 0;
v___x_1254_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go___closed__6));
v___x_1255_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go___closed__1));
v___x_1256_ = l_Lean_Compiler_LCNF_mkAuxLetDecl(v___x_1253_, v___x_1254_, v___x_1255_, v_a_1113_, v_a_1114_, v_a_1115_, v_a_1116_);
if (lean_obj_tag(v___x_1256_) == 0)
{
lean_object* v_a_1257_; lean_object* v___x_1259_; uint8_t v_isShared_1260_; uint8_t v_isSharedCheck_1270_; 
v_a_1257_ = lean_ctor_get(v___x_1256_, 0);
v_isSharedCheck_1270_ = !lean_is_exclusive(v___x_1256_);
if (v_isSharedCheck_1270_ == 0)
{
v___x_1259_ = v___x_1256_;
v_isShared_1260_ = v_isSharedCheck_1270_;
goto v_resetjp_1258_;
}
else
{
lean_inc(v_a_1257_);
lean_dec(v___x_1256_);
v___x_1259_ = lean_box(0);
v_isShared_1260_ = v_isSharedCheck_1270_;
goto v_resetjp_1258_;
}
v_resetjp_1258_:
{
lean_object* v_fvarId_1261_; lean_object* v___x_1262_; lean_object* v___x_1263_; lean_object* v___x_1264_; lean_object* v___x_1265_; lean_object* v___x_1266_; lean_object* v___x_1268_; 
v_fvarId_1261_ = lean_ctor_get(v_a_1257_, 0);
lean_inc(v_fvarId_1261_);
v___x_1262_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1262_, 0, v_a_1257_);
v___x_1263_ = lean_unsigned_to_nat(1u);
v___x_1264_ = lean_mk_empty_array_with_capacity(v___x_1263_);
v___x_1265_ = lean_array_push(v___x_1264_, v___x_1262_);
v___x_1266_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1266_, 0, v___x_1265_);
lean_ctor_set(v___x_1266_, 1, v_fvarId_1261_);
if (v_isShared_1260_ == 0)
{
lean_ctor_set(v___x_1259_, 0, v___x_1266_);
v___x_1268_ = v___x_1259_;
goto v_reusejp_1267_;
}
else
{
lean_object* v_reuseFailAlloc_1269_; 
v_reuseFailAlloc_1269_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1269_, 0, v___x_1266_);
v___x_1268_ = v_reuseFailAlloc_1269_;
goto v_reusejp_1267_;
}
v_reusejp_1267_:
{
return v___x_1268_;
}
}
}
else
{
lean_object* v_a_1271_; lean_object* v___x_1273_; uint8_t v_isShared_1274_; uint8_t v_isSharedCheck_1278_; 
v_a_1271_ = lean_ctor_get(v___x_1256_, 0);
v_isSharedCheck_1278_ = !lean_is_exclusive(v___x_1256_);
if (v_isSharedCheck_1278_ == 0)
{
v___x_1273_ = v___x_1256_;
v_isShared_1274_ = v_isSharedCheck_1278_;
goto v_resetjp_1272_;
}
else
{
lean_inc(v_a_1271_);
lean_dec(v___x_1256_);
v___x_1273_ = lean_box(0);
v_isShared_1274_ = v_isSharedCheck_1278_;
goto v_resetjp_1272_;
}
v_resetjp_1272_:
{
lean_object* v___x_1276_; 
if (v_isShared_1274_ == 0)
{
v___x_1276_ = v___x_1273_;
goto v_reusejp_1275_;
}
else
{
lean_object* v_reuseFailAlloc_1277_; 
v_reuseFailAlloc_1277_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1277_, 0, v_a_1271_);
v___x_1276_ = v_reuseFailAlloc_1277_;
goto v_reusejp_1275_;
}
v_reusejp_1275_:
{
return v___x_1276_;
}
}
}
}
}
}
}
else
{
v_ctorName_1164_ = v_i_1158_;
v___y_1165_ = v_a_1113_;
v___y_1166_ = v_a_1114_;
v___y_1167_ = v_a_1115_;
v___y_1168_ = v_a_1116_;
goto v___jp_1163_;
}
}
else
{
v_ctorName_1164_ = v_i_1158_;
v___y_1165_ = v_a_1113_;
v___y_1166_ = v_a_1114_;
v___y_1167_ = v_a_1115_;
v___y_1168_ = v_a_1116_;
goto v___jp_1163_;
}
}
else
{
v_ctorName_1164_ = v_i_1158_;
v___y_1165_ = v_a_1113_;
v___y_1166_ = v_a_1114_;
v___y_1167_ = v_a_1115_;
v___y_1168_ = v_a_1116_;
goto v___jp_1163_;
}
v___jp_1163_:
{
lean_object* v___x_1169_; lean_object* v_env_1170_; uint8_t v___x_1171_; lean_object* v___x_1172_; 
v___x_1169_ = lean_st_ref_get(v___y_1168_);
v_env_1170_ = lean_ctor_get(v___x_1169_, 0);
lean_inc_ref(v_env_1170_);
lean_dec(v___x_1169_);
v___x_1171_ = 0;
v___x_1172_ = l_Lean_Environment_find_x3f(v_env_1170_, v_ctorName_1164_, v___x_1171_);
lean_dec_ref(v_env_1170_);
if (lean_obj_tag(v___x_1172_) == 1)
{
lean_object* v_val_1173_; 
v_val_1173_ = lean_ctor_get(v___x_1172_, 0);
lean_inc(v_val_1173_);
lean_dec_ref_known(v___x_1172_, 1);
if (lean_obj_tag(v_val_1173_) == 6)
{
lean_object* v_val_1174_; size_t v_sz_1175_; size_t v___x_1176_; lean_object* v___x_1177_; 
v_val_1174_ = lean_ctor_get(v_val_1173_, 0);
lean_inc_ref(v_val_1174_);
lean_dec_ref_known(v_val_1173_, 1);
v_sz_1175_ = lean_array_size(v_vs_1159_);
v___x_1176_ = ((size_t)0ULL);
v___x_1177_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go_spec__1(v_sz_1175_, v___x_1176_, v_vs_1159_, v___y_1165_, v___y_1166_, v___y_1167_, v___y_1168_);
if (lean_obj_tag(v___x_1177_) == 0)
{
lean_object* v_a_1178_; lean_object* v_numParams_1179_; lean_object* v___x_1180_; lean_object* v___x_1181_; lean_object* v___x_1182_; lean_object* v___x_1183_; lean_object* v___x_1184_; uint8_t v___x_1185_; 
v_a_1178_ = lean_ctor_get(v___x_1177_, 0);
lean_inc(v_a_1178_);
lean_dec_ref_known(v___x_1177_, 1);
v_numParams_1179_ = lean_ctor_get(v_val_1174_, 3);
lean_inc(v_numParams_1179_);
lean_dec_ref(v_val_1174_);
v___x_1180_ = lean_unsigned_to_nat(0u);
v___x_1181_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go___closed__4));
v___x_1182_ = lean_box(0);
v___x_1183_ = lean_mk_array(v_numParams_1179_, v___x_1182_);
v___x_1184_ = lean_array_get_size(v_a_1178_);
v___x_1185_ = lean_nat_dec_lt(v___x_1180_, v___x_1184_);
if (v___x_1185_ == 0)
{
lean_dec(v_a_1178_);
lean_del_object(v___x_1161_);
v___y_1119_ = v___y_1167_;
v___y_1120_ = v___y_1166_;
v___y_1121_ = v_ctorName_1164_;
v___y_1122_ = v___y_1168_;
v___y_1123_ = v___y_1165_;
v_fst_1124_ = v___x_1181_;
v_snd_1125_ = v___x_1183_;
goto v___jp_1118_;
}
else
{
lean_object* v___x_1187_; 
if (v_isShared_1162_ == 0)
{
lean_ctor_set_tag(v___x_1161_, 0);
lean_ctor_set(v___x_1161_, 1, v___x_1183_);
lean_ctor_set(v___x_1161_, 0, v___x_1181_);
v___x_1187_ = v___x_1161_;
goto v_reusejp_1186_;
}
else
{
lean_object* v_reuseFailAlloc_1192_; 
v_reuseFailAlloc_1192_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1192_, 0, v___x_1181_);
lean_ctor_set(v_reuseFailAlloc_1192_, 1, v___x_1183_);
v___x_1187_ = v_reuseFailAlloc_1192_;
goto v_reusejp_1186_;
}
v_reusejp_1186_:
{
size_t v___x_1188_; lean_object* v___x_1189_; lean_object* v_fst_1190_; lean_object* v_snd_1191_; 
v___x_1188_ = lean_usize_of_nat(v___x_1184_);
v___x_1189_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go_spec__2(v_a_1178_, v___x_1176_, v___x_1188_, v___x_1187_);
lean_dec(v_a_1178_);
v_fst_1190_ = lean_ctor_get(v___x_1189_, 0);
lean_inc(v_fst_1190_);
v_snd_1191_ = lean_ctor_get(v___x_1189_, 1);
lean_inc(v_snd_1191_);
lean_dec_ref(v___x_1189_);
v___y_1119_ = v___y_1167_;
v___y_1120_ = v___y_1166_;
v___y_1121_ = v_ctorName_1164_;
v___y_1122_ = v___y_1168_;
v___y_1123_ = v___y_1165_;
v_fst_1124_ = v_fst_1190_;
v_snd_1125_ = v_snd_1191_;
goto v___jp_1118_;
}
}
}
else
{
lean_object* v_a_1193_; lean_object* v___x_1195_; uint8_t v_isShared_1196_; uint8_t v_isSharedCheck_1200_; 
lean_dec_ref(v_val_1174_);
lean_dec(v_ctorName_1164_);
lean_del_object(v___x_1161_);
v_a_1193_ = lean_ctor_get(v___x_1177_, 0);
v_isSharedCheck_1200_ = !lean_is_exclusive(v___x_1177_);
if (v_isSharedCheck_1200_ == 0)
{
v___x_1195_ = v___x_1177_;
v_isShared_1196_ = v_isSharedCheck_1200_;
goto v_resetjp_1194_;
}
else
{
lean_inc(v_a_1193_);
lean_dec(v___x_1177_);
v___x_1195_ = lean_box(0);
v_isShared_1196_ = v_isSharedCheck_1200_;
goto v_resetjp_1194_;
}
v_resetjp_1194_:
{
lean_object* v___x_1198_; 
if (v_isShared_1196_ == 0)
{
v___x_1198_ = v___x_1195_;
goto v_reusejp_1197_;
}
else
{
lean_object* v_reuseFailAlloc_1199_; 
v_reuseFailAlloc_1199_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1199_, 0, v_a_1193_);
v___x_1198_ = v_reuseFailAlloc_1199_;
goto v_reusejp_1197_;
}
v_reusejp_1197_:
{
return v___x_1198_;
}
}
}
}
else
{
lean_dec(v_val_1173_);
lean_dec(v_ctorName_1164_);
lean_del_object(v___x_1161_);
lean_dec_ref(v_vs_1159_);
v___y_1152_ = v___y_1165_;
v___y_1153_ = v___y_1166_;
v___y_1154_ = v___y_1167_;
v___y_1155_ = v___y_1168_;
goto v___jp_1151_;
}
}
else
{
lean_dec(v___x_1172_);
lean_dec(v_ctorName_1164_);
lean_del_object(v___x_1161_);
lean_dec_ref(v_vs_1159_);
v___y_1152_ = v___y_1165_;
v___y_1153_ = v___y_1166_;
v___y_1154_ = v___y_1167_;
v___y_1155_ = v___y_1168_;
goto v___jp_1151_;
}
}
}
}
else
{
lean_object* v___x_1280_; lean_object* v___x_1281_; 
lean_dec(v_a_1112_);
v___x_1280_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go___closed__7, &l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go___closed__7_once, _init_l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go___closed__7);
v___x_1281_ = l_panic___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go_spec__0(v___x_1280_, v_a_1113_, v_a_1114_, v_a_1115_, v_a_1116_);
return v___x_1281_;
}
v___jp_1118_:
{
uint8_t v___x_1126_; lean_object* v___x_1127_; lean_object* v___x_1128_; lean_object* v___x_1129_; lean_object* v___x_1130_; 
v___x_1126_ = 0;
v___x_1127_ = lean_box(0);
v___x_1128_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v___x_1128_, 0, v___y_1121_);
lean_ctor_set(v___x_1128_, 1, v___x_1127_);
lean_ctor_set(v___x_1128_, 2, v_snd_1125_);
v___x_1129_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go___closed__1));
v___x_1130_ = l_Lean_Compiler_LCNF_mkAuxLetDecl(v___x_1126_, v___x_1128_, v___x_1129_, v___y_1123_, v___y_1120_, v___y_1119_, v___y_1122_);
if (lean_obj_tag(v___x_1130_) == 0)
{
lean_object* v_a_1131_; lean_object* v___x_1133_; uint8_t v_isShared_1134_; uint8_t v_isSharedCheck_1142_; 
v_a_1131_ = lean_ctor_get(v___x_1130_, 0);
v_isSharedCheck_1142_ = !lean_is_exclusive(v___x_1130_);
if (v_isSharedCheck_1142_ == 0)
{
v___x_1133_ = v___x_1130_;
v_isShared_1134_ = v_isSharedCheck_1142_;
goto v_resetjp_1132_;
}
else
{
lean_inc(v_a_1131_);
lean_dec(v___x_1130_);
v___x_1133_ = lean_box(0);
v_isShared_1134_ = v_isSharedCheck_1142_;
goto v_resetjp_1132_;
}
v_resetjp_1132_:
{
lean_object* v_fvarId_1135_; lean_object* v___x_1136_; lean_object* v___x_1137_; lean_object* v___x_1138_; lean_object* v___x_1140_; 
v_fvarId_1135_ = lean_ctor_get(v_a_1131_, 0);
lean_inc(v_fvarId_1135_);
v___x_1136_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1136_, 0, v_a_1131_);
v___x_1137_ = lean_array_push(v_fst_1124_, v___x_1136_);
v___x_1138_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1138_, 0, v___x_1137_);
lean_ctor_set(v___x_1138_, 1, v_fvarId_1135_);
if (v_isShared_1134_ == 0)
{
lean_ctor_set(v___x_1133_, 0, v___x_1138_);
v___x_1140_ = v___x_1133_;
goto v_reusejp_1139_;
}
else
{
lean_object* v_reuseFailAlloc_1141_; 
v_reuseFailAlloc_1141_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1141_, 0, v___x_1138_);
v___x_1140_ = v_reuseFailAlloc_1141_;
goto v_reusejp_1139_;
}
v_reusejp_1139_:
{
return v___x_1140_;
}
}
}
else
{
lean_object* v_a_1143_; lean_object* v___x_1145_; uint8_t v_isShared_1146_; uint8_t v_isSharedCheck_1150_; 
lean_dec_ref(v_fst_1124_);
v_a_1143_ = lean_ctor_get(v___x_1130_, 0);
v_isSharedCheck_1150_ = !lean_is_exclusive(v___x_1130_);
if (v_isSharedCheck_1150_ == 0)
{
v___x_1145_ = v___x_1130_;
v_isShared_1146_ = v_isSharedCheck_1150_;
goto v_resetjp_1144_;
}
else
{
lean_inc(v_a_1143_);
lean_dec(v___x_1130_);
v___x_1145_ = lean_box(0);
v_isShared_1146_ = v_isSharedCheck_1150_;
goto v_resetjp_1144_;
}
v_resetjp_1144_:
{
lean_object* v___x_1148_; 
if (v_isShared_1146_ == 0)
{
v___x_1148_ = v___x_1145_;
goto v_reusejp_1147_;
}
else
{
lean_object* v_reuseFailAlloc_1149_; 
v_reuseFailAlloc_1149_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1149_, 0, v_a_1143_);
v___x_1148_ = v_reuseFailAlloc_1149_;
goto v_reusejp_1147_;
}
v_reusejp_1147_:
{
return v___x_1148_;
}
}
}
}
v___jp_1151_:
{
lean_object* v___x_1156_; lean_object* v___x_1157_; 
v___x_1156_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go___closed__3, &l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go___closed__3_once, _init_l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go___closed__3);
v___x_1157_ = l_panic___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go_spec__0(v___x_1156_, v___y_1152_, v___y_1153_, v___y_1154_, v___y_1155_);
return v___x_1157_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go_spec__1(size_t v_sz_1282_, size_t v_i_1283_, lean_object* v_bs_1284_, lean_object* v___y_1285_, lean_object* v___y_1286_, lean_object* v___y_1287_, lean_object* v___y_1288_){
_start:
{
uint8_t v___x_1290_; 
v___x_1290_ = lean_usize_dec_lt(v_i_1283_, v_sz_1282_);
if (v___x_1290_ == 0)
{
lean_object* v___x_1291_; 
v___x_1291_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1291_, 0, v_bs_1284_);
return v___x_1291_;
}
else
{
lean_object* v_v_1292_; lean_object* v___x_1293_; lean_object* v_bs_x27_1294_; lean_object* v___x_1295_; 
v_v_1292_ = lean_array_uget(v_bs_1284_, v_i_1283_);
v___x_1293_ = lean_unsigned_to_nat(0u);
v_bs_x27_1294_ = lean_array_uset(v_bs_1284_, v_i_1283_, v___x_1293_);
v___x_1295_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go(v_v_1292_, v___y_1285_, v___y_1286_, v___y_1287_, v___y_1288_);
if (lean_obj_tag(v___x_1295_) == 0)
{
lean_object* v_a_1296_; size_t v___x_1297_; size_t v___x_1298_; lean_object* v___x_1299_; 
v_a_1296_ = lean_ctor_get(v___x_1295_, 0);
lean_inc(v_a_1296_);
lean_dec_ref_known(v___x_1295_, 1);
v___x_1297_ = ((size_t)1ULL);
v___x_1298_ = lean_usize_add(v_i_1283_, v___x_1297_);
v___x_1299_ = lean_array_uset(v_bs_x27_1294_, v_i_1283_, v_a_1296_);
v_i_1283_ = v___x_1298_;
v_bs_1284_ = v___x_1299_;
goto _start;
}
else
{
lean_object* v_a_1301_; lean_object* v___x_1303_; uint8_t v_isShared_1304_; uint8_t v_isSharedCheck_1308_; 
lean_dec_ref(v_bs_x27_1294_);
v_a_1301_ = lean_ctor_get(v___x_1295_, 0);
v_isSharedCheck_1308_ = !lean_is_exclusive(v___x_1295_);
if (v_isSharedCheck_1308_ == 0)
{
v___x_1303_ = v___x_1295_;
v_isShared_1304_ = v_isSharedCheck_1308_;
goto v_resetjp_1302_;
}
else
{
lean_inc(v_a_1301_);
lean_dec(v___x_1295_);
v___x_1303_ = lean_box(0);
v_isShared_1304_ = v_isSharedCheck_1308_;
goto v_resetjp_1302_;
}
v_resetjp_1302_:
{
lean_object* v___x_1306_; 
if (v_isShared_1304_ == 0)
{
v___x_1306_ = v___x_1303_;
goto v_reusejp_1305_;
}
else
{
lean_object* v_reuseFailAlloc_1307_; 
v_reuseFailAlloc_1307_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1307_, 0, v_a_1301_);
v___x_1306_ = v_reuseFailAlloc_1307_;
goto v_reusejp_1305_;
}
v_reusejp_1305_:
{
return v___x_1306_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go_spec__1___boxed(lean_object* v_sz_1309_, lean_object* v_i_1310_, lean_object* v_bs_1311_, lean_object* v___y_1312_, lean_object* v___y_1313_, lean_object* v___y_1314_, lean_object* v___y_1315_, lean_object* v___y_1316_){
_start:
{
size_t v_sz_boxed_1317_; size_t v_i_boxed_1318_; lean_object* v_res_1319_; 
v_sz_boxed_1317_ = lean_unbox_usize(v_sz_1309_);
lean_dec(v_sz_1309_);
v_i_boxed_1318_ = lean_unbox_usize(v_i_1310_);
lean_dec(v_i_1310_);
v_res_1319_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go_spec__1(v_sz_boxed_1317_, v_i_boxed_1318_, v_bs_1311_, v___y_1312_, v___y_1313_, v___y_1314_, v___y_1315_);
lean_dec(v___y_1315_);
lean_dec_ref(v___y_1314_);
lean_dec(v___y_1313_);
lean_dec_ref(v___y_1312_);
return v_res_1319_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go___boxed(lean_object* v_a_1320_, lean_object* v_a_1321_, lean_object* v_a_1322_, lean_object* v_a_1323_, lean_object* v_a_1324_, lean_object* v_a_1325_){
_start:
{
lean_object* v_res_1326_; 
v_res_1326_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go(v_a_1320_, v_a_1321_, v_a_1322_, v_a_1323_, v_a_1324_);
lean_dec(v_a_1324_);
lean_dec_ref(v_a_1323_);
lean_dec(v_a_1322_);
lean_dec_ref(v_a_1321_);
return v_res_1326_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral(lean_object* v_v_1327_, lean_object* v_a_1328_, lean_object* v_a_1329_, lean_object* v_a_1330_, lean_object* v_a_1331_){
_start:
{
uint8_t v___x_1333_; 
v___x_1333_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_isLiteral(v_v_1327_);
if (v___x_1333_ == 0)
{
lean_object* v___x_1334_; lean_object* v___x_1335_; 
lean_dec(v_v_1327_);
v___x_1334_ = lean_box(0);
v___x_1335_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1335_, 0, v___x_1334_);
return v___x_1335_;
}
else
{
lean_object* v___x_1336_; 
v___x_1336_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go(v_v_1327_, v_a_1328_, v_a_1329_, v_a_1330_, v_a_1331_);
if (lean_obj_tag(v___x_1336_) == 0)
{
lean_object* v_a_1337_; lean_object* v___x_1339_; uint8_t v_isShared_1340_; uint8_t v_isSharedCheck_1345_; 
v_a_1337_ = lean_ctor_get(v___x_1336_, 0);
v_isSharedCheck_1345_ = !lean_is_exclusive(v___x_1336_);
if (v_isSharedCheck_1345_ == 0)
{
v___x_1339_ = v___x_1336_;
v_isShared_1340_ = v_isSharedCheck_1345_;
goto v_resetjp_1338_;
}
else
{
lean_inc(v_a_1337_);
lean_dec(v___x_1336_);
v___x_1339_ = lean_box(0);
v_isShared_1340_ = v_isSharedCheck_1345_;
goto v_resetjp_1338_;
}
v_resetjp_1338_:
{
lean_object* v___x_1341_; lean_object* v___x_1343_; 
v___x_1341_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1341_, 0, v_a_1337_);
if (v_isShared_1340_ == 0)
{
lean_ctor_set(v___x_1339_, 0, v___x_1341_);
v___x_1343_ = v___x_1339_;
goto v_reusejp_1342_;
}
else
{
lean_object* v_reuseFailAlloc_1344_; 
v_reuseFailAlloc_1344_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1344_, 0, v___x_1341_);
v___x_1343_ = v_reuseFailAlloc_1344_;
goto v_reusejp_1342_;
}
v_reusejp_1342_:
{
return v___x_1343_;
}
}
}
else
{
lean_object* v_a_1346_; lean_object* v___x_1348_; uint8_t v_isShared_1349_; uint8_t v_isSharedCheck_1353_; 
v_a_1346_ = lean_ctor_get(v___x_1336_, 0);
v_isSharedCheck_1353_ = !lean_is_exclusive(v___x_1336_);
if (v_isSharedCheck_1353_ == 0)
{
v___x_1348_ = v___x_1336_;
v_isShared_1349_ = v_isSharedCheck_1353_;
goto v_resetjp_1347_;
}
else
{
lean_inc(v_a_1346_);
lean_dec(v___x_1336_);
v___x_1348_ = lean_box(0);
v_isShared_1349_ = v_isSharedCheck_1353_;
goto v_resetjp_1347_;
}
v_resetjp_1347_:
{
lean_object* v___x_1351_; 
if (v_isShared_1349_ == 0)
{
v___x_1351_ = v___x_1348_;
goto v_reusejp_1350_;
}
else
{
lean_object* v_reuseFailAlloc_1352_; 
v_reuseFailAlloc_1352_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1352_, 0, v_a_1346_);
v___x_1351_ = v_reuseFailAlloc_1352_;
goto v_reusejp_1350_;
}
v_reusejp_1350_:
{
return v___x_1351_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral___boxed(lean_object* v_v_1354_, lean_object* v_a_1355_, lean_object* v_a_1356_, lean_object* v_a_1357_, lean_object* v_a_1358_, lean_object* v_a_1359_){
_start:
{
lean_object* v_res_1360_; 
v_res_1360_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral(v_v_1354_, v_a_1355_, v_a_1356_, v_a_1357_, v_a_1358_);
lean_dec(v_a_1358_);
lean_dec_ref(v_a_1357_);
lean_dec(v_a_1356_);
lean_dec_ref(v_a_1355_);
return v_res_1360_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_decLt(lean_object* v_a_1361_, lean_object* v_b_1362_){
_start:
{
lean_object* v_fst_1363_; lean_object* v_fst_1364_; uint8_t v___x_1365_; 
v_fst_1363_ = lean_ctor_get(v_a_1361_, 0);
v_fst_1364_ = lean_ctor_get(v_b_1362_, 0);
v___x_1365_ = l_Lean_Name_quickLt(v_fst_1363_, v_fst_1364_);
return v___x_1365_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_decLt___boxed(lean_object* v_a_1366_, lean_object* v_b_1367_){
_start:
{
uint8_t v_res_1368_; lean_object* v_r_1369_; 
v_res_1368_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_decLt(v_a_1366_, v_b_1367_);
lean_dec_ref(v_b_1367_);
lean_dec_ref(v_a_1366_);
v_r_1369_ = lean_box(v_res_1368_);
return v_r_1369_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_findAtSorted_x3f(lean_object* v_entries_1372_, lean_object* v_fid_1373_){
_start:
{
lean_object* v___x_1374_; lean_object* v___x_1375_; uint8_t v___x_1376_; 
v___x_1374_ = lean_unsigned_to_nat(0u);
v___x_1375_ = lean_array_get_size(v_entries_1372_);
v___x_1376_ = lean_nat_dec_lt(v___x_1374_, v___x_1375_);
if (v___x_1376_ == 0)
{
lean_object* v___x_1377_; 
lean_dec(v_fid_1373_);
v___x_1377_ = lean_box(0);
return v___x_1377_;
}
else
{
lean_object* v___x_1378_; lean_object* v___x_1379_; uint8_t v___x_1380_; 
v___x_1378_ = lean_unsigned_to_nat(1u);
v___x_1379_ = lean_nat_sub(v___x_1375_, v___x_1378_);
v___x_1380_ = lean_nat_dec_le(v___x_1374_, v___x_1379_);
if (v___x_1380_ == 0)
{
lean_object* v___x_1381_; 
lean_dec(v___x_1379_);
lean_dec(v_fid_1373_);
v___x_1381_ = lean_box(0);
return v___x_1381_;
}
else
{
lean_object* v___x_1382_; lean_object* v___x_1383_; lean_object* v___x_1384_; lean_object* v___x_1385_; lean_object* v___x_1386_; 
v___x_1382_ = lean_box(0);
v___x_1383_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1383_, 0, v_fid_1373_);
lean_ctor_set(v___x_1383_, 1, v___x_1382_);
v___x_1384_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_findAtSorted_x3f___closed__0));
v___x_1385_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_findAtSorted_x3f___closed__1));
v___x_1386_ = l_Array_binSearchAux___redArg(v___x_1384_, v___x_1385_, v_entries_1372_, v___x_1383_, v___x_1374_, v___x_1379_);
if (lean_obj_tag(v___x_1386_) == 0)
{
lean_object* v___x_1387_; 
v___x_1387_ = lean_box(0);
return v___x_1387_;
}
else
{
lean_object* v_val_1388_; lean_object* v___x_1390_; uint8_t v_isShared_1391_; uint8_t v_isSharedCheck_1396_; 
v_val_1388_ = lean_ctor_get(v___x_1386_, 0);
v_isSharedCheck_1396_ = !lean_is_exclusive(v___x_1386_);
if (v_isSharedCheck_1396_ == 0)
{
v___x_1390_ = v___x_1386_;
v_isShared_1391_ = v_isSharedCheck_1396_;
goto v_resetjp_1389_;
}
else
{
lean_inc(v_val_1388_);
lean_dec(v___x_1386_);
v___x_1390_ = lean_box(0);
v_isShared_1391_ = v_isSharedCheck_1396_;
goto v_resetjp_1389_;
}
v_resetjp_1389_:
{
lean_object* v_snd_1392_; lean_object* v___x_1394_; 
v_snd_1392_ = lean_ctor_get(v_val_1388_, 1);
lean_inc(v_snd_1392_);
lean_dec(v_val_1388_);
if (v_isShared_1391_ == 0)
{
lean_ctor_set(v___x_1390_, 0, v_snd_1392_);
v___x_1394_ = v___x_1390_;
goto v_reusejp_1393_;
}
else
{
lean_object* v_reuseFailAlloc_1395_; 
v_reuseFailAlloc_1395_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1395_, 0, v_snd_1392_);
v___x_1394_ = v_reuseFailAlloc_1395_;
goto v_reusejp_1393_;
}
v_reusejp_1393_:
{
return v___x_1394_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_findAtSorted_x3f___boxed(lean_object* v_entries_1397_, lean_object* v_fid_1398_){
_start:
{
lean_object* v_res_1399_; 
v_res_1399_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_findAtSorted_x3f(v_entries_1397_, v_fid_1398_);
lean_dec_ref(v_entries_1397_);
return v_res_1399_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__0_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_(lean_object* v_es_1400_){
_start:
{
lean_object* v___x_1401_; 
v___x_1401_ = lean_array_mk(v_es_1400_);
return v___x_1401_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0_spec__0_spec__1___redArg(lean_object* v_keys_1402_, lean_object* v_i_1403_, lean_object* v_k_1404_){
_start:
{
lean_object* v___x_1405_; uint8_t v___x_1406_; 
v___x_1405_ = lean_array_get_size(v_keys_1402_);
v___x_1406_ = lean_nat_dec_lt(v_i_1403_, v___x_1405_);
if (v___x_1406_ == 0)
{
lean_dec(v_i_1403_);
return v___x_1406_;
}
else
{
lean_object* v_k_x27_1407_; uint8_t v___x_1408_; 
v_k_x27_1407_ = lean_array_fget_borrowed(v_keys_1402_, v_i_1403_);
v___x_1408_ = lean_name_eq(v_k_1404_, v_k_x27_1407_);
if (v___x_1408_ == 0)
{
lean_object* v___x_1409_; lean_object* v___x_1410_; 
v___x_1409_ = lean_unsigned_to_nat(1u);
v___x_1410_ = lean_nat_add(v_i_1403_, v___x_1409_);
lean_dec(v_i_1403_);
v_i_1403_ = v___x_1410_;
goto _start;
}
else
{
lean_dec(v_i_1403_);
return v___x_1406_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_1412_, lean_object* v_i_1413_, lean_object* v_k_1414_){
_start:
{
uint8_t v_res_1415_; lean_object* v_r_1416_; 
v_res_1415_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0_spec__0_spec__1___redArg(v_keys_1412_, v_i_1413_, v_k_1414_);
lean_dec(v_k_1414_);
lean_dec_ref(v_keys_1412_);
v_r_1416_ = lean_box(v_res_1415_);
return v_r_1416_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0_spec__0___redArg(lean_object* v_x_1417_, size_t v_x_1418_, lean_object* v_x_1419_){
_start:
{
if (lean_obj_tag(v_x_1417_) == 0)
{
lean_object* v_es_1420_; lean_object* v___x_1421_; size_t v___x_1422_; size_t v___x_1423_; lean_object* v_j_1424_; lean_object* v___x_1425_; 
v_es_1420_ = lean_ctor_get(v_x_1417_, 0);
v___x_1421_ = lean_box(2);
v___x_1422_ = ((size_t)31ULL);
v___x_1423_ = lean_usize_land(v_x_1418_, v___x_1422_);
v_j_1424_ = lean_usize_to_nat(v___x_1423_);
v___x_1425_ = lean_array_get_borrowed(v___x_1421_, v_es_1420_, v_j_1424_);
lean_dec(v_j_1424_);
switch(lean_obj_tag(v___x_1425_))
{
case 0:
{
lean_object* v_key_1426_; uint8_t v___x_1427_; 
v_key_1426_ = lean_ctor_get(v___x_1425_, 0);
v___x_1427_ = lean_name_eq(v_x_1419_, v_key_1426_);
return v___x_1427_;
}
case 1:
{
lean_object* v_node_1428_; size_t v___x_1429_; size_t v___x_1430_; 
v_node_1428_ = lean_ctor_get(v___x_1425_, 0);
v___x_1429_ = ((size_t)5ULL);
v___x_1430_ = lean_usize_shift_right(v_x_1418_, v___x_1429_);
v_x_1417_ = v_node_1428_;
v_x_1418_ = v___x_1430_;
goto _start;
}
default: 
{
uint8_t v___x_1432_; 
v___x_1432_ = 0;
return v___x_1432_;
}
}
}
else
{
lean_object* v_ks_1433_; lean_object* v___x_1434_; uint8_t v___x_1435_; 
v_ks_1433_ = lean_ctor_get(v_x_1417_, 0);
v___x_1434_ = lean_unsigned_to_nat(0u);
v___x_1435_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0_spec__0_spec__1___redArg(v_ks_1433_, v___x_1434_, v_x_1419_);
return v___x_1435_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0_spec__0___redArg___boxed(lean_object* v_x_1436_, lean_object* v_x_1437_, lean_object* v_x_1438_){
_start:
{
size_t v_x_1145__boxed_1439_; uint8_t v_res_1440_; lean_object* v_r_1441_; 
v_x_1145__boxed_1439_ = lean_unbox_usize(v_x_1437_);
lean_dec(v_x_1437_);
v_res_1440_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0_spec__0___redArg(v_x_1436_, v_x_1145__boxed_1439_, v_x_1438_);
lean_dec(v_x_1438_);
lean_dec_ref(v_x_1436_);
v_r_1441_ = lean_box(v_res_1440_);
return v_r_1441_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0___redArg(lean_object* v_x_1442_, lean_object* v_x_1443_){
_start:
{
uint64_t v___y_1445_; 
if (lean_obj_tag(v_x_1443_) == 0)
{
uint64_t v___x_1448_; 
v___x_1448_ = 1723ULL;
v___y_1445_ = v___x_1448_;
goto v___jp_1444_;
}
else
{
uint64_t v_hash_1449_; 
v_hash_1449_ = lean_ctor_get_uint64(v_x_1443_, sizeof(void*)*2);
v___y_1445_ = v_hash_1449_;
goto v___jp_1444_;
}
v___jp_1444_:
{
size_t v___x_1446_; uint8_t v___x_1447_; 
v___x_1446_ = lean_uint64_to_usize(v___y_1445_);
v___x_1447_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0_spec__0___redArg(v_x_1442_, v___x_1446_, v_x_1443_);
return v___x_1447_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0___redArg___boxed(lean_object* v_x_1450_, lean_object* v_x_1451_){
_start:
{
uint8_t v_res_1452_; lean_object* v_r_1453_; 
v_res_1452_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0___redArg(v_x_1450_, v_x_1451_);
lean_dec(v_x_1451_);
lean_dec_ref(v_x_1450_);
v_r_1453_ = lean_box(v_res_1452_);
return v_r_1453_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__1_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_(lean_object* v_x1_1454_, lean_object* v_x2_1455_){
_start:
{
lean_object* v_fst_1456_; uint8_t v___x_1457_; 
v_fst_1456_ = lean_ctor_get(v_x2_1455_, 0);
v___x_1457_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0___redArg(v_x1_1454_, v_fst_1456_);
if (v___x_1457_ == 0)
{
uint8_t v___x_1458_; 
v___x_1458_ = 1;
return v___x_1458_;
}
else
{
uint8_t v___x_1459_; 
v___x_1459_ = 0;
return v___x_1459_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__1_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2____boxed(lean_object* v_x1_1460_, lean_object* v_x2_1461_){
_start:
{
uint8_t v_res_1462_; lean_object* v_r_1463_; 
v_res_1462_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__1_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_(v_x1_1460_, v_x2_1461_);
lean_dec_ref(v_x2_1461_);
lean_dec_ref(v_x1_1460_);
v_r_1463_ = lean_box(v_res_1462_);
return v_r_1463_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7_spec__11___redArg(lean_object* v_f_1464_, lean_object* v_keys_1465_, lean_object* v_vals_1466_, lean_object* v_i_1467_, lean_object* v_acc_1468_){
_start:
{
lean_object* v___x_1469_; uint8_t v___x_1470_; 
v___x_1469_ = lean_array_get_size(v_keys_1465_);
v___x_1470_ = lean_nat_dec_lt(v_i_1467_, v___x_1469_);
if (v___x_1470_ == 0)
{
lean_dec(v_i_1467_);
lean_dec(v_f_1464_);
return v_acc_1468_;
}
else
{
lean_object* v_k_1471_; lean_object* v_v_1472_; lean_object* v___x_1473_; lean_object* v___x_1474_; lean_object* v___x_1475_; 
v_k_1471_ = lean_array_fget_borrowed(v_keys_1465_, v_i_1467_);
v_v_1472_ = lean_array_fget_borrowed(v_vals_1466_, v_i_1467_);
lean_inc(v_f_1464_);
lean_inc(v_v_1472_);
lean_inc(v_k_1471_);
v___x_1473_ = lean_apply_3(v_f_1464_, v_acc_1468_, v_k_1471_, v_v_1472_);
v___x_1474_ = lean_unsigned_to_nat(1u);
v___x_1475_ = lean_nat_add(v_i_1467_, v___x_1474_);
lean_dec(v_i_1467_);
v_i_1467_ = v___x_1475_;
v_acc_1468_ = v___x_1473_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7_spec__11___redArg___boxed(lean_object* v_f_1477_, lean_object* v_keys_1478_, lean_object* v_vals_1479_, lean_object* v_i_1480_, lean_object* v_acc_1481_){
_start:
{
lean_object* v_res_1482_; 
v_res_1482_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7_spec__11___redArg(v_f_1477_, v_keys_1478_, v_vals_1479_, v_i_1480_, v_acc_1481_);
lean_dec_ref(v_vals_1479_);
lean_dec_ref(v_keys_1478_);
return v_res_1482_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7_spec__10___redArg(lean_object* v_f_1483_, lean_object* v_as_1484_, size_t v_i_1485_, size_t v_stop_1486_, lean_object* v_b_1487_){
_start:
{
lean_object* v___y_1489_; uint8_t v___x_1493_; 
v___x_1493_ = lean_usize_dec_eq(v_i_1485_, v_stop_1486_);
if (v___x_1493_ == 0)
{
lean_object* v___x_1494_; 
v___x_1494_ = lean_array_uget_borrowed(v_as_1484_, v_i_1485_);
switch(lean_obj_tag(v___x_1494_))
{
case 0:
{
lean_object* v_key_1495_; lean_object* v_val_1496_; lean_object* v___x_1497_; 
v_key_1495_ = lean_ctor_get(v___x_1494_, 0);
v_val_1496_ = lean_ctor_get(v___x_1494_, 1);
lean_inc(v_f_1483_);
lean_inc(v_val_1496_);
lean_inc(v_key_1495_);
v___x_1497_ = lean_apply_3(v_f_1483_, v_b_1487_, v_key_1495_, v_val_1496_);
v___y_1489_ = v___x_1497_;
goto v___jp_1488_;
}
case 1:
{
lean_object* v_node_1498_; lean_object* v___x_1499_; 
v_node_1498_ = lean_ctor_get(v___x_1494_, 0);
lean_inc(v_f_1483_);
v___x_1499_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7___redArg(v_f_1483_, v_node_1498_, v_b_1487_);
v___y_1489_ = v___x_1499_;
goto v___jp_1488_;
}
default: 
{
v___y_1489_ = v_b_1487_;
goto v___jp_1488_;
}
}
}
else
{
lean_dec(v_f_1483_);
return v_b_1487_;
}
v___jp_1488_:
{
size_t v___x_1490_; size_t v___x_1491_; 
v___x_1490_ = ((size_t)1ULL);
v___x_1491_ = lean_usize_add(v_i_1485_, v___x_1490_);
v_i_1485_ = v___x_1491_;
v_b_1487_ = v___y_1489_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7___redArg(lean_object* v_f_1500_, lean_object* v_x_1501_, lean_object* v_x_1502_){
_start:
{
if (lean_obj_tag(v_x_1501_) == 0)
{
lean_object* v_es_1503_; lean_object* v___x_1504_; lean_object* v___x_1505_; uint8_t v___x_1506_; 
v_es_1503_ = lean_ctor_get(v_x_1501_, 0);
v___x_1504_ = lean_unsigned_to_nat(0u);
v___x_1505_ = lean_array_get_size(v_es_1503_);
v___x_1506_ = lean_nat_dec_lt(v___x_1504_, v___x_1505_);
if (v___x_1506_ == 0)
{
lean_dec(v_f_1500_);
return v_x_1502_;
}
else
{
size_t v___x_1507_; size_t v___x_1508_; lean_object* v___x_1509_; 
v___x_1507_ = ((size_t)0ULL);
v___x_1508_ = lean_usize_of_nat(v___x_1505_);
v___x_1509_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7_spec__10___redArg(v_f_1500_, v_es_1503_, v___x_1507_, v___x_1508_, v_x_1502_);
return v___x_1509_;
}
}
else
{
lean_object* v_ks_1510_; lean_object* v_vs_1511_; lean_object* v___x_1512_; lean_object* v___x_1513_; 
v_ks_1510_ = lean_ctor_get(v_x_1501_, 0);
v_vs_1511_ = lean_ctor_get(v_x_1501_, 1);
v___x_1512_ = lean_unsigned_to_nat(0u);
v___x_1513_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7_spec__11___redArg(v_f_1500_, v_ks_1510_, v_vs_1511_, v___x_1512_, v_x_1502_);
return v___x_1513_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7___redArg___boxed(lean_object* v_f_1514_, lean_object* v_x_1515_, lean_object* v_x_1516_){
_start:
{
lean_object* v_res_1517_; 
v_res_1517_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7___redArg(v_f_1514_, v_x_1515_, v_x_1516_);
lean_dec_ref(v_x_1515_);
return v_res_1517_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7_spec__10___redArg___boxed(lean_object* v_f_1518_, lean_object* v_as_1519_, lean_object* v_i_1520_, lean_object* v_stop_1521_, lean_object* v_b_1522_){
_start:
{
size_t v_i_boxed_1523_; size_t v_stop_boxed_1524_; lean_object* v_res_1525_; 
v_i_boxed_1523_ = lean_unbox_usize(v_i_1520_);
lean_dec(v_i_1520_);
v_stop_boxed_1524_ = lean_unbox_usize(v_stop_1521_);
lean_dec(v_stop_1521_);
v_res_1525_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7_spec__10___redArg(v_f_1518_, v_as_1519_, v_i_boxed_1523_, v_stop_boxed_1524_, v_b_1522_);
lean_dec_ref(v_as_1519_);
return v_res_1525_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2___redArg___lam__0(lean_object* v_f_1526_, lean_object* v_x1_1527_, lean_object* v_x2_1528_, lean_object* v_x3_1529_){
_start:
{
lean_object* v___x_1530_; 
v___x_1530_ = lean_apply_3(v_f_1526_, v_x1_1527_, v_x2_1528_, v_x3_1529_);
return v___x_1530_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2___redArg(lean_object* v_map_1531_, lean_object* v_f_1532_, lean_object* v_init_1533_){
_start:
{
lean_object* v___f_1534_; lean_object* v___x_1535_; 
v___f_1534_ = lean_alloc_closure((void*)(l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2___redArg___lam__0), 4, 1);
lean_closure_set(v___f_1534_, 0, v_f_1532_);
v___x_1535_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7___redArg(v___f_1534_, v_map_1531_, v_init_1533_);
return v___x_1535_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2___redArg___boxed(lean_object* v_map_1536_, lean_object* v_f_1537_, lean_object* v_init_1538_){
_start:
{
lean_object* v_res_1539_; 
v_res_1539_ = l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2___redArg(v_map_1536_, v_f_1537_, v_init_1538_);
lean_dec_ref(v_map_1536_);
return v_res_1539_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1___redArg___lam__0(lean_object* v_ps_1540_, lean_object* v_k_1541_, lean_object* v_v_1542_){
_start:
{
lean_object* v___x_1543_; lean_object* v___x_1544_; 
v___x_1543_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1543_, 0, v_k_1541_);
lean_ctor_set(v___x_1543_, 1, v_v_1542_);
v___x_1544_ = lean_array_push(v_ps_1540_, v___x_1543_);
return v___x_1544_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1___redArg(lean_object* v_m_1548_){
_start:
{
lean_object* v___f_1549_; lean_object* v___x_1550_; lean_object* v___x_1551_; 
v___f_1549_ = ((lean_object*)(l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1___redArg___closed__0));
v___x_1550_ = ((lean_object*)(l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1___redArg___closed__1));
v___x_1551_ = l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2___redArg(v_m_1548_, v___f_1549_, v___x_1550_);
return v___x_1551_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1___redArg___boxed(lean_object* v_m_1552_){
_start:
{
lean_object* v_res_1553_; 
v_res_1553_ = l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1___redArg(v_m_1552_);
lean_dec_ref(v_m_1552_);
return v_res_1553_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__2___redArg___lam__0(lean_object* v___y_1554_, lean_object* v___y_1555_){
_start:
{
lean_object* v_fst_1556_; lean_object* v_fst_1557_; uint8_t v___x_1558_; 
v_fst_1556_ = lean_ctor_get(v___y_1554_, 0);
v_fst_1557_ = lean_ctor_get(v___y_1555_, 0);
v___x_1558_ = l_Lean_Name_quickLt(v_fst_1556_, v_fst_1557_);
return v___x_1558_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__2___redArg___lam__0___boxed(lean_object* v___y_1559_, lean_object* v___y_1560_){
_start:
{
uint8_t v_res_1561_; lean_object* v_r_1562_; 
v_res_1561_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__2___redArg___lam__0(v___y_1559_, v___y_1560_);
lean_dec_ref(v___y_1560_);
lean_dec_ref(v___y_1559_);
v_r_1562_ = lean_box(v_res_1561_);
return v_r_1562_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__2_spec__4___redArg(lean_object* v_hi_1563_, lean_object* v_pivot_1564_, lean_object* v_as_1565_, lean_object* v_i_1566_, lean_object* v_k_1567_){
_start:
{
uint8_t v___x_1568_; 
v___x_1568_ = lean_nat_dec_lt(v_k_1567_, v_hi_1563_);
if (v___x_1568_ == 0)
{
lean_object* v___x_1569_; lean_object* v___x_1570_; 
lean_dec(v_k_1567_);
v___x_1569_ = lean_array_fswap(v_as_1565_, v_i_1566_, v_hi_1563_);
v___x_1570_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1570_, 0, v_i_1566_);
lean_ctor_set(v___x_1570_, 1, v___x_1569_);
return v___x_1570_;
}
else
{
lean_object* v___x_1571_; lean_object* v_fst_1572_; lean_object* v_fst_1573_; uint8_t v___x_1574_; 
v___x_1571_ = lean_array_fget_borrowed(v_as_1565_, v_k_1567_);
v_fst_1572_ = lean_ctor_get(v___x_1571_, 0);
v_fst_1573_ = lean_ctor_get(v_pivot_1564_, 0);
v___x_1574_ = l_Lean_Name_quickLt(v_fst_1572_, v_fst_1573_);
if (v___x_1574_ == 0)
{
lean_object* v___x_1575_; lean_object* v___x_1576_; 
v___x_1575_ = lean_unsigned_to_nat(1u);
v___x_1576_ = lean_nat_add(v_k_1567_, v___x_1575_);
lean_dec(v_k_1567_);
v_k_1567_ = v___x_1576_;
goto _start;
}
else
{
lean_object* v___x_1578_; lean_object* v___x_1579_; lean_object* v___x_1580_; lean_object* v___x_1581_; 
v___x_1578_ = lean_array_fswap(v_as_1565_, v_i_1566_, v_k_1567_);
v___x_1579_ = lean_unsigned_to_nat(1u);
v___x_1580_ = lean_nat_add(v_i_1566_, v___x_1579_);
lean_dec(v_i_1566_);
v___x_1581_ = lean_nat_add(v_k_1567_, v___x_1579_);
lean_dec(v_k_1567_);
v_as_1565_ = v___x_1578_;
v_i_1566_ = v___x_1580_;
v_k_1567_ = v___x_1581_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__2_spec__4___redArg___boxed(lean_object* v_hi_1583_, lean_object* v_pivot_1584_, lean_object* v_as_1585_, lean_object* v_i_1586_, lean_object* v_k_1587_){
_start:
{
lean_object* v_res_1588_; 
v_res_1588_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__2_spec__4___redArg(v_hi_1583_, v_pivot_1584_, v_as_1585_, v_i_1586_, v_k_1587_);
lean_dec_ref(v_pivot_1584_);
lean_dec(v_hi_1583_);
return v_res_1588_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__2___redArg(lean_object* v_n_1589_, lean_object* v_as_1590_, lean_object* v_lo_1591_, lean_object* v_hi_1592_){
_start:
{
lean_object* v___y_1594_; uint8_t v___x_1604_; 
v___x_1604_ = lean_nat_dec_lt(v_lo_1591_, v_hi_1592_);
if (v___x_1604_ == 0)
{
lean_dec(v_lo_1591_);
return v_as_1590_;
}
else
{
lean_object* v___x_1605_; lean_object* v___x_1606_; lean_object* v_mid_1607_; lean_object* v___y_1609_; lean_object* v___y_1615_; lean_object* v___x_1620_; lean_object* v___x_1621_; uint8_t v___x_1622_; 
v___x_1605_ = lean_nat_add(v_lo_1591_, v_hi_1592_);
v___x_1606_ = lean_unsigned_to_nat(1u);
v_mid_1607_ = lean_nat_shiftr(v___x_1605_, v___x_1606_);
lean_dec(v___x_1605_);
v___x_1620_ = lean_array_fget_borrowed(v_as_1590_, v_mid_1607_);
v___x_1621_ = lean_array_fget_borrowed(v_as_1590_, v_lo_1591_);
v___x_1622_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__2___redArg___lam__0(v___x_1620_, v___x_1621_);
if (v___x_1622_ == 0)
{
v___y_1615_ = v_as_1590_;
goto v___jp_1614_;
}
else
{
lean_object* v___x_1623_; 
v___x_1623_ = lean_array_fswap(v_as_1590_, v_lo_1591_, v_mid_1607_);
v___y_1615_ = v___x_1623_;
goto v___jp_1614_;
}
v___jp_1608_:
{
lean_object* v___x_1610_; lean_object* v___x_1611_; uint8_t v___x_1612_; 
v___x_1610_ = lean_array_fget_borrowed(v___y_1609_, v_mid_1607_);
v___x_1611_ = lean_array_fget_borrowed(v___y_1609_, v_hi_1592_);
v___x_1612_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__2___redArg___lam__0(v___x_1610_, v___x_1611_);
if (v___x_1612_ == 0)
{
lean_dec(v_mid_1607_);
v___y_1594_ = v___y_1609_;
goto v___jp_1593_;
}
else
{
lean_object* v___x_1613_; 
v___x_1613_ = lean_array_fswap(v___y_1609_, v_mid_1607_, v_hi_1592_);
lean_dec(v_mid_1607_);
v___y_1594_ = v___x_1613_;
goto v___jp_1593_;
}
}
v___jp_1614_:
{
lean_object* v___x_1616_; lean_object* v___x_1617_; uint8_t v___x_1618_; 
v___x_1616_ = lean_array_fget_borrowed(v___y_1615_, v_hi_1592_);
v___x_1617_ = lean_array_fget_borrowed(v___y_1615_, v_lo_1591_);
v___x_1618_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__2___redArg___lam__0(v___x_1616_, v___x_1617_);
if (v___x_1618_ == 0)
{
v___y_1609_ = v___y_1615_;
goto v___jp_1608_;
}
else
{
lean_object* v___x_1619_; 
v___x_1619_ = lean_array_fswap(v___y_1615_, v_lo_1591_, v_hi_1592_);
v___y_1609_ = v___x_1619_;
goto v___jp_1608_;
}
}
}
v___jp_1593_:
{
lean_object* v_pivot_1595_; lean_object* v___x_1596_; lean_object* v_fst_1597_; lean_object* v_snd_1598_; uint8_t v___x_1599_; 
v_pivot_1595_ = lean_array_fget(v___y_1594_, v_hi_1592_);
lean_inc_n(v_lo_1591_, 2);
v___x_1596_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__2_spec__4___redArg(v_hi_1592_, v_pivot_1595_, v___y_1594_, v_lo_1591_, v_lo_1591_);
lean_dec(v_pivot_1595_);
v_fst_1597_ = lean_ctor_get(v___x_1596_, 0);
lean_inc(v_fst_1597_);
v_snd_1598_ = lean_ctor_get(v___x_1596_, 1);
lean_inc(v_snd_1598_);
lean_dec_ref(v___x_1596_);
v___x_1599_ = lean_nat_dec_le(v_hi_1592_, v_fst_1597_);
if (v___x_1599_ == 0)
{
lean_object* v___x_1600_; lean_object* v___x_1601_; lean_object* v___x_1602_; 
v___x_1600_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__2___redArg(v_n_1589_, v_snd_1598_, v_lo_1591_, v_fst_1597_);
v___x_1601_ = lean_unsigned_to_nat(1u);
v___x_1602_ = lean_nat_add(v_fst_1597_, v___x_1601_);
lean_dec(v_fst_1597_);
v_as_1590_ = v___x_1600_;
v_lo_1591_ = v___x_1602_;
goto _start;
}
else
{
lean_dec(v_fst_1597_);
lean_dec(v_lo_1591_);
return v_snd_1598_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__2___redArg___boxed(lean_object* v_n_1624_, lean_object* v_as_1625_, lean_object* v_lo_1626_, lean_object* v_hi_1627_){
_start:
{
lean_object* v_res_1628_; 
v_res_1628_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__2___redArg(v_n_1624_, v_as_1625_, v_lo_1626_, v_hi_1627_);
lean_dec(v_hi_1627_);
lean_dec(v_n_1624_);
return v_res_1628_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__2_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_(lean_object* v_x_1631_, lean_object* v_s_1632_, lean_object* v_x_1633_){
_start:
{
lean_object* v___x_1634_; lean_object* v___x_1635_; lean_object* v___x_1636_; lean_object* v___x_1637_; lean_object* v___y_1639_; lean_object* v___y_1640_; uint8_t v___x_1643_; 
v___x_1634_ = lean_unsigned_to_nat(0u);
v___x_1635_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__2___closed__0_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_));
v___x_1636_ = l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1___redArg(v_s_1632_);
v___x_1637_ = lean_array_get_size(v___x_1636_);
v___x_1643_ = lean_nat_dec_eq(v___x_1637_, v___x_1634_);
if (v___x_1643_ == 0)
{
lean_object* v___x_1644_; lean_object* v___x_1645_; lean_object* v___y_1647_; uint8_t v___x_1649_; 
v___x_1644_ = lean_unsigned_to_nat(1u);
v___x_1645_ = lean_nat_sub(v___x_1637_, v___x_1644_);
v___x_1649_ = lean_nat_dec_le(v___x_1634_, v___x_1645_);
if (v___x_1649_ == 0)
{
lean_inc(v___x_1645_);
v___y_1647_ = v___x_1645_;
goto v___jp_1646_;
}
else
{
v___y_1647_ = v___x_1634_;
goto v___jp_1646_;
}
v___jp_1646_:
{
uint8_t v___x_1648_; 
v___x_1648_ = lean_nat_dec_le(v___y_1647_, v___x_1645_);
if (v___x_1648_ == 0)
{
lean_dec(v___x_1645_);
lean_inc(v___y_1647_);
v___y_1639_ = v___y_1647_;
v___y_1640_ = v___y_1647_;
goto v___jp_1638_;
}
else
{
v___y_1639_ = v___y_1647_;
v___y_1640_ = v___x_1645_;
goto v___jp_1638_;
}
}
}
else
{
lean_object* v___x_1650_; 
v___x_1650_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1650_, 0, v___x_1635_);
lean_ctor_set(v___x_1650_, 1, v___x_1635_);
lean_ctor_set(v___x_1650_, 2, v___x_1636_);
return v___x_1650_;
}
v___jp_1638_:
{
lean_object* v___x_1641_; lean_object* v___x_1642_; 
v___x_1641_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__2___redArg(v___x_1637_, v___x_1636_, v___y_1639_, v___y_1640_);
lean_dec(v___y_1640_);
v___x_1642_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1642_, 0, v___x_1635_);
lean_ctor_set(v___x_1642_, 1, v___x_1635_);
lean_ctor_set(v___x_1642_, 2, v___x_1641_);
return v___x_1642_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__2_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2____boxed(lean_object* v_x_1651_, lean_object* v_s_1652_, lean_object* v_x_1653_){
_start:
{
lean_object* v_res_1654_; 
v_res_1654_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__2_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_(v_x_1651_, v_s_1652_, v_x_1653_);
lean_dec(v_x_1653_);
lean_dec_ref(v_s_1652_);
lean_dec_ref(v_x_1651_);
return v_res_1654_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__3___closed__0_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_1655_; 
v___x_1655_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_1655_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__3___closed__1_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_1656_; lean_object* v___x_1657_; 
v___x_1656_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__3___closed__0_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__3___closed__0_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__3___closed__0_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_);
v___x_1657_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1657_, 0, v___x_1656_);
return v___x_1657_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__3_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_(lean_object* v_x_1658_){
_start:
{
lean_object* v___x_1659_; 
v___x_1659_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__3___closed__1_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__3___closed__1_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__3___closed__1_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_);
return v___x_1659_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__3_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2____boxed(lean_object* v_x_1660_){
_start:
{
lean_object* v_res_1661_; 
v_res_1661_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__3_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_(v_x_1660_);
lean_dec_ref(v_x_1660_);
return v_res_1661_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__6_spec__9_spec__11___redArg(lean_object* v_x_1662_, lean_object* v_x_1663_, lean_object* v_x_1664_, lean_object* v_x_1665_){
_start:
{
lean_object* v_ks_1666_; lean_object* v_vs_1667_; lean_object* v___x_1669_; uint8_t v_isShared_1670_; uint8_t v_isSharedCheck_1691_; 
v_ks_1666_ = lean_ctor_get(v_x_1662_, 0);
v_vs_1667_ = lean_ctor_get(v_x_1662_, 1);
v_isSharedCheck_1691_ = !lean_is_exclusive(v_x_1662_);
if (v_isSharedCheck_1691_ == 0)
{
v___x_1669_ = v_x_1662_;
v_isShared_1670_ = v_isSharedCheck_1691_;
goto v_resetjp_1668_;
}
else
{
lean_inc(v_vs_1667_);
lean_inc(v_ks_1666_);
lean_dec(v_x_1662_);
v___x_1669_ = lean_box(0);
v_isShared_1670_ = v_isSharedCheck_1691_;
goto v_resetjp_1668_;
}
v_resetjp_1668_:
{
lean_object* v___x_1671_; uint8_t v___x_1672_; 
v___x_1671_ = lean_array_get_size(v_ks_1666_);
v___x_1672_ = lean_nat_dec_lt(v_x_1663_, v___x_1671_);
if (v___x_1672_ == 0)
{
lean_object* v___x_1673_; lean_object* v___x_1674_; lean_object* v___x_1676_; 
lean_dec(v_x_1663_);
v___x_1673_ = lean_array_push(v_ks_1666_, v_x_1664_);
v___x_1674_ = lean_array_push(v_vs_1667_, v_x_1665_);
if (v_isShared_1670_ == 0)
{
lean_ctor_set(v___x_1669_, 1, v___x_1674_);
lean_ctor_set(v___x_1669_, 0, v___x_1673_);
v___x_1676_ = v___x_1669_;
goto v_reusejp_1675_;
}
else
{
lean_object* v_reuseFailAlloc_1677_; 
v_reuseFailAlloc_1677_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1677_, 0, v___x_1673_);
lean_ctor_set(v_reuseFailAlloc_1677_, 1, v___x_1674_);
v___x_1676_ = v_reuseFailAlloc_1677_;
goto v_reusejp_1675_;
}
v_reusejp_1675_:
{
return v___x_1676_;
}
}
else
{
lean_object* v_k_x27_1678_; uint8_t v___x_1679_; 
v_k_x27_1678_ = lean_array_fget_borrowed(v_ks_1666_, v_x_1663_);
v___x_1679_ = lean_name_eq(v_x_1664_, v_k_x27_1678_);
if (v___x_1679_ == 0)
{
lean_object* v___x_1681_; 
if (v_isShared_1670_ == 0)
{
v___x_1681_ = v___x_1669_;
goto v_reusejp_1680_;
}
else
{
lean_object* v_reuseFailAlloc_1685_; 
v_reuseFailAlloc_1685_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1685_, 0, v_ks_1666_);
lean_ctor_set(v_reuseFailAlloc_1685_, 1, v_vs_1667_);
v___x_1681_ = v_reuseFailAlloc_1685_;
goto v_reusejp_1680_;
}
v_reusejp_1680_:
{
lean_object* v___x_1682_; lean_object* v___x_1683_; 
v___x_1682_ = lean_unsigned_to_nat(1u);
v___x_1683_ = lean_nat_add(v_x_1663_, v___x_1682_);
lean_dec(v_x_1663_);
v_x_1662_ = v___x_1681_;
v_x_1663_ = v___x_1683_;
goto _start;
}
}
else
{
lean_object* v___x_1686_; lean_object* v___x_1687_; lean_object* v___x_1689_; 
v___x_1686_ = lean_array_fset(v_ks_1666_, v_x_1663_, v_x_1664_);
v___x_1687_ = lean_array_fset(v_vs_1667_, v_x_1663_, v_x_1665_);
lean_dec(v_x_1663_);
if (v_isShared_1670_ == 0)
{
lean_ctor_set(v___x_1669_, 1, v___x_1687_);
lean_ctor_set(v___x_1669_, 0, v___x_1686_);
v___x_1689_ = v___x_1669_;
goto v_reusejp_1688_;
}
else
{
lean_object* v_reuseFailAlloc_1690_; 
v_reuseFailAlloc_1690_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1690_, 0, v___x_1686_);
lean_ctor_set(v_reuseFailAlloc_1690_, 1, v___x_1687_);
v___x_1689_ = v_reuseFailAlloc_1690_;
goto v_reusejp_1688_;
}
v_reusejp_1688_:
{
return v___x_1689_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__6_spec__9___redArg(lean_object* v_n_1692_, lean_object* v_k_1693_, lean_object* v_v_1694_){
_start:
{
lean_object* v___x_1695_; lean_object* v___x_1696_; 
v___x_1695_ = lean_unsigned_to_nat(0u);
v___x_1696_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__6_spec__9_spec__11___redArg(v_n_1692_, v___x_1695_, v_k_1693_, v_v_1694_);
return v___x_1696_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__6___redArg___closed__0(void){
_start:
{
lean_object* v___x_1697_; 
v___x_1697_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_1697_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__6___redArg(lean_object* v_x_1698_, size_t v_x_1699_, size_t v_x_1700_, lean_object* v_x_1701_, lean_object* v_x_1702_){
_start:
{
if (lean_obj_tag(v_x_1698_) == 0)
{
lean_object* v_es_1703_; size_t v___x_1704_; size_t v___x_1705_; lean_object* v_j_1706_; lean_object* v___x_1707_; uint8_t v___x_1708_; 
v_es_1703_ = lean_ctor_get(v_x_1698_, 0);
v___x_1704_ = ((size_t)31ULL);
v___x_1705_ = lean_usize_land(v_x_1699_, v___x_1704_);
v_j_1706_ = lean_usize_to_nat(v___x_1705_);
v___x_1707_ = lean_array_get_size(v_es_1703_);
v___x_1708_ = lean_nat_dec_lt(v_j_1706_, v___x_1707_);
if (v___x_1708_ == 0)
{
lean_dec(v_j_1706_);
lean_dec(v_x_1702_);
lean_dec(v_x_1701_);
return v_x_1698_;
}
else
{
lean_object* v___x_1710_; uint8_t v_isShared_1711_; uint8_t v_isSharedCheck_1747_; 
lean_inc_ref(v_es_1703_);
v_isSharedCheck_1747_ = !lean_is_exclusive(v_x_1698_);
if (v_isSharedCheck_1747_ == 0)
{
lean_object* v_unused_1748_; 
v_unused_1748_ = lean_ctor_get(v_x_1698_, 0);
lean_dec(v_unused_1748_);
v___x_1710_ = v_x_1698_;
v_isShared_1711_ = v_isSharedCheck_1747_;
goto v_resetjp_1709_;
}
else
{
lean_dec(v_x_1698_);
v___x_1710_ = lean_box(0);
v_isShared_1711_ = v_isSharedCheck_1747_;
goto v_resetjp_1709_;
}
v_resetjp_1709_:
{
lean_object* v_v_1712_; lean_object* v___x_1713_; lean_object* v_xs_x27_1714_; lean_object* v___y_1716_; 
v_v_1712_ = lean_array_fget(v_es_1703_, v_j_1706_);
v___x_1713_ = lean_box(0);
v_xs_x27_1714_ = lean_array_fset(v_es_1703_, v_j_1706_, v___x_1713_);
switch(lean_obj_tag(v_v_1712_))
{
case 0:
{
lean_object* v_key_1721_; lean_object* v_val_1722_; lean_object* v___x_1724_; uint8_t v_isShared_1725_; uint8_t v_isSharedCheck_1732_; 
v_key_1721_ = lean_ctor_get(v_v_1712_, 0);
v_val_1722_ = lean_ctor_get(v_v_1712_, 1);
v_isSharedCheck_1732_ = !lean_is_exclusive(v_v_1712_);
if (v_isSharedCheck_1732_ == 0)
{
v___x_1724_ = v_v_1712_;
v_isShared_1725_ = v_isSharedCheck_1732_;
goto v_resetjp_1723_;
}
else
{
lean_inc(v_val_1722_);
lean_inc(v_key_1721_);
lean_dec(v_v_1712_);
v___x_1724_ = lean_box(0);
v_isShared_1725_ = v_isSharedCheck_1732_;
goto v_resetjp_1723_;
}
v_resetjp_1723_:
{
uint8_t v___x_1726_; 
v___x_1726_ = lean_name_eq(v_x_1701_, v_key_1721_);
if (v___x_1726_ == 0)
{
lean_object* v___x_1727_; lean_object* v___x_1728_; 
lean_del_object(v___x_1724_);
v___x_1727_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_1721_, v_val_1722_, v_x_1701_, v_x_1702_);
v___x_1728_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1728_, 0, v___x_1727_);
v___y_1716_ = v___x_1728_;
goto v___jp_1715_;
}
else
{
lean_object* v___x_1730_; 
lean_dec(v_val_1722_);
lean_dec(v_key_1721_);
if (v_isShared_1725_ == 0)
{
lean_ctor_set(v___x_1724_, 1, v_x_1702_);
lean_ctor_set(v___x_1724_, 0, v_x_1701_);
v___x_1730_ = v___x_1724_;
goto v_reusejp_1729_;
}
else
{
lean_object* v_reuseFailAlloc_1731_; 
v_reuseFailAlloc_1731_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1731_, 0, v_x_1701_);
lean_ctor_set(v_reuseFailAlloc_1731_, 1, v_x_1702_);
v___x_1730_ = v_reuseFailAlloc_1731_;
goto v_reusejp_1729_;
}
v_reusejp_1729_:
{
v___y_1716_ = v___x_1730_;
goto v___jp_1715_;
}
}
}
}
case 1:
{
lean_object* v_node_1733_; lean_object* v___x_1735_; uint8_t v_isShared_1736_; uint8_t v_isSharedCheck_1745_; 
v_node_1733_ = lean_ctor_get(v_v_1712_, 0);
v_isSharedCheck_1745_ = !lean_is_exclusive(v_v_1712_);
if (v_isSharedCheck_1745_ == 0)
{
v___x_1735_ = v_v_1712_;
v_isShared_1736_ = v_isSharedCheck_1745_;
goto v_resetjp_1734_;
}
else
{
lean_inc(v_node_1733_);
lean_dec(v_v_1712_);
v___x_1735_ = lean_box(0);
v_isShared_1736_ = v_isSharedCheck_1745_;
goto v_resetjp_1734_;
}
v_resetjp_1734_:
{
size_t v___x_1737_; size_t v___x_1738_; size_t v___x_1739_; size_t v___x_1740_; lean_object* v___x_1741_; lean_object* v___x_1743_; 
v___x_1737_ = ((size_t)5ULL);
v___x_1738_ = lean_usize_shift_right(v_x_1699_, v___x_1737_);
v___x_1739_ = ((size_t)1ULL);
v___x_1740_ = lean_usize_add(v_x_1700_, v___x_1739_);
v___x_1741_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__6___redArg(v_node_1733_, v___x_1738_, v___x_1740_, v_x_1701_, v_x_1702_);
if (v_isShared_1736_ == 0)
{
lean_ctor_set(v___x_1735_, 0, v___x_1741_);
v___x_1743_ = v___x_1735_;
goto v_reusejp_1742_;
}
else
{
lean_object* v_reuseFailAlloc_1744_; 
v_reuseFailAlloc_1744_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1744_, 0, v___x_1741_);
v___x_1743_ = v_reuseFailAlloc_1744_;
goto v_reusejp_1742_;
}
v_reusejp_1742_:
{
v___y_1716_ = v___x_1743_;
goto v___jp_1715_;
}
}
}
default: 
{
lean_object* v___x_1746_; 
v___x_1746_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1746_, 0, v_x_1701_);
lean_ctor_set(v___x_1746_, 1, v_x_1702_);
v___y_1716_ = v___x_1746_;
goto v___jp_1715_;
}
}
v___jp_1715_:
{
lean_object* v___x_1717_; lean_object* v___x_1719_; 
v___x_1717_ = lean_array_fset(v_xs_x27_1714_, v_j_1706_, v___y_1716_);
lean_dec(v_j_1706_);
if (v_isShared_1711_ == 0)
{
lean_ctor_set(v___x_1710_, 0, v___x_1717_);
v___x_1719_ = v___x_1710_;
goto v_reusejp_1718_;
}
else
{
lean_object* v_reuseFailAlloc_1720_; 
v_reuseFailAlloc_1720_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1720_, 0, v___x_1717_);
v___x_1719_ = v_reuseFailAlloc_1720_;
goto v_reusejp_1718_;
}
v_reusejp_1718_:
{
return v___x_1719_;
}
}
}
}
}
else
{
lean_object* v_ks_1749_; lean_object* v_vs_1750_; lean_object* v___x_1752_; uint8_t v_isShared_1753_; uint8_t v_isSharedCheck_1768_; 
v_ks_1749_ = lean_ctor_get(v_x_1698_, 0);
v_vs_1750_ = lean_ctor_get(v_x_1698_, 1);
v_isSharedCheck_1768_ = !lean_is_exclusive(v_x_1698_);
if (v_isSharedCheck_1768_ == 0)
{
v___x_1752_ = v_x_1698_;
v_isShared_1753_ = v_isSharedCheck_1768_;
goto v_resetjp_1751_;
}
else
{
lean_inc(v_vs_1750_);
lean_inc(v_ks_1749_);
lean_dec(v_x_1698_);
v___x_1752_ = lean_box(0);
v_isShared_1753_ = v_isSharedCheck_1768_;
goto v_resetjp_1751_;
}
v_resetjp_1751_:
{
lean_object* v___x_1755_; 
if (v_isShared_1753_ == 0)
{
v___x_1755_ = v___x_1752_;
goto v_reusejp_1754_;
}
else
{
lean_object* v_reuseFailAlloc_1767_; 
v_reuseFailAlloc_1767_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1767_, 0, v_ks_1749_);
lean_ctor_set(v_reuseFailAlloc_1767_, 1, v_vs_1750_);
v___x_1755_ = v_reuseFailAlloc_1767_;
goto v_reusejp_1754_;
}
v_reusejp_1754_:
{
lean_object* v_newNode_1756_; size_t v___x_1757_; uint8_t v___x_1758_; 
v_newNode_1756_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__6_spec__9___redArg(v___x_1755_, v_x_1701_, v_x_1702_);
v___x_1757_ = ((size_t)7ULL);
v___x_1758_ = lean_usize_dec_le(v___x_1757_, v_x_1700_);
if (v___x_1758_ == 0)
{
lean_object* v___x_1759_; lean_object* v___x_1760_; uint8_t v___x_1761_; 
v___x_1759_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_1756_);
v___x_1760_ = lean_unsigned_to_nat(4u);
v___x_1761_ = lean_nat_dec_lt(v___x_1759_, v___x_1760_);
lean_dec(v___x_1759_);
if (v___x_1761_ == 0)
{
lean_object* v_ks_1762_; lean_object* v_vs_1763_; lean_object* v___x_1764_; lean_object* v___x_1765_; lean_object* v___x_1766_; 
v_ks_1762_ = lean_ctor_get(v_newNode_1756_, 0);
lean_inc_ref(v_ks_1762_);
v_vs_1763_ = lean_ctor_get(v_newNode_1756_, 1);
lean_inc_ref(v_vs_1763_);
lean_dec_ref(v_newNode_1756_);
v___x_1764_ = lean_unsigned_to_nat(0u);
v___x_1765_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__6___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__6___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__6___redArg___closed__0);
v___x_1766_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__6_spec__10___redArg(v_x_1700_, v_ks_1762_, v_vs_1763_, v___x_1764_, v___x_1765_);
lean_dec_ref(v_vs_1763_);
lean_dec_ref(v_ks_1762_);
return v___x_1766_;
}
else
{
return v_newNode_1756_;
}
}
else
{
return v_newNode_1756_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__6_spec__10___redArg(size_t v_depth_1769_, lean_object* v_keys_1770_, lean_object* v_vals_1771_, lean_object* v_i_1772_, lean_object* v_entries_1773_){
_start:
{
lean_object* v___x_1774_; uint8_t v___x_1775_; 
v___x_1774_ = lean_array_get_size(v_keys_1770_);
v___x_1775_ = lean_nat_dec_lt(v_i_1772_, v___x_1774_);
if (v___x_1775_ == 0)
{
lean_dec(v_i_1772_);
return v_entries_1773_;
}
else
{
lean_object* v_k_1776_; lean_object* v_v_1777_; uint64_t v___y_1779_; 
v_k_1776_ = lean_array_fget_borrowed(v_keys_1770_, v_i_1772_);
v_v_1777_ = lean_array_fget_borrowed(v_vals_1771_, v_i_1772_);
if (lean_obj_tag(v_k_1776_) == 0)
{
uint64_t v___x_1790_; 
v___x_1790_ = 1723ULL;
v___y_1779_ = v___x_1790_;
goto v___jp_1778_;
}
else
{
uint64_t v_hash_1791_; 
v_hash_1791_ = lean_ctor_get_uint64(v_k_1776_, sizeof(void*)*2);
v___y_1779_ = v_hash_1791_;
goto v___jp_1778_;
}
v___jp_1778_:
{
size_t v_h_1780_; size_t v___x_1781_; lean_object* v___x_1782_; size_t v___x_1783_; size_t v___x_1784_; size_t v___x_1785_; size_t v_h_1786_; lean_object* v___x_1787_; lean_object* v___x_1788_; 
v_h_1780_ = lean_uint64_to_usize(v___y_1779_);
v___x_1781_ = ((size_t)5ULL);
v___x_1782_ = lean_unsigned_to_nat(1u);
v___x_1783_ = ((size_t)1ULL);
v___x_1784_ = lean_usize_sub(v_depth_1769_, v___x_1783_);
v___x_1785_ = lean_usize_mul(v___x_1781_, v___x_1784_);
v_h_1786_ = lean_usize_shift_right(v_h_1780_, v___x_1785_);
v___x_1787_ = lean_nat_add(v_i_1772_, v___x_1782_);
lean_dec(v_i_1772_);
lean_inc(v_v_1777_);
lean_inc(v_k_1776_);
v___x_1788_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__6___redArg(v_entries_1773_, v_h_1786_, v_depth_1769_, v_k_1776_, v_v_1777_);
v_i_1772_ = v___x_1787_;
v_entries_1773_ = v___x_1788_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__6_spec__10___redArg___boxed(lean_object* v_depth_1792_, lean_object* v_keys_1793_, lean_object* v_vals_1794_, lean_object* v_i_1795_, lean_object* v_entries_1796_){
_start:
{
size_t v_depth_boxed_1797_; lean_object* v_res_1798_; 
v_depth_boxed_1797_ = lean_unbox_usize(v_depth_1792_);
lean_dec(v_depth_1792_);
v_res_1798_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__6_spec__10___redArg(v_depth_boxed_1797_, v_keys_1793_, v_vals_1794_, v_i_1795_, v_entries_1796_);
lean_dec_ref(v_vals_1794_);
lean_dec_ref(v_keys_1793_);
return v_res_1798_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__6___redArg___boxed(lean_object* v_x_1799_, lean_object* v_x_1800_, lean_object* v_x_1801_, lean_object* v_x_1802_, lean_object* v_x_1803_){
_start:
{
size_t v_x_1539__boxed_1804_; size_t v_x_1540__boxed_1805_; lean_object* v_res_1806_; 
v_x_1539__boxed_1804_ = lean_unbox_usize(v_x_1800_);
lean_dec(v_x_1800_);
v_x_1540__boxed_1805_ = lean_unbox_usize(v_x_1801_);
lean_dec(v_x_1801_);
v_res_1806_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__6___redArg(v_x_1799_, v_x_1539__boxed_1804_, v_x_1540__boxed_1805_, v_x_1802_, v_x_1803_);
return v_res_1806_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3___redArg(lean_object* v_x_1807_, lean_object* v_x_1808_, lean_object* v_x_1809_){
_start:
{
uint64_t v___y_1811_; 
if (lean_obj_tag(v_x_1808_) == 0)
{
uint64_t v___x_1815_; 
v___x_1815_ = 1723ULL;
v___y_1811_ = v___x_1815_;
goto v___jp_1810_;
}
else
{
uint64_t v_hash_1816_; 
v_hash_1816_ = lean_ctor_get_uint64(v_x_1808_, sizeof(void*)*2);
v___y_1811_ = v_hash_1816_;
goto v___jp_1810_;
}
v___jp_1810_:
{
size_t v___x_1812_; size_t v___x_1813_; lean_object* v___x_1814_; 
v___x_1812_ = lean_uint64_to_usize(v___y_1811_);
v___x_1813_ = ((size_t)1ULL);
v___x_1814_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__6___redArg(v_x_1807_, v___x_1812_, v___x_1813_, v_x_1808_, v_x_1809_);
return v___x_1814_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__4_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_(lean_object* v_s_1817_, lean_object* v_x_1818_){
_start:
{
lean_object* v_fst_1819_; lean_object* v_snd_1820_; lean_object* v___x_1821_; 
v_fst_1819_ = lean_ctor_get(v_x_1818_, 0);
lean_inc(v_fst_1819_);
v_snd_1820_ = lean_ctor_get(v_x_1818_, 1);
lean_inc(v_snd_1820_);
lean_dec_ref(v_x_1818_);
v___x_1821_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3___redArg(v_s_1817_, v_fst_1819_, v_snd_1820_);
return v___x_1821_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_1855_; lean_object* v___x_1856_; 
v___x_1855_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__14_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_));
v___x_1856_ = l_Lean_registerSimplePersistentEnvExtension___redArg(v___x_1855_);
return v___x_1856_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2____boxed(lean_object* v_a_1857_){
_start:
{
lean_object* v_res_1858_; 
v_res_1858_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_();
return v_res_1858_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0(lean_object* v_00_u03b2_1859_, lean_object* v_x_1860_, lean_object* v_x_1861_){
_start:
{
uint8_t v___x_1862_; 
v___x_1862_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0___redArg(v_x_1860_, v_x_1861_);
return v___x_1862_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0___boxed(lean_object* v_00_u03b2_1863_, lean_object* v_x_1864_, lean_object* v_x_1865_){
_start:
{
uint8_t v_res_1866_; lean_object* v_r_1867_; 
v_res_1866_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0(v_00_u03b2_1863_, v_x_1864_, v_x_1865_);
lean_dec(v_x_1865_);
lean_dec_ref(v_x_1864_);
v_r_1867_ = lean_box(v_res_1866_);
return v_r_1867_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1(lean_object* v_00_u03b2_1868_, lean_object* v_m_1869_){
_start:
{
lean_object* v___x_1870_; 
v___x_1870_ = l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1___redArg(v_m_1869_);
return v___x_1870_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1___boxed(lean_object* v_00_u03b2_1871_, lean_object* v_m_1872_){
_start:
{
lean_object* v_res_1873_; 
v_res_1873_ = l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1(v_00_u03b2_1871_, v_m_1872_);
lean_dec_ref(v_m_1872_);
return v_res_1873_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__2(lean_object* v_n_1874_, lean_object* v_as_1875_, lean_object* v_lo_1876_, lean_object* v_hi_1877_, lean_object* v_w_1878_, lean_object* v_hlo_1879_, lean_object* v_hhi_1880_){
_start:
{
lean_object* v___x_1881_; 
v___x_1881_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__2___redArg(v_n_1874_, v_as_1875_, v_lo_1876_, v_hi_1877_);
return v___x_1881_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__2___boxed(lean_object* v_n_1882_, lean_object* v_as_1883_, lean_object* v_lo_1884_, lean_object* v_hi_1885_, lean_object* v_w_1886_, lean_object* v_hlo_1887_, lean_object* v_hhi_1888_){
_start:
{
lean_object* v_res_1889_; 
v_res_1889_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__2(v_n_1882_, v_as_1883_, v_lo_1884_, v_hi_1885_, v_w_1886_, v_hlo_1887_, v_hhi_1888_);
lean_dec(v_hi_1885_);
lean_dec(v_n_1882_);
return v_res_1889_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3(lean_object* v_00_u03b2_1890_, lean_object* v_x_1891_, lean_object* v_x_1892_, lean_object* v_x_1893_){
_start:
{
lean_object* v___x_1894_; 
v___x_1894_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3___redArg(v_x_1891_, v_x_1892_, v_x_1893_);
return v___x_1894_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0_spec__0(lean_object* v_00_u03b2_1895_, lean_object* v_x_1896_, size_t v_x_1897_, lean_object* v_x_1898_){
_start:
{
uint8_t v___x_1899_; 
v___x_1899_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0_spec__0___redArg(v_x_1896_, v_x_1897_, v_x_1898_);
return v___x_1899_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object* v_00_u03b2_1900_, lean_object* v_x_1901_, lean_object* v_x_1902_, lean_object* v_x_1903_){
_start:
{
size_t v_x_1842__boxed_1904_; uint8_t v_res_1905_; lean_object* v_r_1906_; 
v_x_1842__boxed_1904_ = lean_unbox_usize(v_x_1902_);
lean_dec(v_x_1902_);
v_res_1905_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0_spec__0(v_00_u03b2_1900_, v_x_1901_, v_x_1842__boxed_1904_, v_x_1903_);
lean_dec(v_x_1903_);
lean_dec_ref(v_x_1901_);
v_r_1906_ = lean_box(v_res_1905_);
return v_r_1906_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2(lean_object* v_00_u03c3_1907_, lean_object* v_00_u03b2_1908_, lean_object* v_map_1909_, lean_object* v_f_1910_, lean_object* v_init_1911_){
_start:
{
lean_object* v___x_1912_; 
v___x_1912_ = l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2___redArg(v_map_1909_, v_f_1910_, v_init_1911_);
return v___x_1912_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2___boxed(lean_object* v_00_u03c3_1913_, lean_object* v_00_u03b2_1914_, lean_object* v_map_1915_, lean_object* v_f_1916_, lean_object* v_init_1917_){
_start:
{
lean_object* v_res_1918_; 
v_res_1918_ = l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2(v_00_u03c3_1913_, v_00_u03b2_1914_, v_map_1915_, v_f_1916_, v_init_1917_);
lean_dec_ref(v_map_1915_);
return v_res_1918_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__2_spec__4(lean_object* v_n_1919_, lean_object* v_lo_1920_, lean_object* v_hi_1921_, lean_object* v_hhi_1922_, lean_object* v_pivot_1923_, lean_object* v_as_1924_, lean_object* v_i_1925_, lean_object* v_k_1926_, lean_object* v_ilo_1927_, lean_object* v_ik_1928_, lean_object* v_w_1929_){
_start:
{
lean_object* v___x_1930_; 
v___x_1930_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__2_spec__4___redArg(v_hi_1921_, v_pivot_1923_, v_as_1924_, v_i_1925_, v_k_1926_);
return v___x_1930_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__2_spec__4___boxed(lean_object* v_n_1931_, lean_object* v_lo_1932_, lean_object* v_hi_1933_, lean_object* v_hhi_1934_, lean_object* v_pivot_1935_, lean_object* v_as_1936_, lean_object* v_i_1937_, lean_object* v_k_1938_, lean_object* v_ilo_1939_, lean_object* v_ik_1940_, lean_object* v_w_1941_){
_start:
{
lean_object* v_res_1942_; 
v_res_1942_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__2_spec__4(v_n_1931_, v_lo_1932_, v_hi_1933_, v_hhi_1934_, v_pivot_1935_, v_as_1936_, v_i_1937_, v_k_1938_, v_ilo_1939_, v_ik_1940_, v_w_1941_);
lean_dec_ref(v_pivot_1935_);
lean_dec(v_hi_1933_);
lean_dec(v_lo_1932_);
lean_dec(v_n_1931_);
return v_res_1942_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__6(lean_object* v_00_u03b2_1943_, lean_object* v_x_1944_, size_t v_x_1945_, size_t v_x_1946_, lean_object* v_x_1947_, lean_object* v_x_1948_){
_start:
{
lean_object* v___x_1949_; 
v___x_1949_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__6___redArg(v_x_1944_, v_x_1945_, v_x_1946_, v_x_1947_, v_x_1948_);
return v___x_1949_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__6___boxed(lean_object* v_00_u03b2_1950_, lean_object* v_x_1951_, lean_object* v_x_1952_, lean_object* v_x_1953_, lean_object* v_x_1954_, lean_object* v_x_1955_){
_start:
{
size_t v_x_1857__boxed_1956_; size_t v_x_1858__boxed_1957_; lean_object* v_res_1958_; 
v_x_1857__boxed_1956_ = lean_unbox_usize(v_x_1952_);
lean_dec(v_x_1952_);
v_x_1858__boxed_1957_ = lean_unbox_usize(v_x_1953_);
lean_dec(v_x_1953_);
v_res_1958_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__6(v_00_u03b2_1950_, v_x_1951_, v_x_1857__boxed_1956_, v_x_1858__boxed_1957_, v_x_1954_, v_x_1955_);
return v_res_1958_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1959_, lean_object* v_keys_1960_, lean_object* v_vals_1961_, lean_object* v_heq_1962_, lean_object* v_i_1963_, lean_object* v_k_1964_){
_start:
{
uint8_t v___x_1965_; 
v___x_1965_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0_spec__0_spec__1___redArg(v_keys_1960_, v_i_1963_, v_k_1964_);
return v___x_1965_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_1966_, lean_object* v_keys_1967_, lean_object* v_vals_1968_, lean_object* v_heq_1969_, lean_object* v_i_1970_, lean_object* v_k_1971_){
_start:
{
uint8_t v_res_1972_; lean_object* v_r_1973_; 
v_res_1972_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0_spec__0_spec__1(v_00_u03b2_1966_, v_keys_1967_, v_vals_1968_, v_heq_1969_, v_i_1970_, v_k_1971_);
lean_dec(v_k_1971_);
lean_dec_ref(v_vals_1968_);
lean_dec_ref(v_keys_1967_);
v_r_1973_ = lean_box(v_res_1972_);
return v_r_1973_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4___redArg(lean_object* v_map_1974_, lean_object* v_f_1975_, lean_object* v_init_1976_){
_start:
{
lean_object* v___x_1977_; 
v___x_1977_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7___redArg(v_f_1975_, v_map_1974_, v_init_1976_);
return v___x_1977_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4___redArg___boxed(lean_object* v_map_1978_, lean_object* v_f_1979_, lean_object* v_init_1980_){
_start:
{
lean_object* v_res_1981_; 
v_res_1981_ = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4___redArg(v_map_1978_, v_f_1979_, v_init_1980_);
lean_dec_ref(v_map_1978_);
return v_res_1981_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4(lean_object* v_00_u03c3_1982_, lean_object* v_00_u03b2_1983_, lean_object* v_map_1984_, lean_object* v_f_1985_, lean_object* v_init_1986_){
_start:
{
lean_object* v___x_1987_; 
v___x_1987_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7___redArg(v_f_1985_, v_map_1984_, v_init_1986_);
return v___x_1987_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4___boxed(lean_object* v_00_u03c3_1988_, lean_object* v_00_u03b2_1989_, lean_object* v_map_1990_, lean_object* v_f_1991_, lean_object* v_init_1992_){
_start:
{
lean_object* v_res_1993_; 
v_res_1993_ = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4(v_00_u03c3_1988_, v_00_u03b2_1989_, v_map_1990_, v_f_1991_, v_init_1992_);
lean_dec_ref(v_map_1990_);
return v_res_1993_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__6_spec__9(lean_object* v_00_u03b2_1994_, lean_object* v_n_1995_, lean_object* v_k_1996_, lean_object* v_v_1997_){
_start:
{
lean_object* v___x_1998_; 
v___x_1998_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__6_spec__9___redArg(v_n_1995_, v_k_1996_, v_v_1997_);
return v___x_1998_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__6_spec__10(lean_object* v_00_u03b2_1999_, size_t v_depth_2000_, lean_object* v_keys_2001_, lean_object* v_vals_2002_, lean_object* v_heq_2003_, lean_object* v_i_2004_, lean_object* v_entries_2005_){
_start:
{
lean_object* v___x_2006_; 
v___x_2006_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__6_spec__10___redArg(v_depth_2000_, v_keys_2001_, v_vals_2002_, v_i_2004_, v_entries_2005_);
return v___x_2006_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__6_spec__10___boxed(lean_object* v_00_u03b2_2007_, lean_object* v_depth_2008_, lean_object* v_keys_2009_, lean_object* v_vals_2010_, lean_object* v_heq_2011_, lean_object* v_i_2012_, lean_object* v_entries_2013_){
_start:
{
size_t v_depth_boxed_2014_; lean_object* v_res_2015_; 
v_depth_boxed_2014_ = lean_unbox_usize(v_depth_2008_);
lean_dec(v_depth_2008_);
v_res_2015_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__6_spec__10(v_00_u03b2_2007_, v_depth_boxed_2014_, v_keys_2009_, v_vals_2010_, v_heq_2011_, v_i_2012_, v_entries_2013_);
lean_dec_ref(v_vals_2010_);
lean_dec_ref(v_keys_2009_);
return v_res_2015_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7(lean_object* v_00_u03c3_2016_, lean_object* v_00_u03b1_2017_, lean_object* v_00_u03b2_2018_, lean_object* v_f_2019_, lean_object* v_x_2020_, lean_object* v_x_2021_){
_start:
{
lean_object* v___x_2022_; 
v___x_2022_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7___redArg(v_f_2019_, v_x_2020_, v_x_2021_);
return v___x_2022_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7___boxed(lean_object* v_00_u03c3_2023_, lean_object* v_00_u03b1_2024_, lean_object* v_00_u03b2_2025_, lean_object* v_f_2026_, lean_object* v_x_2027_, lean_object* v_x_2028_){
_start:
{
lean_object* v_res_2029_; 
v_res_2029_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7(v_00_u03c3_2023_, v_00_u03b1_2024_, v_00_u03b2_2025_, v_f_2026_, v_x_2027_, v_x_2028_);
lean_dec_ref(v_x_2027_);
return v_res_2029_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__6_spec__9_spec__11(lean_object* v_00_u03b2_2030_, lean_object* v_x_2031_, lean_object* v_x_2032_, lean_object* v_x_2033_, lean_object* v_x_2034_){
_start:
{
lean_object* v___x_2035_; 
v___x_2035_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__6_spec__9_spec__11___redArg(v_x_2031_, v_x_2032_, v_x_2033_, v_x_2034_);
return v___x_2035_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7_spec__10(lean_object* v_00_u03b1_2036_, lean_object* v_00_u03b2_2037_, lean_object* v_00_u03c3_2038_, lean_object* v_f_2039_, lean_object* v_as_2040_, size_t v_i_2041_, size_t v_stop_2042_, lean_object* v_b_2043_){
_start:
{
lean_object* v___x_2044_; 
v___x_2044_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7_spec__10___redArg(v_f_2039_, v_as_2040_, v_i_2041_, v_stop_2042_, v_b_2043_);
return v___x_2044_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7_spec__10___boxed(lean_object* v_00_u03b1_2045_, lean_object* v_00_u03b2_2046_, lean_object* v_00_u03c3_2047_, lean_object* v_f_2048_, lean_object* v_as_2049_, lean_object* v_i_2050_, lean_object* v_stop_2051_, lean_object* v_b_2052_){
_start:
{
size_t v_i_boxed_2053_; size_t v_stop_boxed_2054_; lean_object* v_res_2055_; 
v_i_boxed_2053_ = lean_unbox_usize(v_i_2050_);
lean_dec(v_i_2050_);
v_stop_boxed_2054_ = lean_unbox_usize(v_stop_2051_);
lean_dec(v_stop_2051_);
v_res_2055_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7_spec__10(v_00_u03b1_2045_, v_00_u03b2_2046_, v_00_u03c3_2047_, v_f_2048_, v_as_2049_, v_i_boxed_2053_, v_stop_boxed_2054_, v_b_2052_);
lean_dec_ref(v_as_2049_);
return v_res_2055_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7_spec__11(lean_object* v_00_u03c3_2056_, lean_object* v_00_u03b1_2057_, lean_object* v_00_u03b2_2058_, lean_object* v_f_2059_, lean_object* v_keys_2060_, lean_object* v_vals_2061_, lean_object* v_heq_2062_, lean_object* v_i_2063_, lean_object* v_acc_2064_){
_start:
{
lean_object* v___x_2065_; 
v___x_2065_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7_spec__11___redArg(v_f_2059_, v_keys_2060_, v_vals_2061_, v_i_2063_, v_acc_2064_);
return v___x_2065_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7_spec__11___boxed(lean_object* v_00_u03c3_2066_, lean_object* v_00_u03b1_2067_, lean_object* v_00_u03b2_2068_, lean_object* v_f_2069_, lean_object* v_keys_2070_, lean_object* v_vals_2071_, lean_object* v_heq_2072_, lean_object* v_i_2073_, lean_object* v_acc_2074_){
_start:
{
lean_object* v_res_2075_; 
v_res_2075_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7_spec__11(v_00_u03c3_2066_, v_00_u03b1_2067_, v_00_u03b2_2068_, v_f_2069_, v_keys_2070_, v_vals_2071_, v_heq_2072_, v_i_2073_, v_acc_2074_);
lean_dec_ref(v_vals_2071_);
lean_dec_ref(v_keys_2070_);
return v_res_2075_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_addFunctionSummary___lam__0(lean_object* v_addEntryFn_2076_, lean_object* v___x_2077_, lean_object* v_s_2078_){
_start:
{
lean_object* v_importedEntries_2079_; lean_object* v_state_2080_; lean_object* v___x_2082_; uint8_t v_isShared_2083_; uint8_t v_isSharedCheck_2088_; 
v_importedEntries_2079_ = lean_ctor_get(v_s_2078_, 0);
v_state_2080_ = lean_ctor_get(v_s_2078_, 1);
v_isSharedCheck_2088_ = !lean_is_exclusive(v_s_2078_);
if (v_isSharedCheck_2088_ == 0)
{
v___x_2082_ = v_s_2078_;
v_isShared_2083_ = v_isSharedCheck_2088_;
goto v_resetjp_2081_;
}
else
{
lean_inc(v_state_2080_);
lean_inc(v_importedEntries_2079_);
lean_dec(v_s_2078_);
v___x_2082_ = lean_box(0);
v_isShared_2083_ = v_isSharedCheck_2088_;
goto v_resetjp_2081_;
}
v_resetjp_2081_:
{
lean_object* v_state_2084_; lean_object* v___x_2086_; 
v_state_2084_ = lean_apply_2(v_addEntryFn_2076_, v_state_2080_, v___x_2077_);
if (v_isShared_2083_ == 0)
{
lean_ctor_set(v___x_2082_, 1, v_state_2084_);
v___x_2086_ = v___x_2082_;
goto v_reusejp_2085_;
}
else
{
lean_object* v_reuseFailAlloc_2087_; 
v_reuseFailAlloc_2087_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2087_, 0, v_importedEntries_2079_);
lean_ctor_set(v_reuseFailAlloc_2087_, 1, v_state_2084_);
v___x_2086_ = v_reuseFailAlloc_2087_;
goto v_reusejp_2085_;
}
v_reusejp_2085_:
{
return v___x_2086_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_addFunctionSummary(lean_object* v_env_2089_, lean_object* v_fid_2090_, lean_object* v_v_2091_){
_start:
{
lean_object* v___x_2092_; lean_object* v_toEnvExtension_2093_; lean_object* v_addEntryFn_2094_; lean_object* v_asyncMode_2095_; uint8_t v_logWrites_2096_; lean_object* v___x_2097_; lean_object* v___f_2098_; lean_object* v___x_2099_; uint8_t v___x_2100_; 
v___x_2092_ = l_Lean_Compiler_LCNF_UnreachableBranches_functionSummariesExt;
v_toEnvExtension_2093_ = lean_ctor_get(v___x_2092_, 0);
v_addEntryFn_2094_ = lean_ctor_get(v___x_2092_, 3);
v_asyncMode_2095_ = lean_ctor_get(v_toEnvExtension_2093_, 2);
v_logWrites_2096_ = lean_ctor_get_uint8(v_toEnvExtension_2093_, sizeof(void*)*6);
v___x_2097_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2097_, 0, v_fid_2090_);
lean_ctor_set(v___x_2097_, 1, v_v_2091_);
lean_inc(v_addEntryFn_2094_);
v___f_2098_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_UnreachableBranches_addFunctionSummary___lam__0), 3, 2);
lean_closure_set(v___f_2098_, 0, v_addEntryFn_2094_);
lean_closure_set(v___f_2098_, 1, v___x_2097_);
v___x_2099_ = lean_box(0);
v___x_2100_ = 1;
if (v_logWrites_2096_ == 0)
{
lean_object* v___x_2101_; 
lean_inc_ref(v_toEnvExtension_2093_);
v___x_2101_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2093_, v_env_2089_, v___f_2098_, v_asyncMode_2095_, v___x_2099_, v___x_2100_);
return v___x_2101_;
}
else
{
lean_object* v___x_2102_; lean_object* v___x_2103_; 
lean_inc_ref_n(v_toEnvExtension_2093_, 2);
v___x_2102_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_2093_, v_env_2089_);
lean_dec_ref(v_env_2089_);
v___x_2103_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2093_, v___x_2102_, v___f_2098_, v_asyncMode_2095_, v___x_2099_, v___x_2100_);
return v___x_2103_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_2104_, lean_object* v_vals_2105_, lean_object* v_i_2106_, lean_object* v_k_2107_){
_start:
{
lean_object* v___x_2108_; uint8_t v___x_2109_; 
v___x_2108_ = lean_array_get_size(v_keys_2104_);
v___x_2109_ = lean_nat_dec_lt(v_i_2106_, v___x_2108_);
if (v___x_2109_ == 0)
{
lean_object* v___x_2110_; 
lean_dec(v_i_2106_);
v___x_2110_ = lean_box(0);
return v___x_2110_;
}
else
{
lean_object* v_k_x27_2111_; uint8_t v___x_2112_; 
v_k_x27_2111_ = lean_array_fget_borrowed(v_keys_2104_, v_i_2106_);
v___x_2112_ = lean_name_eq(v_k_2107_, v_k_x27_2111_);
if (v___x_2112_ == 0)
{
lean_object* v___x_2113_; lean_object* v___x_2114_; 
v___x_2113_ = lean_unsigned_to_nat(1u);
v___x_2114_ = lean_nat_add(v_i_2106_, v___x_2113_);
lean_dec(v_i_2106_);
v_i_2106_ = v___x_2114_;
goto _start;
}
else
{
lean_object* v___x_2116_; lean_object* v___x_2117_; 
v___x_2116_ = lean_array_fget_borrowed(v_vals_2105_, v_i_2106_);
lean_dec(v_i_2106_);
lean_inc(v___x_2116_);
v___x_2117_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2117_, 0, v___x_2116_);
return v___x_2117_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_2118_, lean_object* v_vals_2119_, lean_object* v_i_2120_, lean_object* v_k_2121_){
_start:
{
lean_object* v_res_2122_; 
v_res_2122_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0_spec__0_spec__1___redArg(v_keys_2118_, v_vals_2119_, v_i_2120_, v_k_2121_);
lean_dec(v_k_2121_);
lean_dec_ref(v_vals_2119_);
lean_dec_ref(v_keys_2118_);
return v_res_2122_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0_spec__0___redArg(lean_object* v_x_2123_, size_t v_x_2124_, lean_object* v_x_2125_){
_start:
{
if (lean_obj_tag(v_x_2123_) == 0)
{
lean_object* v_es_2126_; lean_object* v___x_2127_; size_t v___x_2128_; size_t v___x_2129_; lean_object* v_j_2130_; lean_object* v___x_2131_; 
v_es_2126_ = lean_ctor_get(v_x_2123_, 0);
v___x_2127_ = lean_box(2);
v___x_2128_ = ((size_t)31ULL);
v___x_2129_ = lean_usize_land(v_x_2124_, v___x_2128_);
v_j_2130_ = lean_usize_to_nat(v___x_2129_);
v___x_2131_ = lean_array_get_borrowed(v___x_2127_, v_es_2126_, v_j_2130_);
lean_dec(v_j_2130_);
switch(lean_obj_tag(v___x_2131_))
{
case 0:
{
lean_object* v_key_2132_; lean_object* v_val_2133_; uint8_t v___x_2134_; 
v_key_2132_ = lean_ctor_get(v___x_2131_, 0);
v_val_2133_ = lean_ctor_get(v___x_2131_, 1);
v___x_2134_ = lean_name_eq(v_x_2125_, v_key_2132_);
if (v___x_2134_ == 0)
{
lean_object* v___x_2135_; 
v___x_2135_ = lean_box(0);
return v___x_2135_;
}
else
{
lean_object* v___x_2136_; 
lean_inc(v_val_2133_);
v___x_2136_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2136_, 0, v_val_2133_);
return v___x_2136_;
}
}
case 1:
{
lean_object* v_node_2137_; size_t v___x_2138_; size_t v___x_2139_; 
v_node_2137_ = lean_ctor_get(v___x_2131_, 0);
v___x_2138_ = ((size_t)5ULL);
v___x_2139_ = lean_usize_shift_right(v_x_2124_, v___x_2138_);
v_x_2123_ = v_node_2137_;
v_x_2124_ = v___x_2139_;
goto _start;
}
default: 
{
lean_object* v___x_2141_; 
v___x_2141_ = lean_box(0);
return v___x_2141_;
}
}
}
else
{
lean_object* v_ks_2142_; lean_object* v_vs_2143_; lean_object* v___x_2144_; lean_object* v___x_2145_; 
v_ks_2142_ = lean_ctor_get(v_x_2123_, 0);
v_vs_2143_ = lean_ctor_get(v_x_2123_, 1);
v___x_2144_ = lean_unsigned_to_nat(0u);
v___x_2145_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0_spec__0_spec__1___redArg(v_ks_2142_, v_vs_2143_, v___x_2144_, v_x_2125_);
return v___x_2145_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0_spec__0___redArg___boxed(lean_object* v_x_2146_, lean_object* v_x_2147_, lean_object* v_x_2148_){
_start:
{
size_t v_x_409__boxed_2149_; lean_object* v_res_2150_; 
v_x_409__boxed_2149_ = lean_unbox_usize(v_x_2147_);
lean_dec(v_x_2147_);
v_res_2150_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0_spec__0___redArg(v_x_2146_, v_x_409__boxed_2149_, v_x_2148_);
lean_dec(v_x_2148_);
lean_dec_ref(v_x_2146_);
return v_res_2150_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0___redArg(lean_object* v_x_2151_, lean_object* v_x_2152_){
_start:
{
uint64_t v___y_2154_; 
if (lean_obj_tag(v_x_2152_) == 0)
{
uint64_t v___x_2157_; 
v___x_2157_ = 1723ULL;
v___y_2154_ = v___x_2157_;
goto v___jp_2153_;
}
else
{
uint64_t v_hash_2158_; 
v_hash_2158_ = lean_ctor_get_uint64(v_x_2152_, sizeof(void*)*2);
v___y_2154_ = v_hash_2158_;
goto v___jp_2153_;
}
v___jp_2153_:
{
size_t v___x_2155_; lean_object* v___x_2156_; 
v___x_2155_ = lean_uint64_to_usize(v___y_2154_);
v___x_2156_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0_spec__0___redArg(v_x_2151_, v___x_2155_, v_x_2152_);
return v___x_2156_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0___redArg___boxed(lean_object* v_x_2159_, lean_object* v_x_2160_){
_start:
{
lean_object* v_res_2161_; 
v_res_2161_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0___redArg(v_x_2159_, v_x_2160_);
lean_dec(v_x_2160_);
lean_dec_ref(v_x_2159_);
return v_res_2161_;
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__1___redArg(lean_object* v_as_2162_, lean_object* v_k_2163_, lean_object* v_x_2164_, lean_object* v_x_2165_){
_start:
{
lean_object* v___x_2166_; lean_object* v___x_2167_; lean_object* v_m_2168_; lean_object* v_a_2169_; uint8_t v___x_2170_; 
v___x_2166_ = lean_nat_add(v_x_2164_, v_x_2165_);
v___x_2167_ = lean_unsigned_to_nat(1u);
v_m_2168_ = lean_nat_shiftr(v___x_2166_, v___x_2167_);
lean_dec(v___x_2166_);
v_a_2169_ = lean_array_fget_borrowed(v_as_2162_, v_m_2168_);
v___x_2170_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__2___redArg___lam__0(v_a_2169_, v_k_2163_);
if (v___x_2170_ == 0)
{
uint8_t v___x_2171_; 
lean_dec(v_x_2165_);
v___x_2171_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__2___redArg___lam__0(v_k_2163_, v_a_2169_);
if (v___x_2171_ == 0)
{
lean_object* v___x_2172_; 
lean_dec(v_m_2168_);
lean_dec(v_x_2164_);
lean_inc(v_a_2169_);
v___x_2172_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2172_, 0, v_a_2169_);
return v___x_2172_;
}
else
{
lean_object* v___x_2173_; uint8_t v___x_2174_; 
v___x_2173_ = lean_unsigned_to_nat(0u);
v___x_2174_ = lean_nat_dec_eq(v_m_2168_, v___x_2173_);
if (v___x_2174_ == 0)
{
lean_object* v___x_2175_; uint8_t v___x_2176_; 
v___x_2175_ = lean_nat_sub(v_m_2168_, v___x_2167_);
lean_dec(v_m_2168_);
v___x_2176_ = lean_nat_dec_lt(v___x_2175_, v_x_2164_);
if (v___x_2176_ == 0)
{
v_x_2165_ = v___x_2175_;
goto _start;
}
else
{
lean_object* v___x_2178_; 
lean_dec(v___x_2175_);
lean_dec(v_x_2164_);
v___x_2178_ = lean_box(0);
return v___x_2178_;
}
}
else
{
lean_object* v___x_2179_; 
lean_dec(v_m_2168_);
lean_dec(v_x_2164_);
v___x_2179_ = lean_box(0);
return v___x_2179_;
}
}
}
else
{
lean_object* v___x_2180_; uint8_t v___x_2181_; 
lean_dec(v_x_2164_);
v___x_2180_ = lean_nat_add(v_m_2168_, v___x_2167_);
lean_dec(v_m_2168_);
v___x_2181_ = lean_nat_dec_le(v___x_2180_, v_x_2165_);
if (v___x_2181_ == 0)
{
lean_object* v___x_2182_; 
lean_dec(v___x_2180_);
lean_dec(v_x_2165_);
v___x_2182_ = lean_box(0);
return v___x_2182_;
}
else
{
v_x_2164_ = v___x_2180_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__1___redArg___boxed(lean_object* v_as_2184_, lean_object* v_k_2185_, lean_object* v_x_2186_, lean_object* v_x_2187_){
_start:
{
lean_object* v_res_2188_; 
v_res_2188_ = l_Array_binSearchAux___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__1___redArg(v_as_2184_, v_k_2185_, v_x_2186_, v_x_2187_);
lean_dec_ref(v_k_2185_);
lean_dec_ref(v_as_2184_);
return v_res_2188_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f___closed__0(void){
_start:
{
lean_object* v___x_2189_; 
v___x_2189_ = l_Lean_PersistentHashMap_instInhabited___redArg();
return v___x_2189_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f___closed__1(void){
_start:
{
lean_object* v___x_2190_; lean_object* v___x_2191_; 
v___x_2190_ = lean_obj_once(&l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f___closed__0, &l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f___closed__0_once, _init_l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f___closed__0);
v___x_2191_ = lean_thunk_pure(v___x_2190_);
return v___x_2191_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f___closed__2(void){
_start:
{
lean_object* v___x_2192_; lean_object* v___x_2193_; lean_object* v___x_2194_; 
v___x_2192_ = lean_obj_once(&l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f___closed__1, &l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f___closed__1_once, _init_l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f___closed__1);
v___x_2193_ = lean_box(0);
v___x_2194_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2194_, 0, v___x_2193_);
lean_ctor_set(v___x_2194_, 1, v___x_2192_);
return v___x_2194_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f___closed__3(void){
_start:
{
lean_object* v___x_2195_; lean_object* v___x_2196_; 
v___x_2195_ = lean_obj_once(&l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f___closed__2, &l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f___closed__2_once, _init_l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f___closed__2);
v___x_2196_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_2195_);
return v___x_2196_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f(lean_object* v_env_2197_, lean_object* v_fid_2198_){
_start:
{
lean_object* v___x_2199_; lean_object* v___x_2200_; lean_object* v___x_2212_; 
v___x_2199_ = lean_obj_once(&l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f___closed__2, &l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f___closed__2_once, _init_l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f___closed__2);
v___x_2200_ = l_Lean_Compiler_LCNF_UnreachableBranches_functionSummariesExt;
v___x_2212_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_2197_, v_fid_2198_);
if (lean_obj_tag(v___x_2212_) == 0)
{
goto v___jp_2201_;
}
else
{
lean_object* v_val_2213_; lean_object* v___x_2235_; lean_object* v___x_2236_; lean_object* v___x_2237_; uint8_t v___x_2238_; 
v_val_2213_ = lean_ctor_get(v___x_2212_, 0);
lean_inc(v_val_2213_);
lean_dec_ref_known(v___x_2212_, 1);
v___x_2235_ = l_Lean_PersistentEnvExtension_getModuleIREntries___redArg(v___x_2199_, v___x_2200_, v_env_2197_, v_val_2213_);
v___x_2236_ = lean_unsigned_to_nat(0u);
v___x_2237_ = lean_array_get_size(v___x_2235_);
v___x_2238_ = lean_nat_dec_lt(v___x_2236_, v___x_2237_);
if (v___x_2238_ == 0)
{
lean_dec_ref(v___x_2235_);
goto v___jp_2214_;
}
else
{
lean_object* v___x_2239_; lean_object* v___x_2240_; uint8_t v___x_2241_; 
v___x_2239_ = lean_unsigned_to_nat(1u);
v___x_2240_ = lean_nat_sub(v___x_2237_, v___x_2239_);
v___x_2241_ = lean_nat_dec_le(v___x_2236_, v___x_2240_);
if (v___x_2241_ == 0)
{
lean_dec(v___x_2240_);
lean_dec_ref(v___x_2235_);
goto v___jp_2214_;
}
else
{
lean_object* v___x_2242_; lean_object* v___x_2243_; lean_object* v___x_2244_; 
v___x_2242_ = lean_box(0);
lean_inc(v_fid_2198_);
v___x_2243_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2243_, 0, v_fid_2198_);
lean_ctor_set(v___x_2243_, 1, v___x_2242_);
v___x_2244_ = l_Array_binSearchAux___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__1___redArg(v___x_2235_, v___x_2243_, v___x_2236_, v___x_2240_);
lean_dec_ref_known(v___x_2243_, 2);
lean_dec_ref(v___x_2235_);
if (lean_obj_tag(v___x_2244_) == 0)
{
goto v___jp_2214_;
}
else
{
lean_object* v_val_2245_; lean_object* v___x_2247_; uint8_t v_isShared_2248_; uint8_t v_isSharedCheck_2253_; 
lean_dec(v_val_2213_);
lean_dec(v_fid_2198_);
v_val_2245_ = lean_ctor_get(v___x_2244_, 0);
v_isSharedCheck_2253_ = !lean_is_exclusive(v___x_2244_);
if (v_isSharedCheck_2253_ == 0)
{
v___x_2247_ = v___x_2244_;
v_isShared_2248_ = v_isSharedCheck_2253_;
goto v_resetjp_2246_;
}
else
{
lean_inc(v_val_2245_);
lean_dec(v___x_2244_);
v___x_2247_ = lean_box(0);
v_isShared_2248_ = v_isSharedCheck_2253_;
goto v_resetjp_2246_;
}
v_resetjp_2246_:
{
lean_object* v_snd_2249_; lean_object* v___x_2251_; 
v_snd_2249_ = lean_ctor_get(v_val_2245_, 1);
lean_inc(v_snd_2249_);
lean_dec(v_val_2245_);
if (v_isShared_2248_ == 0)
{
lean_ctor_set(v___x_2247_, 0, v_snd_2249_);
v___x_2251_ = v___x_2247_;
goto v_reusejp_2250_;
}
else
{
lean_object* v_reuseFailAlloc_2252_; 
v_reuseFailAlloc_2252_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2252_, 0, v_snd_2249_);
v___x_2251_ = v_reuseFailAlloc_2252_;
goto v_reusejp_2250_;
}
v_reusejp_2250_:
{
return v___x_2251_;
}
}
}
}
}
v___jp_2214_:
{
uint8_t v___x_2215_; lean_object* v___x_2216_; lean_object* v___x_2217_; lean_object* v___x_2218_; uint8_t v___x_2219_; 
v___x_2215_ = 0;
v___x_2216_ = l_Lean_PersistentEnvExtension_getModuleEntries___redArg(v___x_2199_, v___x_2200_, v_env_2197_, v_val_2213_, v___x_2215_);
lean_dec(v_val_2213_);
v___x_2217_ = lean_unsigned_to_nat(0u);
v___x_2218_ = lean_array_get_size(v___x_2216_);
v___x_2219_ = lean_nat_dec_lt(v___x_2217_, v___x_2218_);
if (v___x_2219_ == 0)
{
lean_dec_ref(v___x_2216_);
goto v___jp_2201_;
}
else
{
lean_object* v___x_2220_; lean_object* v___x_2221_; uint8_t v___x_2222_; 
v___x_2220_ = lean_unsigned_to_nat(1u);
v___x_2221_ = lean_nat_sub(v___x_2218_, v___x_2220_);
v___x_2222_ = lean_nat_dec_le(v___x_2217_, v___x_2221_);
if (v___x_2222_ == 0)
{
lean_dec(v___x_2221_);
lean_dec_ref(v___x_2216_);
goto v___jp_2201_;
}
else
{
lean_object* v___x_2223_; lean_object* v___x_2224_; lean_object* v___x_2225_; 
v___x_2223_ = lean_box(0);
lean_inc(v_fid_2198_);
v___x_2224_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2224_, 0, v_fid_2198_);
lean_ctor_set(v___x_2224_, 1, v___x_2223_);
v___x_2225_ = l_Array_binSearchAux___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__1___redArg(v___x_2216_, v___x_2224_, v___x_2217_, v___x_2221_);
lean_dec_ref_known(v___x_2224_, 2);
lean_dec_ref(v___x_2216_);
if (lean_obj_tag(v___x_2225_) == 0)
{
goto v___jp_2201_;
}
else
{
lean_object* v_val_2226_; lean_object* v___x_2228_; uint8_t v_isShared_2229_; uint8_t v_isSharedCheck_2234_; 
lean_dec(v_fid_2198_);
v_val_2226_ = lean_ctor_get(v___x_2225_, 0);
v_isSharedCheck_2234_ = !lean_is_exclusive(v___x_2225_);
if (v_isSharedCheck_2234_ == 0)
{
v___x_2228_ = v___x_2225_;
v_isShared_2229_ = v_isSharedCheck_2234_;
goto v_resetjp_2227_;
}
else
{
lean_inc(v_val_2226_);
lean_dec(v___x_2225_);
v___x_2228_ = lean_box(0);
v_isShared_2229_ = v_isSharedCheck_2234_;
goto v_resetjp_2227_;
}
v_resetjp_2227_:
{
lean_object* v_snd_2230_; lean_object* v___x_2232_; 
v_snd_2230_ = lean_ctor_get(v_val_2226_, 1);
lean_inc(v_snd_2230_);
lean_dec(v_val_2226_);
if (v_isShared_2229_ == 0)
{
lean_ctor_set(v___x_2228_, 0, v_snd_2230_);
v___x_2232_ = v___x_2228_;
goto v_reusejp_2231_;
}
else
{
lean_object* v_reuseFailAlloc_2233_; 
v_reuseFailAlloc_2233_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2233_, 0, v_snd_2230_);
v___x_2232_ = v_reuseFailAlloc_2233_;
goto v_reusejp_2231_;
}
v_reusejp_2231_:
{
return v___x_2232_;
}
}
}
}
}
}
}
v___jp_2201_:
{
lean_object* v_toEnvExtension_2202_; lean_object* v_asyncMode_2203_; lean_object* v___x_2204_; uint8_t v___x_2205_; lean_object* v___x_2206_; lean_object* v___x_2207_; lean_object* v_state_2208_; lean_object* v_snd_2209_; lean_object* v___x_2210_; lean_object* v___x_2211_; 
v_toEnvExtension_2202_ = lean_ctor_get(v___x_2200_, 0);
v_asyncMode_2203_ = lean_ctor_get(v_toEnvExtension_2202_, 2);
v___x_2204_ = lean_box(0);
v___x_2205_ = 0;
v___x_2206_ = lean_obj_once(&l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f___closed__3, &l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f___closed__3_once, _init_l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f___closed__3);
v___x_2207_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_2206_, v_toEnvExtension_2202_, v_env_2197_, v_asyncMode_2203_, v___x_2204_, v___x_2205_);
v_state_2208_ = lean_ctor_get(v___x_2207_, 1);
lean_inc(v_state_2208_);
lean_dec(v___x_2207_);
v_snd_2209_ = lean_ctor_get(v_state_2208_, 1);
lean_inc(v_snd_2209_);
lean_dec(v_state_2208_);
v___x_2210_ = lean_thunk_get_own(v_snd_2209_);
lean_dec(v_snd_2209_);
v___x_2211_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0___redArg(v___x_2210_, v_fid_2198_);
lean_dec(v_fid_2198_);
lean_dec(v___x_2210_);
return v___x_2211_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f___boxed(lean_object* v_env_2254_, lean_object* v_fid_2255_){
_start:
{
lean_object* v_res_2256_; 
v_res_2256_ = l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f(v_env_2254_, v_fid_2255_);
lean_dec_ref(v_env_2254_);
return v_res_2256_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0(lean_object* v_00_u03b2_2257_, lean_object* v_x_2258_, lean_object* v_x_2259_){
_start:
{
lean_object* v___x_2260_; 
v___x_2260_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0___redArg(v_x_2258_, v_x_2259_);
return v___x_2260_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0___boxed(lean_object* v_00_u03b2_2261_, lean_object* v_x_2262_, lean_object* v_x_2263_){
_start:
{
lean_object* v_res_2264_; 
v_res_2264_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0(v_00_u03b2_2261_, v_x_2262_, v_x_2263_);
lean_dec(v_x_2263_);
lean_dec_ref(v_x_2262_);
return v_res_2264_;
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__1(lean_object* v_as_2265_, lean_object* v_k_2266_, lean_object* v_x_2267_, lean_object* v_x_2268_, lean_object* v_x_2269_){
_start:
{
lean_object* v___x_2270_; 
v___x_2270_ = l_Array_binSearchAux___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__1___redArg(v_as_2265_, v_k_2266_, v_x_2267_, v_x_2268_);
return v___x_2270_;
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__1___boxed(lean_object* v_as_2271_, lean_object* v_k_2272_, lean_object* v_x_2273_, lean_object* v_x_2274_, lean_object* v_x_2275_){
_start:
{
lean_object* v_res_2276_; 
v_res_2276_ = l_Array_binSearchAux___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__1(v_as_2271_, v_k_2272_, v_x_2273_, v_x_2274_, v_x_2275_);
lean_dec_ref(v_k_2272_);
lean_dec_ref(v_as_2271_);
return v_res_2276_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0_spec__0(lean_object* v_00_u03b2_2277_, lean_object* v_x_2278_, size_t v_x_2279_, lean_object* v_x_2280_){
_start:
{
lean_object* v___x_2281_; 
v___x_2281_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0_spec__0___redArg(v_x_2278_, v_x_2279_, v_x_2280_);
return v___x_2281_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0_spec__0___boxed(lean_object* v_00_u03b2_2282_, lean_object* v_x_2283_, lean_object* v_x_2284_, lean_object* v_x_2285_){
_start:
{
size_t v_x_651__boxed_2286_; lean_object* v_res_2287_; 
v_x_651__boxed_2286_ = lean_unbox_usize(v_x_2284_);
lean_dec(v_x_2284_);
v_res_2287_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0_spec__0(v_00_u03b2_2282_, v_x_2283_, v_x_651__boxed_2286_, v_x_2285_);
lean_dec(v_x_2285_);
lean_dec_ref(v_x_2283_);
return v_res_2287_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_2288_, lean_object* v_keys_2289_, lean_object* v_vals_2290_, lean_object* v_heq_2291_, lean_object* v_i_2292_, lean_object* v_k_2293_){
_start:
{
lean_object* v___x_2294_; 
v___x_2294_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0_spec__0_spec__1___redArg(v_keys_2289_, v_vals_2290_, v_i_2292_, v_k_2293_);
return v___x_2294_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_2295_, lean_object* v_keys_2296_, lean_object* v_vals_2297_, lean_object* v_heq_2298_, lean_object* v_i_2299_, lean_object* v_k_2300_){
_start:
{
lean_object* v_res_2301_; 
v_res_2301_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0_spec__0_spec__1(v_00_u03b2_2295_, v_keys_2296_, v_vals_2297_, v_heq_2298_, v_i_2299_, v_k_2300_);
lean_dec(v_k_2300_);
lean_dec_ref(v_vals_2297_);
lean_dec_ref(v_keys_2296_);
return v_res_2301_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_UnreachableBranches_getAssignment___redArg___closed__0(void){
_start:
{
lean_object* v___x_2302_; 
v___x_2302_ = l_Std_HashMap_instInhabited___redArg();
return v___x_2302_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_getAssignment___redArg(lean_object* v_a_2303_, lean_object* v_a_2304_){
_start:
{
lean_object* v___x_2306_; lean_object* v___x_2307_; lean_object* v_assignments_2308_; lean_object* v_currFnIdx_2309_; lean_object* v___x_2310_; lean_object* v___x_2311_; 
v___x_2306_ = lean_obj_once(&l_Lean_Compiler_LCNF_UnreachableBranches_getAssignment___redArg___closed__0, &l_Lean_Compiler_LCNF_UnreachableBranches_getAssignment___redArg___closed__0_once, _init_l_Lean_Compiler_LCNF_UnreachableBranches_getAssignment___redArg___closed__0);
v___x_2307_ = lean_st_ref_get(v_a_2304_);
v_assignments_2308_ = lean_ctor_get(v___x_2307_, 0);
lean_inc_ref(v_assignments_2308_);
lean_dec(v___x_2307_);
v_currFnIdx_2309_ = lean_ctor_get(v_a_2303_, 1);
v___x_2310_ = lean_array_get(v___x_2306_, v_assignments_2308_, v_currFnIdx_2309_);
lean_dec_ref(v_assignments_2308_);
v___x_2311_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2311_, 0, v___x_2310_);
return v___x_2311_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_getAssignment___redArg___boxed(lean_object* v_a_2312_, lean_object* v_a_2313_, lean_object* v_a_2314_){
_start:
{
lean_object* v_res_2315_; 
v_res_2315_ = l_Lean_Compiler_LCNF_UnreachableBranches_getAssignment___redArg(v_a_2312_, v_a_2313_);
lean_dec(v_a_2313_);
lean_dec_ref(v_a_2312_);
return v_res_2315_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_getAssignment(lean_object* v_a_2316_, lean_object* v_a_2317_, lean_object* v_a_2318_, lean_object* v_a_2319_, lean_object* v_a_2320_, lean_object* v_a_2321_){
_start:
{
lean_object* v___x_2323_; 
v___x_2323_ = l_Lean_Compiler_LCNF_UnreachableBranches_getAssignment___redArg(v_a_2316_, v_a_2317_);
return v___x_2323_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_getAssignment___boxed(lean_object* v_a_2324_, lean_object* v_a_2325_, lean_object* v_a_2326_, lean_object* v_a_2327_, lean_object* v_a_2328_, lean_object* v_a_2329_, lean_object* v_a_2330_){
_start:
{
lean_object* v_res_2331_; 
v_res_2331_ = l_Lean_Compiler_LCNF_UnreachableBranches_getAssignment(v_a_2324_, v_a_2325_, v_a_2326_, v_a_2327_, v_a_2328_, v_a_2329_);
lean_dec(v_a_2329_);
lean_dec_ref(v_a_2328_);
lean_dec(v_a_2327_);
lean_dec_ref(v_a_2326_);
lean_dec(v_a_2325_);
lean_dec_ref(v_a_2324_);
return v_res_2331_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_getFunVal___redArg(lean_object* v_funIdx_2332_, lean_object* v_a_2333_){
_start:
{
lean_object* v___x_2335_; lean_object* v___x_2336_; lean_object* v_funVals_2337_; lean_object* v___x_2338_; lean_object* v___x_2339_; 
v___x_2335_ = lean_box(0);
v___x_2336_ = lean_st_ref_get(v_a_2333_);
v_funVals_2337_ = lean_ctor_get(v___x_2336_, 1);
lean_inc_ref(v_funVals_2337_);
lean_dec(v___x_2336_);
v___x_2338_ = lean_array_get(v___x_2335_, v_funVals_2337_, v_funIdx_2332_);
lean_dec_ref(v_funVals_2337_);
v___x_2339_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2339_, 0, v___x_2338_);
return v___x_2339_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_getFunVal___redArg___boxed(lean_object* v_funIdx_2340_, lean_object* v_a_2341_, lean_object* v_a_2342_){
_start:
{
lean_object* v_res_2343_; 
v_res_2343_ = l_Lean_Compiler_LCNF_UnreachableBranches_getFunVal___redArg(v_funIdx_2340_, v_a_2341_);
lean_dec(v_a_2341_);
lean_dec(v_funIdx_2340_);
return v_res_2343_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_getFunVal(lean_object* v_funIdx_2344_, lean_object* v_a_2345_, lean_object* v_a_2346_, lean_object* v_a_2347_, lean_object* v_a_2348_, lean_object* v_a_2349_, lean_object* v_a_2350_){
_start:
{
lean_object* v___x_2352_; 
v___x_2352_ = l_Lean_Compiler_LCNF_UnreachableBranches_getFunVal___redArg(v_funIdx_2344_, v_a_2346_);
return v___x_2352_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_getFunVal___boxed(lean_object* v_funIdx_2353_, lean_object* v_a_2354_, lean_object* v_a_2355_, lean_object* v_a_2356_, lean_object* v_a_2357_, lean_object* v_a_2358_, lean_object* v_a_2359_, lean_object* v_a_2360_){
_start:
{
lean_object* v_res_2361_; 
v_res_2361_ = l_Lean_Compiler_LCNF_UnreachableBranches_getFunVal(v_funIdx_2353_, v_a_2354_, v_a_2355_, v_a_2356_, v_a_2357_, v_a_2358_, v_a_2359_);
lean_dec(v_a_2359_);
lean_dec_ref(v_a_2358_);
lean_dec(v_a_2357_);
lean_dec_ref(v_a_2356_);
lean_dec(v_a_2355_);
lean_dec_ref(v_a_2354_);
lean_dec(v_funIdx_2353_);
return v_res_2361_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_findFunVal_x3f_spec__0(lean_object* v_declName_2362_, lean_object* v_as_2363_, lean_object* v_j_2364_){
_start:
{
lean_object* v___x_2365_; uint8_t v___x_2366_; 
v___x_2365_ = lean_array_get_size(v_as_2363_);
v___x_2366_ = lean_nat_dec_lt(v_j_2364_, v___x_2365_);
if (v___x_2366_ == 0)
{
lean_object* v___x_2367_; 
lean_dec(v_j_2364_);
v___x_2367_ = lean_box(0);
return v___x_2367_;
}
else
{
lean_object* v___x_2368_; lean_object* v_toSignature_2369_; lean_object* v_name_2370_; uint8_t v___x_2371_; 
v___x_2368_ = lean_array_fget_borrowed(v_as_2363_, v_j_2364_);
v_toSignature_2369_ = lean_ctor_get(v___x_2368_, 0);
v_name_2370_ = lean_ctor_get(v_toSignature_2369_, 0);
v___x_2371_ = lean_name_eq(v_name_2370_, v_declName_2362_);
if (v___x_2371_ == 0)
{
lean_object* v___x_2372_; lean_object* v___x_2373_; 
v___x_2372_ = lean_unsigned_to_nat(1u);
v___x_2373_ = lean_nat_add(v_j_2364_, v___x_2372_);
lean_dec(v_j_2364_);
v_j_2364_ = v___x_2373_;
goto _start;
}
else
{
lean_object* v___x_2375_; 
v___x_2375_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2375_, 0, v_j_2364_);
return v___x_2375_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_findFunVal_x3f_spec__0___boxed(lean_object* v_declName_2376_, lean_object* v_as_2377_, lean_object* v_j_2378_){
_start:
{
lean_object* v_res_2379_; 
v_res_2379_ = l_Array_findIdx_x3f_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_findFunVal_x3f_spec__0(v_declName_2376_, v_as_2377_, v_j_2378_);
lean_dec_ref(v_as_2377_);
lean_dec(v_declName_2376_);
return v_res_2379_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_findFunVal_x3f___redArg(lean_object* v_declName_2380_, lean_object* v_a_2381_, lean_object* v_a_2382_){
_start:
{
lean_object* v_decls_2384_; lean_object* v___x_2385_; lean_object* v___x_2386_; 
v_decls_2384_ = lean_ctor_get(v_a_2381_, 0);
v___x_2385_ = lean_unsigned_to_nat(0u);
v___x_2386_ = l_Array_findIdx_x3f_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_findFunVal_x3f_spec__0(v_declName_2380_, v_decls_2384_, v___x_2385_);
if (lean_obj_tag(v___x_2386_) == 0)
{
lean_object* v___x_2387_; lean_object* v___x_2388_; 
v___x_2387_ = lean_box(0);
v___x_2388_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2388_, 0, v___x_2387_);
return v___x_2388_;
}
else
{
lean_object* v_val_2389_; lean_object* v___x_2391_; uint8_t v_isShared_2392_; uint8_t v_isSharedCheck_2405_; 
v_val_2389_ = lean_ctor_get(v___x_2386_, 0);
v_isSharedCheck_2405_ = !lean_is_exclusive(v___x_2386_);
if (v_isSharedCheck_2405_ == 0)
{
v___x_2391_ = v___x_2386_;
v_isShared_2392_ = v_isSharedCheck_2405_;
goto v_resetjp_2390_;
}
else
{
lean_inc(v_val_2389_);
lean_dec(v___x_2386_);
v___x_2391_ = lean_box(0);
v_isShared_2392_ = v_isSharedCheck_2405_;
goto v_resetjp_2390_;
}
v_resetjp_2390_:
{
lean_object* v___x_2393_; lean_object* v_a_2394_; lean_object* v___x_2396_; uint8_t v_isShared_2397_; uint8_t v_isSharedCheck_2404_; 
v___x_2393_ = l_Lean_Compiler_LCNF_UnreachableBranches_getFunVal___redArg(v_val_2389_, v_a_2382_);
lean_dec(v_val_2389_);
v_a_2394_ = lean_ctor_get(v___x_2393_, 0);
v_isSharedCheck_2404_ = !lean_is_exclusive(v___x_2393_);
if (v_isSharedCheck_2404_ == 0)
{
v___x_2396_ = v___x_2393_;
v_isShared_2397_ = v_isSharedCheck_2404_;
goto v_resetjp_2395_;
}
else
{
lean_inc(v_a_2394_);
lean_dec(v___x_2393_);
v___x_2396_ = lean_box(0);
v_isShared_2397_ = v_isSharedCheck_2404_;
goto v_resetjp_2395_;
}
v_resetjp_2395_:
{
lean_object* v___x_2399_; 
if (v_isShared_2392_ == 0)
{
lean_ctor_set(v___x_2391_, 0, v_a_2394_);
v___x_2399_ = v___x_2391_;
goto v_reusejp_2398_;
}
else
{
lean_object* v_reuseFailAlloc_2403_; 
v_reuseFailAlloc_2403_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2403_, 0, v_a_2394_);
v___x_2399_ = v_reuseFailAlloc_2403_;
goto v_reusejp_2398_;
}
v_reusejp_2398_:
{
lean_object* v___x_2401_; 
if (v_isShared_2397_ == 0)
{
lean_ctor_set(v___x_2396_, 0, v___x_2399_);
v___x_2401_ = v___x_2396_;
goto v_reusejp_2400_;
}
else
{
lean_object* v_reuseFailAlloc_2402_; 
v_reuseFailAlloc_2402_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2402_, 0, v___x_2399_);
v___x_2401_ = v_reuseFailAlloc_2402_;
goto v_reusejp_2400_;
}
v_reusejp_2400_:
{
return v___x_2401_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_findFunVal_x3f___redArg___boxed(lean_object* v_declName_2406_, lean_object* v_a_2407_, lean_object* v_a_2408_, lean_object* v_a_2409_){
_start:
{
lean_object* v_res_2410_; 
v_res_2410_ = l_Lean_Compiler_LCNF_UnreachableBranches_findFunVal_x3f___redArg(v_declName_2406_, v_a_2407_, v_a_2408_);
lean_dec(v_a_2408_);
lean_dec_ref(v_a_2407_);
lean_dec(v_declName_2406_);
return v_res_2410_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_findFunVal_x3f(lean_object* v_declName_2411_, lean_object* v_a_2412_, lean_object* v_a_2413_, lean_object* v_a_2414_, lean_object* v_a_2415_, lean_object* v_a_2416_, lean_object* v_a_2417_){
_start:
{
lean_object* v___x_2419_; 
v___x_2419_ = l_Lean_Compiler_LCNF_UnreachableBranches_findFunVal_x3f___redArg(v_declName_2411_, v_a_2412_, v_a_2413_);
return v___x_2419_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_findFunVal_x3f___boxed(lean_object* v_declName_2420_, lean_object* v_a_2421_, lean_object* v_a_2422_, lean_object* v_a_2423_, lean_object* v_a_2424_, lean_object* v_a_2425_, lean_object* v_a_2426_, lean_object* v_a_2427_){
_start:
{
lean_object* v_res_2428_; 
v_res_2428_ = l_Lean_Compiler_LCNF_UnreachableBranches_findFunVal_x3f(v_declName_2420_, v_a_2421_, v_a_2422_, v_a_2423_, v_a_2424_, v_a_2425_, v_a_2426_);
lean_dec(v_a_2426_);
lean_dec_ref(v_a_2425_);
lean_dec(v_a_2424_);
lean_dec_ref(v_a_2423_);
lean_dec(v_a_2422_);
lean_dec_ref(v_a_2421_);
lean_dec(v_declName_2420_);
return v_res_2428_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_modifyAssignment___redArg(lean_object* v_f_2429_, lean_object* v_a_2430_, lean_object* v_a_2431_){
_start:
{
lean_object* v_currFnIdx_2433_; lean_object* v___x_2434_; lean_object* v_assignments_2435_; lean_object* v_funVals_2436_; lean_object* v___x_2438_; uint8_t v_isShared_2439_; uint8_t v_isSharedCheck_2454_; 
v_currFnIdx_2433_ = lean_ctor_get(v_a_2430_, 1);
v___x_2434_ = lean_st_ref_take(v_a_2431_);
v_assignments_2435_ = lean_ctor_get(v___x_2434_, 0);
v_funVals_2436_ = lean_ctor_get(v___x_2434_, 1);
v_isSharedCheck_2454_ = !lean_is_exclusive(v___x_2434_);
if (v_isSharedCheck_2454_ == 0)
{
v___x_2438_ = v___x_2434_;
v_isShared_2439_ = v_isSharedCheck_2454_;
goto v_resetjp_2437_;
}
else
{
lean_inc(v_funVals_2436_);
lean_inc(v_assignments_2435_);
lean_dec(v___x_2434_);
v___x_2438_ = lean_box(0);
v_isShared_2439_ = v_isSharedCheck_2454_;
goto v_resetjp_2437_;
}
v_resetjp_2437_:
{
lean_object* v___x_2440_; lean_object* v___y_2442_; lean_object* v___x_2448_; uint8_t v___x_2449_; 
v___x_2440_ = lean_box(0);
v___x_2448_ = lean_array_get_size(v_assignments_2435_);
v___x_2449_ = lean_nat_dec_lt(v_currFnIdx_2433_, v___x_2448_);
if (v___x_2449_ == 0)
{
lean_dec_ref(v_f_2429_);
v___y_2442_ = v_assignments_2435_;
goto v___jp_2441_;
}
else
{
lean_object* v_v_2450_; lean_object* v_xs_x27_2451_; lean_object* v___x_2452_; lean_object* v___x_2453_; 
v_v_2450_ = lean_array_fget(v_assignments_2435_, v_currFnIdx_2433_);
v_xs_x27_2451_ = lean_array_fset(v_assignments_2435_, v_currFnIdx_2433_, v___x_2440_);
v___x_2452_ = lean_apply_1(v_f_2429_, v_v_2450_);
v___x_2453_ = lean_array_fset(v_xs_x27_2451_, v_currFnIdx_2433_, v___x_2452_);
v___y_2442_ = v___x_2453_;
goto v___jp_2441_;
}
v___jp_2441_:
{
lean_object* v___x_2444_; 
if (v_isShared_2439_ == 0)
{
lean_ctor_set(v___x_2438_, 0, v___y_2442_);
v___x_2444_ = v___x_2438_;
goto v_reusejp_2443_;
}
else
{
lean_object* v_reuseFailAlloc_2447_; 
v_reuseFailAlloc_2447_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2447_, 0, v___y_2442_);
lean_ctor_set(v_reuseFailAlloc_2447_, 1, v_funVals_2436_);
v___x_2444_ = v_reuseFailAlloc_2447_;
goto v_reusejp_2443_;
}
v_reusejp_2443_:
{
lean_object* v___x_2445_; lean_object* v___x_2446_; 
v___x_2445_ = lean_st_ref_put(v_a_2431_, v___x_2444_);
v___x_2446_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2446_, 0, v___x_2440_);
return v___x_2446_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_modifyAssignment___redArg___boxed(lean_object* v_f_2455_, lean_object* v_a_2456_, lean_object* v_a_2457_, lean_object* v_a_2458_){
_start:
{
lean_object* v_res_2459_; 
v_res_2459_ = l_Lean_Compiler_LCNF_UnreachableBranches_modifyAssignment___redArg(v_f_2455_, v_a_2456_, v_a_2457_);
lean_dec(v_a_2457_);
lean_dec_ref(v_a_2456_);
return v_res_2459_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_modifyAssignment(lean_object* v_f_2460_, lean_object* v_a_2461_, lean_object* v_a_2462_, lean_object* v_a_2463_, lean_object* v_a_2464_, lean_object* v_a_2465_, lean_object* v_a_2466_){
_start:
{
lean_object* v___x_2468_; 
v___x_2468_ = l_Lean_Compiler_LCNF_UnreachableBranches_modifyAssignment___redArg(v_f_2460_, v_a_2461_, v_a_2462_);
return v___x_2468_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_modifyAssignment___boxed(lean_object* v_f_2469_, lean_object* v_a_2470_, lean_object* v_a_2471_, lean_object* v_a_2472_, lean_object* v_a_2473_, lean_object* v_a_2474_, lean_object* v_a_2475_, lean_object* v_a_2476_){
_start:
{
lean_object* v_res_2477_; 
v_res_2477_ = l_Lean_Compiler_LCNF_UnreachableBranches_modifyAssignment(v_f_2469_, v_a_2470_, v_a_2471_, v_a_2472_, v_a_2473_, v_a_2474_, v_a_2475_);
lean_dec(v_a_2475_);
lean_dec_ref(v_a_2474_);
lean_dec(v_a_2473_);
lean_dec_ref(v_a_2472_);
lean_dec(v_a_2471_);
lean_dec_ref(v_a_2470_);
return v_res_2477_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0_spec__0___redArg(lean_object* v_a_2478_, lean_object* v_fallback_2479_, lean_object* v_x_2480_){
_start:
{
if (lean_obj_tag(v_x_2480_) == 0)
{
lean_inc(v_fallback_2479_);
return v_fallback_2479_;
}
else
{
lean_object* v_key_2481_; lean_object* v_value_2482_; lean_object* v_tail_2483_; uint8_t v___x_2484_; 
v_key_2481_ = lean_ctor_get(v_x_2480_, 0);
v_value_2482_ = lean_ctor_get(v_x_2480_, 1);
v_tail_2483_ = lean_ctor_get(v_x_2480_, 2);
v___x_2484_ = l_Lean_instBEqFVarId_beq(v_key_2481_, v_a_2478_);
if (v___x_2484_ == 0)
{
v_x_2480_ = v_tail_2483_;
goto _start;
}
else
{
lean_inc(v_value_2482_);
return v_value_2482_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0_spec__0___redArg___boxed(lean_object* v_a_2486_, lean_object* v_fallback_2487_, lean_object* v_x_2488_){
_start:
{
lean_object* v_res_2489_; 
v_res_2489_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0_spec__0___redArg(v_a_2486_, v_fallback_2487_, v_x_2488_);
lean_dec(v_x_2488_);
lean_dec(v_fallback_2487_);
lean_dec(v_a_2486_);
return v_res_2489_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0___redArg(lean_object* v_m_2490_, lean_object* v_a_2491_, lean_object* v_fallback_2492_){
_start:
{
lean_object* v_buckets_2493_; lean_object* v___x_2494_; uint64_t v___x_2495_; uint64_t v___x_2496_; uint64_t v___x_2497_; uint64_t v_fold_2498_; uint64_t v___x_2499_; uint64_t v___x_2500_; uint64_t v___x_2501_; size_t v___x_2502_; size_t v___x_2503_; size_t v___x_2504_; size_t v___x_2505_; size_t v___x_2506_; lean_object* v___x_2507_; lean_object* v___x_2508_; 
v_buckets_2493_ = lean_ctor_get(v_m_2490_, 1);
v___x_2494_ = lean_array_get_size(v_buckets_2493_);
v___x_2495_ = l_Lean_instHashableFVarId_hash(v_a_2491_);
v___x_2496_ = 32ULL;
v___x_2497_ = lean_uint64_shift_right(v___x_2495_, v___x_2496_);
v_fold_2498_ = lean_uint64_xor(v___x_2495_, v___x_2497_);
v___x_2499_ = 16ULL;
v___x_2500_ = lean_uint64_shift_right(v_fold_2498_, v___x_2499_);
v___x_2501_ = lean_uint64_xor(v_fold_2498_, v___x_2500_);
v___x_2502_ = lean_uint64_to_usize(v___x_2501_);
v___x_2503_ = lean_usize_of_nat(v___x_2494_);
v___x_2504_ = ((size_t)1ULL);
v___x_2505_ = lean_usize_sub(v___x_2503_, v___x_2504_);
v___x_2506_ = lean_usize_land(v___x_2502_, v___x_2505_);
v___x_2507_ = lean_array_uget_borrowed(v_buckets_2493_, v___x_2506_);
v___x_2508_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0_spec__0___redArg(v_a_2491_, v_fallback_2492_, v___x_2507_);
return v___x_2508_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0___redArg___boxed(lean_object* v_m_2509_, lean_object* v_a_2510_, lean_object* v_fallback_2511_){
_start:
{
lean_object* v_res_2512_; 
v_res_2512_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0___redArg(v_m_2509_, v_a_2510_, v_fallback_2511_);
lean_dec(v_fallback_2511_);
lean_dec(v_a_2510_);
lean_dec_ref(v_m_2509_);
return v_res_2512_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_findVarValue___redArg(lean_object* v_var_2513_, lean_object* v_a_2514_, lean_object* v_a_2515_){
_start:
{
lean_object* v___x_2517_; lean_object* v_a_2518_; lean_object* v___x_2520_; uint8_t v_isShared_2521_; uint8_t v_isSharedCheck_2527_; 
v___x_2517_ = l_Lean_Compiler_LCNF_UnreachableBranches_getAssignment___redArg(v_a_2514_, v_a_2515_);
v_a_2518_ = lean_ctor_get(v___x_2517_, 0);
v_isSharedCheck_2527_ = !lean_is_exclusive(v___x_2517_);
if (v_isSharedCheck_2527_ == 0)
{
v___x_2520_ = v___x_2517_;
v_isShared_2521_ = v_isSharedCheck_2527_;
goto v_resetjp_2519_;
}
else
{
lean_inc(v_a_2518_);
lean_dec(v___x_2517_);
v___x_2520_ = lean_box(0);
v_isShared_2521_ = v_isSharedCheck_2527_;
goto v_resetjp_2519_;
}
v_resetjp_2519_:
{
lean_object* v___x_2522_; lean_object* v___x_2523_; lean_object* v___x_2525_; 
v___x_2522_ = lean_box(0);
v___x_2523_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0___redArg(v_a_2518_, v_var_2513_, v___x_2522_);
lean_dec(v_a_2518_);
if (v_isShared_2521_ == 0)
{
lean_ctor_set(v___x_2520_, 0, v___x_2523_);
v___x_2525_ = v___x_2520_;
goto v_reusejp_2524_;
}
else
{
lean_object* v_reuseFailAlloc_2526_; 
v_reuseFailAlloc_2526_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2526_, 0, v___x_2523_);
v___x_2525_ = v_reuseFailAlloc_2526_;
goto v_reusejp_2524_;
}
v_reusejp_2524_:
{
return v___x_2525_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_findVarValue___redArg___boxed(lean_object* v_var_2528_, lean_object* v_a_2529_, lean_object* v_a_2530_, lean_object* v_a_2531_){
_start:
{
lean_object* v_res_2532_; 
v_res_2532_ = l_Lean_Compiler_LCNF_UnreachableBranches_findVarValue___redArg(v_var_2528_, v_a_2529_, v_a_2530_);
lean_dec(v_a_2530_);
lean_dec_ref(v_a_2529_);
lean_dec(v_var_2528_);
return v_res_2532_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_findVarValue(lean_object* v_var_2533_, lean_object* v_a_2534_, lean_object* v_a_2535_, lean_object* v_a_2536_, lean_object* v_a_2537_, lean_object* v_a_2538_, lean_object* v_a_2539_){
_start:
{
lean_object* v___x_2541_; 
v___x_2541_ = l_Lean_Compiler_LCNF_UnreachableBranches_findVarValue___redArg(v_var_2533_, v_a_2534_, v_a_2535_);
return v___x_2541_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_findVarValue___boxed(lean_object* v_var_2542_, lean_object* v_a_2543_, lean_object* v_a_2544_, lean_object* v_a_2545_, lean_object* v_a_2546_, lean_object* v_a_2547_, lean_object* v_a_2548_, lean_object* v_a_2549_){
_start:
{
lean_object* v_res_2550_; 
v_res_2550_ = l_Lean_Compiler_LCNF_UnreachableBranches_findVarValue(v_var_2542_, v_a_2543_, v_a_2544_, v_a_2545_, v_a_2546_, v_a_2547_, v_a_2548_);
lean_dec(v_a_2548_);
lean_dec_ref(v_a_2547_);
lean_dec(v_a_2546_);
lean_dec_ref(v_a_2545_);
lean_dec(v_a_2544_);
lean_dec_ref(v_a_2543_);
lean_dec(v_var_2542_);
return v_res_2550_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0(lean_object* v_00_u03b2_2551_, lean_object* v_m_2552_, lean_object* v_a_2553_, lean_object* v_fallback_2554_){
_start:
{
lean_object* v___x_2555_; 
v___x_2555_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0___redArg(v_m_2552_, v_a_2553_, v_fallback_2554_);
return v___x_2555_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0___boxed(lean_object* v_00_u03b2_2556_, lean_object* v_m_2557_, lean_object* v_a_2558_, lean_object* v_fallback_2559_){
_start:
{
lean_object* v_res_2560_; 
v_res_2560_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0(v_00_u03b2_2556_, v_m_2557_, v_a_2558_, v_fallback_2559_);
lean_dec(v_fallback_2559_);
lean_dec(v_a_2558_);
lean_dec_ref(v_m_2557_);
return v_res_2560_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0_spec__0(lean_object* v_00_u03b2_2561_, lean_object* v_a_2562_, lean_object* v_fallback_2563_, lean_object* v_x_2564_){
_start:
{
lean_object* v___x_2565_; 
v___x_2565_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0_spec__0___redArg(v_a_2562_, v_fallback_2563_, v_x_2564_);
return v___x_2565_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0_spec__0___boxed(lean_object* v_00_u03b2_2566_, lean_object* v_a_2567_, lean_object* v_fallback_2568_, lean_object* v_x_2569_){
_start:
{
lean_object* v_res_2570_; 
v_res_2570_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0_spec__0(v_00_u03b2_2566_, v_a_2567_, v_fallback_2568_, v_x_2569_);
lean_dec(v_x_2569_);
lean_dec(v_fallback_2568_);
lean_dec(v_a_2567_);
return v_res_2570_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_findArgValue___redArg(lean_object* v_arg_2571_, lean_object* v_a_2572_, lean_object* v_a_2573_){
_start:
{
if (lean_obj_tag(v_arg_2571_) == 1)
{
lean_object* v_fvarId_2575_; lean_object* v___x_2576_; 
v_fvarId_2575_ = lean_ctor_get(v_arg_2571_, 0);
v___x_2576_ = l_Lean_Compiler_LCNF_UnreachableBranches_findVarValue___redArg(v_fvarId_2575_, v_a_2572_, v_a_2573_);
return v___x_2576_;
}
else
{
lean_object* v___x_2577_; lean_object* v___x_2578_; 
v___x_2577_ = lean_box(1);
v___x_2578_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2578_, 0, v___x_2577_);
return v___x_2578_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_findArgValue___redArg___boxed(lean_object* v_arg_2579_, lean_object* v_a_2580_, lean_object* v_a_2581_, lean_object* v_a_2582_){
_start:
{
lean_object* v_res_2583_; 
v_res_2583_ = l_Lean_Compiler_LCNF_UnreachableBranches_findArgValue___redArg(v_arg_2579_, v_a_2580_, v_a_2581_);
lean_dec(v_a_2581_);
lean_dec_ref(v_a_2580_);
lean_dec(v_arg_2579_);
return v_res_2583_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_findArgValue(lean_object* v_arg_2584_, lean_object* v_a_2585_, lean_object* v_a_2586_, lean_object* v_a_2587_, lean_object* v_a_2588_, lean_object* v_a_2589_, lean_object* v_a_2590_){
_start:
{
lean_object* v___x_2592_; 
v___x_2592_ = l_Lean_Compiler_LCNF_UnreachableBranches_findArgValue___redArg(v_arg_2584_, v_a_2585_, v_a_2586_);
return v___x_2592_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_findArgValue___boxed(lean_object* v_arg_2593_, lean_object* v_a_2594_, lean_object* v_a_2595_, lean_object* v_a_2596_, lean_object* v_a_2597_, lean_object* v_a_2598_, lean_object* v_a_2599_, lean_object* v_a_2600_){
_start:
{
lean_object* v_res_2601_; 
v_res_2601_ = l_Lean_Compiler_LCNF_UnreachableBranches_findArgValue(v_arg_2593_, v_a_2594_, v_a_2595_, v_a_2596_, v_a_2597_, v_a_2598_, v_a_2599_);
lean_dec(v_a_2599_);
lean_dec_ref(v_a_2598_);
lean_dec(v_a_2597_);
lean_dec_ref(v_a_2596_);
lean_dec(v_a_2595_);
lean_dec_ref(v_a_2594_);
lean_dec(v_arg_2593_);
return v_res_2601_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__2___redArg(lean_object* v_a_2602_, lean_object* v_b_2603_, lean_object* v_x_2604_){
_start:
{
if (lean_obj_tag(v_x_2604_) == 0)
{
lean_dec(v_b_2603_);
lean_dec(v_a_2602_);
return v_x_2604_;
}
else
{
lean_object* v_key_2605_; lean_object* v_value_2606_; lean_object* v_tail_2607_; lean_object* v___x_2609_; uint8_t v_isShared_2610_; uint8_t v_isSharedCheck_2619_; 
v_key_2605_ = lean_ctor_get(v_x_2604_, 0);
v_value_2606_ = lean_ctor_get(v_x_2604_, 1);
v_tail_2607_ = lean_ctor_get(v_x_2604_, 2);
v_isSharedCheck_2619_ = !lean_is_exclusive(v_x_2604_);
if (v_isSharedCheck_2619_ == 0)
{
v___x_2609_ = v_x_2604_;
v_isShared_2610_ = v_isSharedCheck_2619_;
goto v_resetjp_2608_;
}
else
{
lean_inc(v_tail_2607_);
lean_inc(v_value_2606_);
lean_inc(v_key_2605_);
lean_dec(v_x_2604_);
v___x_2609_ = lean_box(0);
v_isShared_2610_ = v_isSharedCheck_2619_;
goto v_resetjp_2608_;
}
v_resetjp_2608_:
{
uint8_t v___x_2611_; 
v___x_2611_ = l_Lean_instBEqFVarId_beq(v_key_2605_, v_a_2602_);
if (v___x_2611_ == 0)
{
lean_object* v___x_2612_; lean_object* v___x_2614_; 
v___x_2612_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__2___redArg(v_a_2602_, v_b_2603_, v_tail_2607_);
if (v_isShared_2610_ == 0)
{
lean_ctor_set(v___x_2609_, 2, v___x_2612_);
v___x_2614_ = v___x_2609_;
goto v_reusejp_2613_;
}
else
{
lean_object* v_reuseFailAlloc_2615_; 
v_reuseFailAlloc_2615_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2615_, 0, v_key_2605_);
lean_ctor_set(v_reuseFailAlloc_2615_, 1, v_value_2606_);
lean_ctor_set(v_reuseFailAlloc_2615_, 2, v___x_2612_);
v___x_2614_ = v_reuseFailAlloc_2615_;
goto v_reusejp_2613_;
}
v_reusejp_2613_:
{
return v___x_2614_;
}
}
else
{
lean_object* v___x_2617_; 
lean_dec(v_value_2606_);
lean_dec(v_key_2605_);
if (v_isShared_2610_ == 0)
{
lean_ctor_set(v___x_2609_, 1, v_b_2603_);
lean_ctor_set(v___x_2609_, 0, v_a_2602_);
v___x_2617_ = v___x_2609_;
goto v_reusejp_2616_;
}
else
{
lean_object* v_reuseFailAlloc_2618_; 
v_reuseFailAlloc_2618_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2618_, 0, v_a_2602_);
lean_ctor_set(v_reuseFailAlloc_2618_, 1, v_b_2603_);
lean_ctor_set(v_reuseFailAlloc_2618_, 2, v_tail_2607_);
v___x_2617_ = v_reuseFailAlloc_2618_;
goto v_reusejp_2616_;
}
v_reusejp_2616_:
{
return v___x_2617_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__1_spec__2_spec__3___redArg(lean_object* v_x_2620_, lean_object* v_x_2621_){
_start:
{
if (lean_obj_tag(v_x_2621_) == 0)
{
return v_x_2620_;
}
else
{
lean_object* v_key_2622_; lean_object* v_value_2623_; lean_object* v_tail_2624_; lean_object* v___x_2626_; uint8_t v_isShared_2627_; uint8_t v_isSharedCheck_2647_; 
v_key_2622_ = lean_ctor_get(v_x_2621_, 0);
v_value_2623_ = lean_ctor_get(v_x_2621_, 1);
v_tail_2624_ = lean_ctor_get(v_x_2621_, 2);
v_isSharedCheck_2647_ = !lean_is_exclusive(v_x_2621_);
if (v_isSharedCheck_2647_ == 0)
{
v___x_2626_ = v_x_2621_;
v_isShared_2627_ = v_isSharedCheck_2647_;
goto v_resetjp_2625_;
}
else
{
lean_inc(v_tail_2624_);
lean_inc(v_value_2623_);
lean_inc(v_key_2622_);
lean_dec(v_x_2621_);
v___x_2626_ = lean_box(0);
v_isShared_2627_ = v_isSharedCheck_2647_;
goto v_resetjp_2625_;
}
v_resetjp_2625_:
{
lean_object* v___x_2628_; uint64_t v___x_2629_; uint64_t v___x_2630_; uint64_t v___x_2631_; uint64_t v_fold_2632_; uint64_t v___x_2633_; uint64_t v___x_2634_; uint64_t v___x_2635_; size_t v___x_2636_; size_t v___x_2637_; size_t v___x_2638_; size_t v___x_2639_; size_t v___x_2640_; lean_object* v___x_2641_; lean_object* v___x_2643_; 
v___x_2628_ = lean_array_get_size(v_x_2620_);
v___x_2629_ = l_Lean_instHashableFVarId_hash(v_key_2622_);
v___x_2630_ = 32ULL;
v___x_2631_ = lean_uint64_shift_right(v___x_2629_, v___x_2630_);
v_fold_2632_ = lean_uint64_xor(v___x_2629_, v___x_2631_);
v___x_2633_ = 16ULL;
v___x_2634_ = lean_uint64_shift_right(v_fold_2632_, v___x_2633_);
v___x_2635_ = lean_uint64_xor(v_fold_2632_, v___x_2634_);
v___x_2636_ = lean_uint64_to_usize(v___x_2635_);
v___x_2637_ = lean_usize_of_nat(v___x_2628_);
v___x_2638_ = ((size_t)1ULL);
v___x_2639_ = lean_usize_sub(v___x_2637_, v___x_2638_);
v___x_2640_ = lean_usize_land(v___x_2636_, v___x_2639_);
v___x_2641_ = lean_array_uget_borrowed(v_x_2620_, v___x_2640_);
lean_inc(v___x_2641_);
if (v_isShared_2627_ == 0)
{
lean_ctor_set(v___x_2626_, 2, v___x_2641_);
v___x_2643_ = v___x_2626_;
goto v_reusejp_2642_;
}
else
{
lean_object* v_reuseFailAlloc_2646_; 
v_reuseFailAlloc_2646_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2646_, 0, v_key_2622_);
lean_ctor_set(v_reuseFailAlloc_2646_, 1, v_value_2623_);
lean_ctor_set(v_reuseFailAlloc_2646_, 2, v___x_2641_);
v___x_2643_ = v_reuseFailAlloc_2646_;
goto v_reusejp_2642_;
}
v_reusejp_2642_:
{
lean_object* v___x_2644_; 
v___x_2644_ = lean_array_uset(v_x_2620_, v___x_2640_, v___x_2643_);
v_x_2620_ = v___x_2644_;
v_x_2621_ = v_tail_2624_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__1_spec__2___redArg(lean_object* v_i_2648_, lean_object* v_source_2649_, lean_object* v_target_2650_){
_start:
{
lean_object* v___x_2651_; uint8_t v___x_2652_; 
v___x_2651_ = lean_array_get_size(v_source_2649_);
v___x_2652_ = lean_nat_dec_lt(v_i_2648_, v___x_2651_);
if (v___x_2652_ == 0)
{
lean_dec_ref(v_source_2649_);
lean_dec(v_i_2648_);
return v_target_2650_;
}
else
{
lean_object* v_es_2653_; lean_object* v___x_2654_; lean_object* v_source_2655_; lean_object* v_target_2656_; lean_object* v___x_2657_; lean_object* v___x_2658_; 
v_es_2653_ = lean_array_fget(v_source_2649_, v_i_2648_);
v___x_2654_ = lean_box(0);
v_source_2655_ = lean_array_fset(v_source_2649_, v_i_2648_, v___x_2654_);
v_target_2656_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__1_spec__2_spec__3___redArg(v_target_2650_, v_es_2653_);
v___x_2657_ = lean_unsigned_to_nat(1u);
v___x_2658_ = lean_nat_add(v_i_2648_, v___x_2657_);
lean_dec(v_i_2648_);
v_i_2648_ = v___x_2658_;
v_source_2649_ = v_source_2655_;
v_target_2650_ = v_target_2656_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__1___redArg(lean_object* v_data_2660_){
_start:
{
lean_object* v___x_2661_; lean_object* v___x_2662_; lean_object* v_nbuckets_2663_; lean_object* v___x_2664_; lean_object* v___x_2665_; lean_object* v___x_2666_; lean_object* v___x_2667_; lean_object* v___x_2668_; 
v___x_2661_ = lean_array_get_size(v_data_2660_);
v___x_2662_ = lean_unsigned_to_nat(2u);
v_nbuckets_2663_ = lean_nat_mul(v___x_2661_, v___x_2662_);
v___x_2664_ = lean_unsigned_to_nat(0u);
v___x_2665_ = lean_box(0);
v___x_2666_ = lean_mk_array(v_nbuckets_2663_, v___x_2665_);
v___x_2667_ = lean_array_propagate_mark(v_data_2660_, v___x_2666_);
v___x_2668_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__1_spec__2___redArg(v___x_2664_, v_data_2660_, v___x_2667_);
return v___x_2668_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__0___redArg(lean_object* v_a_2669_, lean_object* v_x_2670_){
_start:
{
if (lean_obj_tag(v_x_2670_) == 0)
{
uint8_t v___x_2671_; 
v___x_2671_ = 0;
return v___x_2671_;
}
else
{
lean_object* v_key_2672_; lean_object* v_tail_2673_; uint8_t v___x_2674_; 
v_key_2672_ = lean_ctor_get(v_x_2670_, 0);
v_tail_2673_ = lean_ctor_get(v_x_2670_, 2);
v___x_2674_ = l_Lean_instBEqFVarId_beq(v_key_2672_, v_a_2669_);
if (v___x_2674_ == 0)
{
v_x_2670_ = v_tail_2673_;
goto _start;
}
else
{
return v___x_2674_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__0___redArg___boxed(lean_object* v_a_2676_, lean_object* v_x_2677_){
_start:
{
uint8_t v_res_2678_; lean_object* v_r_2679_; 
v_res_2678_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__0___redArg(v_a_2676_, v_x_2677_);
lean_dec(v_x_2677_);
lean_dec(v_a_2676_);
v_r_2679_ = lean_box(v_res_2678_);
return v_r_2679_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0___redArg(lean_object* v_m_2680_, lean_object* v_a_2681_, lean_object* v_b_2682_){
_start:
{
lean_object* v_size_2683_; lean_object* v_buckets_2684_; lean_object* v___x_2686_; uint8_t v_isShared_2687_; uint8_t v_isSharedCheck_2727_; 
v_size_2683_ = lean_ctor_get(v_m_2680_, 0);
v_buckets_2684_ = lean_ctor_get(v_m_2680_, 1);
v_isSharedCheck_2727_ = !lean_is_exclusive(v_m_2680_);
if (v_isSharedCheck_2727_ == 0)
{
v___x_2686_ = v_m_2680_;
v_isShared_2687_ = v_isSharedCheck_2727_;
goto v_resetjp_2685_;
}
else
{
lean_inc(v_buckets_2684_);
lean_inc(v_size_2683_);
lean_dec(v_m_2680_);
v___x_2686_ = lean_box(0);
v_isShared_2687_ = v_isSharedCheck_2727_;
goto v_resetjp_2685_;
}
v_resetjp_2685_:
{
lean_object* v___x_2688_; uint64_t v___x_2689_; uint64_t v___x_2690_; uint64_t v___x_2691_; uint64_t v_fold_2692_; uint64_t v___x_2693_; uint64_t v___x_2694_; uint64_t v___x_2695_; size_t v___x_2696_; size_t v___x_2697_; size_t v___x_2698_; size_t v___x_2699_; size_t v___x_2700_; lean_object* v_bkt_2701_; uint8_t v___x_2702_; 
v___x_2688_ = lean_array_get_size(v_buckets_2684_);
v___x_2689_ = l_Lean_instHashableFVarId_hash(v_a_2681_);
v___x_2690_ = 32ULL;
v___x_2691_ = lean_uint64_shift_right(v___x_2689_, v___x_2690_);
v_fold_2692_ = lean_uint64_xor(v___x_2689_, v___x_2691_);
v___x_2693_ = 16ULL;
v___x_2694_ = lean_uint64_shift_right(v_fold_2692_, v___x_2693_);
v___x_2695_ = lean_uint64_xor(v_fold_2692_, v___x_2694_);
v___x_2696_ = lean_uint64_to_usize(v___x_2695_);
v___x_2697_ = lean_usize_of_nat(v___x_2688_);
v___x_2698_ = ((size_t)1ULL);
v___x_2699_ = lean_usize_sub(v___x_2697_, v___x_2698_);
v___x_2700_ = lean_usize_land(v___x_2696_, v___x_2699_);
v_bkt_2701_ = lean_array_uget_borrowed(v_buckets_2684_, v___x_2700_);
v___x_2702_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__0___redArg(v_a_2681_, v_bkt_2701_);
if (v___x_2702_ == 0)
{
lean_object* v___x_2703_; lean_object* v_size_x27_2704_; lean_object* v___x_2705_; lean_object* v_buckets_x27_2706_; lean_object* v___x_2707_; lean_object* v___x_2708_; lean_object* v___x_2709_; lean_object* v___x_2710_; lean_object* v___x_2711_; uint8_t v___x_2712_; 
v___x_2703_ = lean_unsigned_to_nat(1u);
v_size_x27_2704_ = lean_nat_add(v_size_2683_, v___x_2703_);
lean_dec(v_size_2683_);
lean_inc(v_bkt_2701_);
v___x_2705_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2705_, 0, v_a_2681_);
lean_ctor_set(v___x_2705_, 1, v_b_2682_);
lean_ctor_set(v___x_2705_, 2, v_bkt_2701_);
v_buckets_x27_2706_ = lean_array_uset(v_buckets_2684_, v___x_2700_, v___x_2705_);
v___x_2707_ = lean_unsigned_to_nat(4u);
v___x_2708_ = lean_nat_mul(v_size_x27_2704_, v___x_2707_);
v___x_2709_ = lean_unsigned_to_nat(3u);
v___x_2710_ = lean_nat_div(v___x_2708_, v___x_2709_);
lean_dec(v___x_2708_);
v___x_2711_ = lean_array_get_size(v_buckets_x27_2706_);
v___x_2712_ = lean_nat_dec_le(v___x_2710_, v___x_2711_);
lean_dec(v___x_2710_);
if (v___x_2712_ == 0)
{
lean_object* v_val_2713_; lean_object* v___x_2715_; 
v_val_2713_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__1___redArg(v_buckets_x27_2706_);
if (v_isShared_2687_ == 0)
{
lean_ctor_set(v___x_2686_, 1, v_val_2713_);
lean_ctor_set(v___x_2686_, 0, v_size_x27_2704_);
v___x_2715_ = v___x_2686_;
goto v_reusejp_2714_;
}
else
{
lean_object* v_reuseFailAlloc_2716_; 
v_reuseFailAlloc_2716_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2716_, 0, v_size_x27_2704_);
lean_ctor_set(v_reuseFailAlloc_2716_, 1, v_val_2713_);
v___x_2715_ = v_reuseFailAlloc_2716_;
goto v_reusejp_2714_;
}
v_reusejp_2714_:
{
return v___x_2715_;
}
}
else
{
lean_object* v___x_2718_; 
if (v_isShared_2687_ == 0)
{
lean_ctor_set(v___x_2686_, 1, v_buckets_x27_2706_);
lean_ctor_set(v___x_2686_, 0, v_size_x27_2704_);
v___x_2718_ = v___x_2686_;
goto v_reusejp_2717_;
}
else
{
lean_object* v_reuseFailAlloc_2719_; 
v_reuseFailAlloc_2719_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2719_, 0, v_size_x27_2704_);
lean_ctor_set(v_reuseFailAlloc_2719_, 1, v_buckets_x27_2706_);
v___x_2718_ = v_reuseFailAlloc_2719_;
goto v_reusejp_2717_;
}
v_reusejp_2717_:
{
return v___x_2718_;
}
}
}
else
{
lean_object* v___x_2720_; lean_object* v_buckets_x27_2721_; lean_object* v___x_2722_; lean_object* v___x_2723_; lean_object* v___x_2725_; 
lean_inc(v_bkt_2701_);
v___x_2720_ = lean_box(0);
v_buckets_x27_2721_ = lean_array_uset(v_buckets_2684_, v___x_2700_, v___x_2720_);
v___x_2722_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__2___redArg(v_a_2681_, v_b_2682_, v_bkt_2701_);
v___x_2723_ = lean_array_uset(v_buckets_x27_2721_, v___x_2700_, v___x_2722_);
if (v_isShared_2687_ == 0)
{
lean_ctor_set(v___x_2686_, 1, v___x_2723_);
v___x_2725_ = v___x_2686_;
goto v_reusejp_2724_;
}
else
{
lean_object* v_reuseFailAlloc_2726_; 
v_reuseFailAlloc_2726_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2726_, 0, v_size_2683_);
lean_ctor_set(v_reuseFailAlloc_2726_, 1, v___x_2723_);
v___x_2725_ = v_reuseFailAlloc_2726_;
goto v_reusejp_2724_;
}
v_reusejp_2724_:
{
return v___x_2725_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment___redArg___lam__0(lean_object* v_var_2728_, lean_object* v___x_2729_, lean_object* v_x_2730_){
_start:
{
lean_object* v___x_2731_; 
v___x_2731_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0___redArg(v_x_2730_, v_var_2728_, v___x_2729_);
return v___x_2731_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment___redArg(lean_object* v_var_2732_, lean_object* v_newVal_2733_, lean_object* v_a_2734_, lean_object* v_a_2735_, lean_object* v_a_2736_){
_start:
{
lean_object* v___x_2738_; lean_object* v_env_2739_; lean_object* v___x_2740_; 
v___x_2738_ = lean_st_ref_get(v_a_2736_);
v_env_2739_ = lean_ctor_get(v___x_2738_, 0);
lean_inc_ref(v_env_2739_);
lean_dec(v___x_2738_);
v___x_2740_ = l_Lean_Compiler_LCNF_UnreachableBranches_findVarValue___redArg(v_var_2732_, v_a_2734_, v_a_2735_);
if (lean_obj_tag(v___x_2740_) == 0)
{
lean_object* v_a_2741_; lean_object* v___x_2742_; lean_object* v___f_2743_; lean_object* v___x_2744_; 
v_a_2741_ = lean_ctor_get(v___x_2740_, 0);
lean_inc(v_a_2741_);
lean_dec_ref_known(v___x_2740_, 1);
v___x_2742_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_widening(v_env_2739_, v_a_2741_, v_newVal_2733_);
lean_dec_ref(v_env_2739_);
v___f_2743_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2743_, 0, v_var_2732_);
lean_closure_set(v___f_2743_, 1, v___x_2742_);
v___x_2744_ = l_Lean_Compiler_LCNF_UnreachableBranches_modifyAssignment___redArg(v___f_2743_, v_a_2734_, v_a_2735_);
return v___x_2744_;
}
else
{
lean_object* v_a_2745_; lean_object* v___x_2747_; uint8_t v_isShared_2748_; uint8_t v_isSharedCheck_2752_; 
lean_dec_ref(v_env_2739_);
lean_dec(v_newVal_2733_);
lean_dec(v_var_2732_);
v_a_2745_ = lean_ctor_get(v___x_2740_, 0);
v_isSharedCheck_2752_ = !lean_is_exclusive(v___x_2740_);
if (v_isSharedCheck_2752_ == 0)
{
v___x_2747_ = v___x_2740_;
v_isShared_2748_ = v_isSharedCheck_2752_;
goto v_resetjp_2746_;
}
else
{
lean_inc(v_a_2745_);
lean_dec(v___x_2740_);
v___x_2747_ = lean_box(0);
v_isShared_2748_ = v_isSharedCheck_2752_;
goto v_resetjp_2746_;
}
v_resetjp_2746_:
{
lean_object* v___x_2750_; 
if (v_isShared_2748_ == 0)
{
v___x_2750_ = v___x_2747_;
goto v_reusejp_2749_;
}
else
{
lean_object* v_reuseFailAlloc_2751_; 
v_reuseFailAlloc_2751_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2751_, 0, v_a_2745_);
v___x_2750_ = v_reuseFailAlloc_2751_;
goto v_reusejp_2749_;
}
v_reusejp_2749_:
{
return v___x_2750_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment___redArg___boxed(lean_object* v_var_2753_, lean_object* v_newVal_2754_, lean_object* v_a_2755_, lean_object* v_a_2756_, lean_object* v_a_2757_, lean_object* v_a_2758_){
_start:
{
lean_object* v_res_2759_; 
v_res_2759_ = l_Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment___redArg(v_var_2753_, v_newVal_2754_, v_a_2755_, v_a_2756_, v_a_2757_);
lean_dec(v_a_2757_);
lean_dec(v_a_2756_);
lean_dec_ref(v_a_2755_);
return v_res_2759_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment(lean_object* v_var_2760_, lean_object* v_newVal_2761_, lean_object* v_a_2762_, lean_object* v_a_2763_, lean_object* v_a_2764_, lean_object* v_a_2765_, lean_object* v_a_2766_, lean_object* v_a_2767_){
_start:
{
lean_object* v___x_2769_; 
v___x_2769_ = l_Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment___redArg(v_var_2760_, v_newVal_2761_, v_a_2762_, v_a_2763_, v_a_2767_);
return v___x_2769_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment___boxed(lean_object* v_var_2770_, lean_object* v_newVal_2771_, lean_object* v_a_2772_, lean_object* v_a_2773_, lean_object* v_a_2774_, lean_object* v_a_2775_, lean_object* v_a_2776_, lean_object* v_a_2777_, lean_object* v_a_2778_){
_start:
{
lean_object* v_res_2779_; 
v_res_2779_ = l_Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment(v_var_2770_, v_newVal_2771_, v_a_2772_, v_a_2773_, v_a_2774_, v_a_2775_, v_a_2776_, v_a_2777_);
lean_dec(v_a_2777_);
lean_dec_ref(v_a_2776_);
lean_dec(v_a_2775_);
lean_dec_ref(v_a_2774_);
lean_dec(v_a_2773_);
lean_dec_ref(v_a_2772_);
return v_res_2779_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0(lean_object* v_00_u03b2_2780_, lean_object* v_m_2781_, lean_object* v_a_2782_, lean_object* v_b_2783_){
_start:
{
lean_object* v___x_2784_; 
v___x_2784_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0___redArg(v_m_2781_, v_a_2782_, v_b_2783_);
return v___x_2784_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__0(lean_object* v_00_u03b2_2785_, lean_object* v_a_2786_, lean_object* v_x_2787_){
_start:
{
uint8_t v___x_2788_; 
v___x_2788_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__0___redArg(v_a_2786_, v_x_2787_);
return v___x_2788_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__0___boxed(lean_object* v_00_u03b2_2789_, lean_object* v_a_2790_, lean_object* v_x_2791_){
_start:
{
uint8_t v_res_2792_; lean_object* v_r_2793_; 
v_res_2792_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__0(v_00_u03b2_2789_, v_a_2790_, v_x_2791_);
lean_dec(v_x_2791_);
lean_dec(v_a_2790_);
v_r_2793_ = lean_box(v_res_2792_);
return v_r_2793_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__1(lean_object* v_00_u03b2_2794_, lean_object* v_data_2795_){
_start:
{
lean_object* v___x_2796_; 
v___x_2796_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__1___redArg(v_data_2795_);
return v___x_2796_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__2(lean_object* v_00_u03b2_2797_, lean_object* v_a_2798_, lean_object* v_b_2799_, lean_object* v_x_2800_){
_start:
{
lean_object* v___x_2801_; 
v___x_2801_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__2___redArg(v_a_2798_, v_b_2799_, v_x_2800_);
return v___x_2801_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_2802_, lean_object* v_i_2803_, lean_object* v_source_2804_, lean_object* v_target_2805_){
_start:
{
lean_object* v___x_2806_; 
v___x_2806_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__1_spec__2___redArg(v_i_2803_, v_source_2804_, v_target_2805_);
return v___x_2806_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_2807_, lean_object* v_x_2808_, lean_object* v_x_2809_){
_start:
{
lean_object* v___x_2810_; 
v___x_2810_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__1_spec__2_spec__3___redArg(v_x_2808_, v_x_2809_);
return v___x_2810_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_resetVarAssignment___redArg___lam__0(lean_object* v_var_2811_, lean_object* v_x_2812_){
_start:
{
lean_object* v___x_2813_; lean_object* v___x_2814_; 
v___x_2813_ = lean_box(0);
v___x_2814_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0___redArg(v_x_2812_, v_var_2811_, v___x_2813_);
return v___x_2814_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_resetVarAssignment___redArg(lean_object* v_var_2815_, lean_object* v_a_2816_, lean_object* v_a_2817_){
_start:
{
lean_object* v___f_2819_; lean_object* v___x_2820_; 
v___f_2819_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_UnreachableBranches_resetVarAssignment___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2819_, 0, v_var_2815_);
v___x_2820_ = l_Lean_Compiler_LCNF_UnreachableBranches_modifyAssignment___redArg(v___f_2819_, v_a_2816_, v_a_2817_);
return v___x_2820_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_resetVarAssignment___redArg___boxed(lean_object* v_var_2821_, lean_object* v_a_2822_, lean_object* v_a_2823_, lean_object* v_a_2824_){
_start:
{
lean_object* v_res_2825_; 
v_res_2825_ = l_Lean_Compiler_LCNF_UnreachableBranches_resetVarAssignment___redArg(v_var_2821_, v_a_2822_, v_a_2823_);
lean_dec(v_a_2823_);
lean_dec_ref(v_a_2822_);
return v_res_2825_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_resetVarAssignment(lean_object* v_var_2826_, lean_object* v_a_2827_, lean_object* v_a_2828_, lean_object* v_a_2829_, lean_object* v_a_2830_, lean_object* v_a_2831_, lean_object* v_a_2832_){
_start:
{
lean_object* v___x_2834_; 
v___x_2834_ = l_Lean_Compiler_LCNF_UnreachableBranches_resetVarAssignment___redArg(v_var_2826_, v_a_2827_, v_a_2828_);
return v___x_2834_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_resetVarAssignment___boxed(lean_object* v_var_2835_, lean_object* v_a_2836_, lean_object* v_a_2837_, lean_object* v_a_2838_, lean_object* v_a_2839_, lean_object* v_a_2840_, lean_object* v_a_2841_, lean_object* v_a_2842_){
_start:
{
lean_object* v_res_2843_; 
v_res_2843_ = l_Lean_Compiler_LCNF_UnreachableBranches_resetVarAssignment(v_var_2835_, v_a_2836_, v_a_2837_, v_a_2838_, v_a_2839_, v_a_2840_, v_a_2841_);
lean_dec(v_a_2841_);
lean_dec_ref(v_a_2840_);
lean_dec(v_a_2839_);
lean_dec_ref(v_a_2838_);
lean_dec(v_a_2837_);
lean_dec_ref(v_a_2836_);
return v_res_2843_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_updateCurrFnSummary___redArg(lean_object* v_v_2844_, lean_object* v_a_2845_, lean_object* v_a_2846_, lean_object* v_a_2847_){
_start:
{
lean_object* v___x_2849_; lean_object* v_env_2850_; lean_object* v_currFnIdx_2851_; lean_object* v___x_2852_; lean_object* v_fst_2854_; lean_object* v_snd_2855_; lean_object* v_assignments_2858_; lean_object* v_funVals_2859_; lean_object* v___x_2860_; lean_object* v___x_2861_; uint8_t v___x_2862_; 
v___x_2849_ = lean_st_ref_get(v_a_2847_);
v_env_2850_ = lean_ctor_get(v___x_2849_, 0);
lean_inc_ref(v_env_2850_);
lean_dec(v___x_2849_);
v_currFnIdx_2851_ = lean_ctor_get(v_a_2845_, 1);
v___x_2852_ = lean_st_ref_take(v_a_2846_);
v_assignments_2858_ = lean_ctor_get(v___x_2852_, 0);
v_funVals_2859_ = lean_ctor_get(v___x_2852_, 1);
v___x_2860_ = lean_box(0);
v___x_2861_ = lean_array_get_size(v_funVals_2859_);
v___x_2862_ = lean_nat_dec_lt(v_currFnIdx_2851_, v___x_2861_);
if (v___x_2862_ == 0)
{
lean_dec_ref(v_env_2850_);
lean_dec(v_v_2844_);
v_fst_2854_ = v___x_2860_;
v_snd_2855_ = v___x_2852_;
goto v___jp_2853_;
}
else
{
lean_object* v___x_2864_; uint8_t v_isShared_2865_; uint8_t v_isSharedCheck_2873_; 
lean_inc_ref(v_funVals_2859_);
lean_inc_ref(v_assignments_2858_);
v_isSharedCheck_2873_ = !lean_is_exclusive(v___x_2852_);
if (v_isSharedCheck_2873_ == 0)
{
lean_object* v_unused_2874_; lean_object* v_unused_2875_; 
v_unused_2874_ = lean_ctor_get(v___x_2852_, 1);
lean_dec(v_unused_2874_);
v_unused_2875_ = lean_ctor_get(v___x_2852_, 0);
lean_dec(v_unused_2875_);
v___x_2864_ = v___x_2852_;
v_isShared_2865_ = v_isSharedCheck_2873_;
goto v_resetjp_2863_;
}
else
{
lean_dec(v___x_2852_);
v___x_2864_ = lean_box(0);
v_isShared_2865_ = v_isSharedCheck_2873_;
goto v_resetjp_2863_;
}
v_resetjp_2863_:
{
lean_object* v_v_2866_; lean_object* v_xs_x27_2867_; lean_object* v___x_2868_; lean_object* v___x_2869_; lean_object* v___x_2871_; 
v_v_2866_ = lean_array_fget(v_funVals_2859_, v_currFnIdx_2851_);
v_xs_x27_2867_ = lean_array_fset(v_funVals_2859_, v_currFnIdx_2851_, v___x_2860_);
v___x_2868_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_widening(v_env_2850_, v_v_2844_, v_v_2866_);
lean_dec_ref(v_env_2850_);
v___x_2869_ = lean_array_fset(v_xs_x27_2867_, v_currFnIdx_2851_, v___x_2868_);
if (v_isShared_2865_ == 0)
{
lean_ctor_set(v___x_2864_, 1, v___x_2869_);
v___x_2871_ = v___x_2864_;
goto v_reusejp_2870_;
}
else
{
lean_object* v_reuseFailAlloc_2872_; 
v_reuseFailAlloc_2872_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2872_, 0, v_assignments_2858_);
lean_ctor_set(v_reuseFailAlloc_2872_, 1, v___x_2869_);
v___x_2871_ = v_reuseFailAlloc_2872_;
goto v_reusejp_2870_;
}
v_reusejp_2870_:
{
v_fst_2854_ = v___x_2860_;
v_snd_2855_ = v___x_2871_;
goto v___jp_2853_;
}
}
}
v___jp_2853_:
{
lean_object* v___x_2856_; lean_object* v___x_2857_; 
v___x_2856_ = lean_st_ref_put(v_a_2846_, v_snd_2855_);
v___x_2857_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2857_, 0, v_fst_2854_);
return v___x_2857_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_updateCurrFnSummary___redArg___boxed(lean_object* v_v_2876_, lean_object* v_a_2877_, lean_object* v_a_2878_, lean_object* v_a_2879_, lean_object* v_a_2880_){
_start:
{
lean_object* v_res_2881_; 
v_res_2881_ = l_Lean_Compiler_LCNF_UnreachableBranches_updateCurrFnSummary___redArg(v_v_2876_, v_a_2877_, v_a_2878_, v_a_2879_);
lean_dec(v_a_2879_);
lean_dec(v_a_2878_);
lean_dec_ref(v_a_2877_);
return v_res_2881_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_updateCurrFnSummary(lean_object* v_v_2882_, lean_object* v_a_2883_, lean_object* v_a_2884_, lean_object* v_a_2885_, lean_object* v_a_2886_, lean_object* v_a_2887_, lean_object* v_a_2888_){
_start:
{
lean_object* v___x_2890_; 
v___x_2890_ = l_Lean_Compiler_LCNF_UnreachableBranches_updateCurrFnSummary___redArg(v_v_2882_, v_a_2883_, v_a_2884_, v_a_2888_);
return v___x_2890_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_updateCurrFnSummary___boxed(lean_object* v_v_2891_, lean_object* v_a_2892_, lean_object* v_a_2893_, lean_object* v_a_2894_, lean_object* v_a_2895_, lean_object* v_a_2896_, lean_object* v_a_2897_, lean_object* v_a_2898_){
_start:
{
lean_object* v_res_2899_; 
v_res_2899_ = l_Lean_Compiler_LCNF_UnreachableBranches_updateCurrFnSummary(v_v_2891_, v_a_2892_, v_a_2893_, v_a_2894_, v_a_2895_, v_a_2896_, v_a_2897_);
lean_dec(v_a_2897_);
lean_dec_ref(v_a_2896_);
lean_dec(v_a_2895_);
lean_dec_ref(v_a_2894_);
lean_dec(v_a_2893_);
lean_dec_ref(v_a_2892_);
return v_res_2899_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__1___redArg(lean_object* v_a_2900_, uint8_t v_b_2901_, lean_object* v___y_2902_, lean_object* v___y_2903_, lean_object* v___y_2904_){
_start:
{
lean_object* v_array_2906_; lean_object* v_start_2907_; lean_object* v_stop_2908_; lean_object* v___x_2910_; uint8_t v_isShared_2911_; uint8_t v_isSharedCheck_2945_; 
v_array_2906_ = lean_ctor_get(v_a_2900_, 0);
v_start_2907_ = lean_ctor_get(v_a_2900_, 1);
v_stop_2908_ = lean_ctor_get(v_a_2900_, 2);
v_isSharedCheck_2945_ = !lean_is_exclusive(v_a_2900_);
if (v_isSharedCheck_2945_ == 0)
{
v___x_2910_ = v_a_2900_;
v_isShared_2911_ = v_isSharedCheck_2945_;
goto v_resetjp_2909_;
}
else
{
lean_inc(v_stop_2908_);
lean_inc(v_start_2907_);
lean_inc(v_array_2906_);
lean_dec(v_a_2900_);
v___x_2910_ = lean_box(0);
v_isShared_2911_ = v_isSharedCheck_2945_;
goto v_resetjp_2909_;
}
v_resetjp_2909_:
{
uint8_t v___x_2912_; 
v___x_2912_ = lean_nat_dec_lt(v_start_2907_, v_stop_2908_);
if (v___x_2912_ == 0)
{
lean_object* v___x_2913_; lean_object* v___x_2914_; 
lean_del_object(v___x_2910_);
lean_dec(v_stop_2908_);
lean_dec(v_start_2907_);
lean_dec_ref(v_array_2906_);
v___x_2913_ = lean_box(v_b_2901_);
v___x_2914_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2914_, 0, v___x_2913_);
return v___x_2914_;
}
else
{
lean_object* v___x_2915_; lean_object* v_fvarId_2916_; lean_object* v___x_2917_; lean_object* v___x_2918_; lean_object* v___x_2920_; 
v___x_2915_ = lean_array_fget_borrowed(v_array_2906_, v_start_2907_);
v_fvarId_2916_ = lean_ctor_get(v___x_2915_, 0);
lean_inc(v_fvarId_2916_);
v___x_2917_ = lean_unsigned_to_nat(1u);
v___x_2918_ = lean_nat_add(v_start_2907_, v___x_2917_);
lean_dec(v_start_2907_);
if (v_isShared_2911_ == 0)
{
lean_ctor_set(v___x_2910_, 1, v___x_2918_);
v___x_2920_ = v___x_2910_;
goto v_reusejp_2919_;
}
else
{
lean_object* v_reuseFailAlloc_2944_; 
v_reuseFailAlloc_2944_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2944_, 0, v_array_2906_);
lean_ctor_set(v_reuseFailAlloc_2944_, 1, v___x_2918_);
lean_ctor_set(v_reuseFailAlloc_2944_, 2, v_stop_2908_);
v___x_2920_ = v_reuseFailAlloc_2944_;
goto v_reusejp_2919_;
}
v_reusejp_2919_:
{
lean_object* v___x_2921_; 
v___x_2921_ = l_Lean_Compiler_LCNF_UnreachableBranches_findVarValue___redArg(v_fvarId_2916_, v___y_2902_, v___y_2903_);
if (lean_obj_tag(v___x_2921_) == 0)
{
lean_object* v_a_2922_; lean_object* v___x_2923_; uint8_t v___x_2924_; lean_object* v___x_2925_; lean_object* v___x_2926_; 
v_a_2922_ = lean_ctor_get(v___x_2921_, 0);
lean_inc(v_a_2922_);
lean_dec_ref_known(v___x_2921_, 1);
v___x_2923_ = lean_box(0);
v___x_2924_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_beq(v_a_2922_, v___x_2923_);
lean_dec(v_a_2922_);
v___x_2925_ = lean_box(1);
v___x_2926_ = l_Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment___redArg(v_fvarId_2916_, v___x_2925_, v___y_2902_, v___y_2903_, v___y_2904_);
if (lean_obj_tag(v___x_2926_) == 0)
{
lean_dec_ref_known(v___x_2926_, 1);
v_a_2900_ = v___x_2920_;
v_b_2901_ = v___x_2924_;
goto _start;
}
else
{
lean_object* v_a_2928_; lean_object* v___x_2930_; uint8_t v_isShared_2931_; uint8_t v_isSharedCheck_2935_; 
lean_dec_ref(v___x_2920_);
v_a_2928_ = lean_ctor_get(v___x_2926_, 0);
v_isSharedCheck_2935_ = !lean_is_exclusive(v___x_2926_);
if (v_isSharedCheck_2935_ == 0)
{
v___x_2930_ = v___x_2926_;
v_isShared_2931_ = v_isSharedCheck_2935_;
goto v_resetjp_2929_;
}
else
{
lean_inc(v_a_2928_);
lean_dec(v___x_2926_);
v___x_2930_ = lean_box(0);
v_isShared_2931_ = v_isSharedCheck_2935_;
goto v_resetjp_2929_;
}
v_resetjp_2929_:
{
lean_object* v___x_2933_; 
if (v_isShared_2931_ == 0)
{
v___x_2933_ = v___x_2930_;
goto v_reusejp_2932_;
}
else
{
lean_object* v_reuseFailAlloc_2934_; 
v_reuseFailAlloc_2934_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2934_, 0, v_a_2928_);
v___x_2933_ = v_reuseFailAlloc_2934_;
goto v_reusejp_2932_;
}
v_reusejp_2932_:
{
return v___x_2933_;
}
}
}
}
else
{
lean_object* v_a_2936_; lean_object* v___x_2938_; uint8_t v_isShared_2939_; uint8_t v_isSharedCheck_2943_; 
lean_dec_ref(v___x_2920_);
lean_dec(v_fvarId_2916_);
v_a_2936_ = lean_ctor_get(v___x_2921_, 0);
v_isSharedCheck_2943_ = !lean_is_exclusive(v___x_2921_);
if (v_isSharedCheck_2943_ == 0)
{
v___x_2938_ = v___x_2921_;
v_isShared_2939_ = v_isSharedCheck_2943_;
goto v_resetjp_2937_;
}
else
{
lean_inc(v_a_2936_);
lean_dec(v___x_2921_);
v___x_2938_ = lean_box(0);
v_isShared_2939_ = v_isSharedCheck_2943_;
goto v_resetjp_2937_;
}
v_resetjp_2937_:
{
lean_object* v___x_2941_; 
if (v_isShared_2939_ == 0)
{
v___x_2941_ = v___x_2938_;
goto v_reusejp_2940_;
}
else
{
lean_object* v_reuseFailAlloc_2942_; 
v_reuseFailAlloc_2942_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2942_, 0, v_a_2936_);
v___x_2941_ = v_reuseFailAlloc_2942_;
goto v_reusejp_2940_;
}
v_reusejp_2940_:
{
return v___x_2941_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__1___redArg___boxed(lean_object* v_a_2946_, lean_object* v_b_2947_, lean_object* v___y_2948_, lean_object* v___y_2949_, lean_object* v___y_2950_, lean_object* v___y_2951_){
_start:
{
uint8_t v_b_boxed_2952_; lean_object* v_res_2953_; 
v_b_boxed_2952_ = lean_unbox(v_b_2947_);
v_res_2953_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__1___redArg(v_a_2946_, v_b_boxed_2952_, v___y_2948_, v___y_2949_, v___y_2950_);
lean_dec(v___y_2950_);
lean_dec(v___y_2949_);
lean_dec_ref(v___y_2948_);
return v_res_2953_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__0___redArg___lam__0(lean_object* v_fvarId_2954_, lean_object* v___x_2955_, lean_object* v_x_2956_){
_start:
{
lean_object* v___x_2957_; 
v___x_2957_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0___redArg(v_x_2956_, v_fvarId_2954_, v___x_2955_);
return v___x_2957_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__0___redArg(lean_object* v___x_2958_, lean_object* v_as_2959_, size_t v_sz_2960_, size_t v_i_2961_, lean_object* v_b_2962_, lean_object* v___y_2963_, lean_object* v___y_2964_){
_start:
{
lean_object* v_a_2967_; uint8_t v___x_2971_; 
v___x_2971_ = lean_usize_dec_lt(v_i_2961_, v_sz_2960_);
if (v___x_2971_ == 0)
{
lean_object* v___x_2972_; 
v___x_2972_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2972_, 0, v_b_2962_);
return v___x_2972_;
}
else
{
lean_object* v_snd_2973_; lean_object* v_fst_2974_; lean_object* v___x_2976_; uint8_t v_isShared_2977_; uint8_t v_isSharedCheck_3040_; 
v_snd_2973_ = lean_ctor_get(v_b_2962_, 1);
v_fst_2974_ = lean_ctor_get(v_b_2962_, 0);
v_isSharedCheck_3040_ = !lean_is_exclusive(v_b_2962_);
if (v_isSharedCheck_3040_ == 0)
{
v___x_2976_ = v_b_2962_;
v_isShared_2977_ = v_isSharedCheck_3040_;
goto v_resetjp_2975_;
}
else
{
lean_inc(v_snd_2973_);
lean_inc(v_fst_2974_);
lean_dec(v_b_2962_);
v___x_2976_ = lean_box(0);
v_isShared_2977_ = v_isSharedCheck_3040_;
goto v_resetjp_2975_;
}
v_resetjp_2975_:
{
lean_object* v_array_2978_; lean_object* v_start_2979_; lean_object* v_stop_2980_; uint8_t v___x_2981_; 
v_array_2978_ = lean_ctor_get(v_snd_2973_, 0);
v_start_2979_ = lean_ctor_get(v_snd_2973_, 1);
v_stop_2980_ = lean_ctor_get(v_snd_2973_, 2);
v___x_2981_ = lean_nat_dec_lt(v_start_2979_, v_stop_2980_);
if (v___x_2981_ == 0)
{
lean_object* v___x_2983_; 
if (v_isShared_2977_ == 0)
{
v___x_2983_ = v___x_2976_;
goto v_reusejp_2982_;
}
else
{
lean_object* v_reuseFailAlloc_2985_; 
v_reuseFailAlloc_2985_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2985_, 0, v_fst_2974_);
lean_ctor_set(v_reuseFailAlloc_2985_, 1, v_snd_2973_);
v___x_2983_ = v_reuseFailAlloc_2985_;
goto v_reusejp_2982_;
}
v_reusejp_2982_:
{
lean_object* v___x_2984_; 
v___x_2984_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2984_, 0, v___x_2983_);
return v___x_2984_;
}
}
else
{
lean_object* v___x_2987_; uint8_t v_isShared_2988_; uint8_t v_isSharedCheck_3036_; 
lean_inc(v_stop_2980_);
lean_inc(v_start_2979_);
lean_inc_ref(v_array_2978_);
v_isSharedCheck_3036_ = !lean_is_exclusive(v_snd_2973_);
if (v_isSharedCheck_3036_ == 0)
{
lean_object* v_unused_3037_; lean_object* v_unused_3038_; lean_object* v_unused_3039_; 
v_unused_3037_ = lean_ctor_get(v_snd_2973_, 2);
lean_dec(v_unused_3037_);
v_unused_3038_ = lean_ctor_get(v_snd_2973_, 1);
lean_dec(v_unused_3038_);
v_unused_3039_ = lean_ctor_get(v_snd_2973_, 0);
lean_dec(v_unused_3039_);
v___x_2987_ = v_snd_2973_;
v_isShared_2988_ = v_isSharedCheck_3036_;
goto v_resetjp_2986_;
}
else
{
lean_dec(v_snd_2973_);
v___x_2987_ = lean_box(0);
v_isShared_2988_ = v_isSharedCheck_3036_;
goto v_resetjp_2986_;
}
v_resetjp_2986_:
{
lean_object* v_a_2989_; lean_object* v_fvarId_2990_; lean_object* v___x_2991_; lean_object* v___x_2992_; lean_object* v___x_2993_; lean_object* v___x_2995_; 
v_a_2989_ = lean_array_uget_borrowed(v_as_2959_, v_i_2961_);
v_fvarId_2990_ = lean_ctor_get(v_a_2989_, 0);
v___x_2991_ = lean_array_fget(v_array_2978_, v_start_2979_);
v___x_2992_ = lean_unsigned_to_nat(1u);
v___x_2993_ = lean_nat_add(v_start_2979_, v___x_2992_);
lean_dec(v_start_2979_);
if (v_isShared_2988_ == 0)
{
lean_ctor_set(v___x_2987_, 1, v___x_2993_);
v___x_2995_ = v___x_2987_;
goto v_reusejp_2994_;
}
else
{
lean_object* v_reuseFailAlloc_3035_; 
v_reuseFailAlloc_3035_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3035_, 0, v_array_2978_);
lean_ctor_set(v_reuseFailAlloc_3035_, 1, v___x_2993_);
lean_ctor_set(v_reuseFailAlloc_3035_, 2, v_stop_2980_);
v___x_2995_ = v_reuseFailAlloc_3035_;
goto v_reusejp_2994_;
}
v_reusejp_2994_:
{
lean_object* v___x_2996_; 
v___x_2996_ = l_Lean_Compiler_LCNF_UnreachableBranches_findVarValue___redArg(v_fvarId_2990_, v___y_2963_, v___y_2964_);
if (lean_obj_tag(v___x_2996_) == 0)
{
lean_object* v_a_2997_; lean_object* v___x_2998_; 
v_a_2997_ = lean_ctor_get(v___x_2996_, 0);
lean_inc(v_a_2997_);
lean_dec_ref_known(v___x_2996_, 1);
v___x_2998_ = l_Lean_Compiler_LCNF_UnreachableBranches_findArgValue___redArg(v___x_2991_, v___y_2963_, v___y_2964_);
lean_dec(v___x_2991_);
if (lean_obj_tag(v___x_2998_) == 0)
{
lean_object* v_a_2999_; lean_object* v___x_3000_; uint8_t v___x_3001_; 
v_a_2999_ = lean_ctor_get(v___x_2998_, 0);
lean_inc(v_a_2999_);
lean_dec_ref_known(v___x_2998_, 1);
lean_inc(v_a_2997_);
v___x_3000_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_widening(v___x_2958_, v_a_2997_, v_a_2999_);
v___x_3001_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_beq(v___x_3000_, v_a_2997_);
lean_dec(v_a_2997_);
if (v___x_3001_ == 0)
{
lean_object* v___f_3002_; lean_object* v___x_3003_; 
lean_dec(v_fst_2974_);
lean_inc(v_fvarId_2990_);
v___f_3002_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__0___redArg___lam__0), 3, 2);
lean_closure_set(v___f_3002_, 0, v_fvarId_2990_);
lean_closure_set(v___f_3002_, 1, v___x_3000_);
v___x_3003_ = l_Lean_Compiler_LCNF_UnreachableBranches_modifyAssignment___redArg(v___f_3002_, v___y_2963_, v___y_2964_);
if (lean_obj_tag(v___x_3003_) == 0)
{
lean_object* v___x_3004_; lean_object* v___x_3006_; 
lean_dec_ref_known(v___x_3003_, 1);
v___x_3004_ = lean_box(v___x_2981_);
if (v_isShared_2977_ == 0)
{
lean_ctor_set(v___x_2976_, 1, v___x_2995_);
lean_ctor_set(v___x_2976_, 0, v___x_3004_);
v___x_3006_ = v___x_2976_;
goto v_reusejp_3005_;
}
else
{
lean_object* v_reuseFailAlloc_3007_; 
v_reuseFailAlloc_3007_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3007_, 0, v___x_3004_);
lean_ctor_set(v_reuseFailAlloc_3007_, 1, v___x_2995_);
v___x_3006_ = v_reuseFailAlloc_3007_;
goto v_reusejp_3005_;
}
v_reusejp_3005_:
{
v_a_2967_ = v___x_3006_;
goto v___jp_2966_;
}
}
else
{
lean_object* v_a_3008_; lean_object* v___x_3010_; uint8_t v_isShared_3011_; uint8_t v_isSharedCheck_3015_; 
lean_dec_ref(v___x_2995_);
lean_del_object(v___x_2976_);
v_a_3008_ = lean_ctor_get(v___x_3003_, 0);
v_isSharedCheck_3015_ = !lean_is_exclusive(v___x_3003_);
if (v_isSharedCheck_3015_ == 0)
{
v___x_3010_ = v___x_3003_;
v_isShared_3011_ = v_isSharedCheck_3015_;
goto v_resetjp_3009_;
}
else
{
lean_inc(v_a_3008_);
lean_dec(v___x_3003_);
v___x_3010_ = lean_box(0);
v_isShared_3011_ = v_isSharedCheck_3015_;
goto v_resetjp_3009_;
}
v_resetjp_3009_:
{
lean_object* v___x_3013_; 
if (v_isShared_3011_ == 0)
{
v___x_3013_ = v___x_3010_;
goto v_reusejp_3012_;
}
else
{
lean_object* v_reuseFailAlloc_3014_; 
v_reuseFailAlloc_3014_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3014_, 0, v_a_3008_);
v___x_3013_ = v_reuseFailAlloc_3014_;
goto v_reusejp_3012_;
}
v_reusejp_3012_:
{
return v___x_3013_;
}
}
}
}
else
{
lean_object* v___x_3017_; 
lean_dec(v___x_3000_);
if (v_isShared_2977_ == 0)
{
lean_ctor_set(v___x_2976_, 1, v___x_2995_);
v___x_3017_ = v___x_2976_;
goto v_reusejp_3016_;
}
else
{
lean_object* v_reuseFailAlloc_3018_; 
v_reuseFailAlloc_3018_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3018_, 0, v_fst_2974_);
lean_ctor_set(v_reuseFailAlloc_3018_, 1, v___x_2995_);
v___x_3017_ = v_reuseFailAlloc_3018_;
goto v_reusejp_3016_;
}
v_reusejp_3016_:
{
v_a_2967_ = v___x_3017_;
goto v___jp_2966_;
}
}
}
else
{
lean_object* v_a_3019_; lean_object* v___x_3021_; uint8_t v_isShared_3022_; uint8_t v_isSharedCheck_3026_; 
lean_dec(v_a_2997_);
lean_dec_ref(v___x_2995_);
lean_del_object(v___x_2976_);
lean_dec(v_fst_2974_);
v_a_3019_ = lean_ctor_get(v___x_2998_, 0);
v_isSharedCheck_3026_ = !lean_is_exclusive(v___x_2998_);
if (v_isSharedCheck_3026_ == 0)
{
v___x_3021_ = v___x_2998_;
v_isShared_3022_ = v_isSharedCheck_3026_;
goto v_resetjp_3020_;
}
else
{
lean_inc(v_a_3019_);
lean_dec(v___x_2998_);
v___x_3021_ = lean_box(0);
v_isShared_3022_ = v_isSharedCheck_3026_;
goto v_resetjp_3020_;
}
v_resetjp_3020_:
{
lean_object* v___x_3024_; 
if (v_isShared_3022_ == 0)
{
v___x_3024_ = v___x_3021_;
goto v_reusejp_3023_;
}
else
{
lean_object* v_reuseFailAlloc_3025_; 
v_reuseFailAlloc_3025_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3025_, 0, v_a_3019_);
v___x_3024_ = v_reuseFailAlloc_3025_;
goto v_reusejp_3023_;
}
v_reusejp_3023_:
{
return v___x_3024_;
}
}
}
}
else
{
lean_object* v_a_3027_; lean_object* v___x_3029_; uint8_t v_isShared_3030_; uint8_t v_isSharedCheck_3034_; 
lean_dec_ref(v___x_2995_);
lean_dec(v___x_2991_);
lean_del_object(v___x_2976_);
lean_dec(v_fst_2974_);
v_a_3027_ = lean_ctor_get(v___x_2996_, 0);
v_isSharedCheck_3034_ = !lean_is_exclusive(v___x_2996_);
if (v_isSharedCheck_3034_ == 0)
{
v___x_3029_ = v___x_2996_;
v_isShared_3030_ = v_isSharedCheck_3034_;
goto v_resetjp_3028_;
}
else
{
lean_inc(v_a_3027_);
lean_dec(v___x_2996_);
v___x_3029_ = lean_box(0);
v_isShared_3030_ = v_isSharedCheck_3034_;
goto v_resetjp_3028_;
}
v_resetjp_3028_:
{
lean_object* v___x_3032_; 
if (v_isShared_3030_ == 0)
{
v___x_3032_ = v___x_3029_;
goto v_reusejp_3031_;
}
else
{
lean_object* v_reuseFailAlloc_3033_; 
v_reuseFailAlloc_3033_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3033_, 0, v_a_3027_);
v___x_3032_ = v_reuseFailAlloc_3033_;
goto v_reusejp_3031_;
}
v_reusejp_3031_:
{
return v___x_3032_;
}
}
}
}
}
}
}
}
v___jp_2966_:
{
size_t v___x_2968_; size_t v___x_2969_; 
v___x_2968_ = ((size_t)1ULL);
v___x_2969_ = lean_usize_add(v_i_2961_, v___x_2968_);
v_i_2961_ = v___x_2969_;
v_b_2962_ = v_a_2967_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__0___redArg___boxed(lean_object* v___x_3041_, lean_object* v_as_3042_, lean_object* v_sz_3043_, lean_object* v_i_3044_, lean_object* v_b_3045_, lean_object* v___y_3046_, lean_object* v___y_3047_, lean_object* v___y_3048_){
_start:
{
size_t v_sz_boxed_3049_; size_t v_i_boxed_3050_; lean_object* v_res_3051_; 
v_sz_boxed_3049_ = lean_unbox_usize(v_sz_3043_);
lean_dec(v_sz_3043_);
v_i_boxed_3050_ = lean_unbox_usize(v_i_3044_);
lean_dec(v_i_3044_);
v_res_3051_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__0___redArg(v___x_3041_, v_as_3042_, v_sz_boxed_3049_, v_i_boxed_3050_, v_b_3045_, v___y_3046_, v___y_3047_);
lean_dec(v___y_3047_);
lean_dec_ref(v___y_3046_);
lean_dec_ref(v_as_3042_);
lean_dec_ref(v___x_3041_);
return v_res_3051_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment(lean_object* v_params_3052_, lean_object* v_args_3053_, lean_object* v_a_3054_, lean_object* v_a_3055_, lean_object* v_a_3056_, lean_object* v_a_3057_, lean_object* v_a_3058_, lean_object* v_a_3059_){
_start:
{
uint8_t v_ret_3061_; lean_object* v___x_3062_; lean_object* v_env_3063_; lean_object* v___x_3064_; lean_object* v___x_3065_; lean_object* v___x_3066_; lean_object* v___x_3067_; lean_object* v___x_3068_; size_t v_sz_3069_; size_t v___x_3070_; lean_object* v___x_3071_; 
v_ret_3061_ = 0;
v___x_3062_ = lean_st_ref_get(v_a_3059_);
v_env_3063_ = lean_ctor_get(v___x_3062_, 0);
lean_inc_ref(v_env_3063_);
lean_dec(v___x_3062_);
v___x_3064_ = lean_unsigned_to_nat(0u);
v___x_3065_ = lean_array_get_size(v_args_3053_);
v___x_3066_ = l_Array_toSubarray___redArg(v_args_3053_, v___x_3064_, v___x_3065_);
v___x_3067_ = lean_box(v_ret_3061_);
v___x_3068_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3068_, 0, v___x_3067_);
lean_ctor_set(v___x_3068_, 1, v___x_3066_);
v_sz_3069_ = lean_array_size(v_params_3052_);
v___x_3070_ = ((size_t)0ULL);
v___x_3071_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__0___redArg(v_env_3063_, v_params_3052_, v_sz_3069_, v___x_3070_, v___x_3068_, v_a_3054_, v_a_3055_);
lean_dec_ref(v_env_3063_);
if (lean_obj_tag(v___x_3071_) == 0)
{
lean_object* v_a_3072_; lean_object* v___x_3074_; uint8_t v_isShared_3075_; uint8_t v_isSharedCheck_3089_; 
v_a_3072_ = lean_ctor_get(v___x_3071_, 0);
v_isSharedCheck_3089_ = !lean_is_exclusive(v___x_3071_);
if (v_isSharedCheck_3089_ == 0)
{
v___x_3074_ = v___x_3071_;
v_isShared_3075_ = v_isSharedCheck_3089_;
goto v_resetjp_3073_;
}
else
{
lean_inc(v_a_3072_);
lean_dec(v___x_3071_);
v___x_3074_ = lean_box(0);
v_isShared_3075_ = v_isSharedCheck_3089_;
goto v_resetjp_3073_;
}
v_resetjp_3073_:
{
lean_object* v_fst_3076_; lean_object* v_lower_3078_; lean_object* v_upper_3079_; lean_object* v___x_3083_; uint8_t v___x_3084_; 
v_fst_3076_ = lean_ctor_get(v_a_3072_, 0);
lean_inc(v_fst_3076_);
lean_dec(v_a_3072_);
v___x_3083_ = lean_array_get_size(v_params_3052_);
v___x_3084_ = lean_nat_dec_eq(v___x_3083_, v___x_3065_);
if (v___x_3084_ == 0)
{
uint8_t v___x_3085_; 
lean_del_object(v___x_3074_);
v___x_3085_ = lean_nat_dec_le(v___x_3065_, v___x_3064_);
if (v___x_3085_ == 0)
{
v_lower_3078_ = v___x_3065_;
v_upper_3079_ = v___x_3083_;
goto v___jp_3077_;
}
else
{
v_lower_3078_ = v___x_3064_;
v_upper_3079_ = v___x_3083_;
goto v___jp_3077_;
}
}
else
{
lean_object* v___x_3087_; 
lean_dec_ref(v_params_3052_);
if (v_isShared_3075_ == 0)
{
lean_ctor_set(v___x_3074_, 0, v_fst_3076_);
v___x_3087_ = v___x_3074_;
goto v_reusejp_3086_;
}
else
{
lean_object* v_reuseFailAlloc_3088_; 
v_reuseFailAlloc_3088_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3088_, 0, v_fst_3076_);
v___x_3087_ = v_reuseFailAlloc_3088_;
goto v_reusejp_3086_;
}
v_reusejp_3086_:
{
return v___x_3087_;
}
}
v___jp_3077_:
{
lean_object* v___x_3080_; uint8_t v___x_3081_; lean_object* v___x_3082_; 
v___x_3080_ = l_Array_toSubarray___redArg(v_params_3052_, v_lower_3078_, v_upper_3079_);
v___x_3081_ = lean_unbox(v_fst_3076_);
lean_dec(v_fst_3076_);
v___x_3082_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__1___redArg(v___x_3080_, v___x_3081_, v_a_3054_, v_a_3055_, v_a_3059_);
return v___x_3082_;
}
}
}
else
{
lean_object* v_a_3090_; lean_object* v___x_3092_; uint8_t v_isShared_3093_; uint8_t v_isSharedCheck_3097_; 
lean_dec_ref(v_params_3052_);
v_a_3090_ = lean_ctor_get(v___x_3071_, 0);
v_isSharedCheck_3097_ = !lean_is_exclusive(v___x_3071_);
if (v_isSharedCheck_3097_ == 0)
{
v___x_3092_ = v___x_3071_;
v_isShared_3093_ = v_isSharedCheck_3097_;
goto v_resetjp_3091_;
}
else
{
lean_inc(v_a_3090_);
lean_dec(v___x_3071_);
v___x_3092_ = lean_box(0);
v_isShared_3093_ = v_isSharedCheck_3097_;
goto v_resetjp_3091_;
}
v_resetjp_3091_:
{
lean_object* v___x_3095_; 
if (v_isShared_3093_ == 0)
{
v___x_3095_ = v___x_3092_;
goto v_reusejp_3094_;
}
else
{
lean_object* v_reuseFailAlloc_3096_; 
v_reuseFailAlloc_3096_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3096_, 0, v_a_3090_);
v___x_3095_ = v_reuseFailAlloc_3096_;
goto v_reusejp_3094_;
}
v_reusejp_3094_:
{
return v___x_3095_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment___boxed(lean_object* v_params_3098_, lean_object* v_args_3099_, lean_object* v_a_3100_, lean_object* v_a_3101_, lean_object* v_a_3102_, lean_object* v_a_3103_, lean_object* v_a_3104_, lean_object* v_a_3105_, lean_object* v_a_3106_){
_start:
{
lean_object* v_res_3107_; 
v_res_3107_ = l_Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment(v_params_3098_, v_args_3099_, v_a_3100_, v_a_3101_, v_a_3102_, v_a_3103_, v_a_3104_, v_a_3105_);
lean_dec(v_a_3105_);
lean_dec_ref(v_a_3104_);
lean_dec(v_a_3103_);
lean_dec_ref(v_a_3102_);
lean_dec(v_a_3101_);
lean_dec_ref(v_a_3100_);
return v_res_3107_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__0(lean_object* v___x_3108_, lean_object* v_as_3109_, size_t v_sz_3110_, size_t v_i_3111_, lean_object* v_b_3112_, lean_object* v___y_3113_, lean_object* v___y_3114_, lean_object* v___y_3115_, lean_object* v___y_3116_, lean_object* v___y_3117_, lean_object* v___y_3118_){
_start:
{
lean_object* v___x_3120_; 
v___x_3120_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__0___redArg(v___x_3108_, v_as_3109_, v_sz_3110_, v_i_3111_, v_b_3112_, v___y_3113_, v___y_3114_);
return v___x_3120_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__0___boxed(lean_object* v___x_3121_, lean_object* v_as_3122_, lean_object* v_sz_3123_, lean_object* v_i_3124_, lean_object* v_b_3125_, lean_object* v___y_3126_, lean_object* v___y_3127_, lean_object* v___y_3128_, lean_object* v___y_3129_, lean_object* v___y_3130_, lean_object* v___y_3131_, lean_object* v___y_3132_){
_start:
{
size_t v_sz_boxed_3133_; size_t v_i_boxed_3134_; lean_object* v_res_3135_; 
v_sz_boxed_3133_ = lean_unbox_usize(v_sz_3123_);
lean_dec(v_sz_3123_);
v_i_boxed_3134_ = lean_unbox_usize(v_i_3124_);
lean_dec(v_i_3124_);
v_res_3135_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__0(v___x_3121_, v_as_3122_, v_sz_boxed_3133_, v_i_boxed_3134_, v_b_3125_, v___y_3126_, v___y_3127_, v___y_3128_, v___y_3129_, v___y_3130_, v___y_3131_);
lean_dec(v___y_3131_);
lean_dec_ref(v___y_3130_);
lean_dec(v___y_3129_);
lean_dec_ref(v___y_3128_);
lean_dec(v___y_3127_);
lean_dec_ref(v___y_3126_);
lean_dec_ref(v_as_3122_);
lean_dec_ref(v___x_3121_);
return v_res_3135_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__1(lean_object* v_inst_3136_, lean_object* v_R_3137_, lean_object* v_a_3138_, uint8_t v_b_3139_, lean_object* v_c_3140_, lean_object* v___y_3141_, lean_object* v___y_3142_, lean_object* v___y_3143_, lean_object* v___y_3144_, lean_object* v___y_3145_, lean_object* v___y_3146_){
_start:
{
lean_object* v___x_3148_; 
v___x_3148_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__1___redArg(v_a_3138_, v_b_3139_, v___y_3141_, v___y_3142_, v___y_3146_);
return v___x_3148_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__1___boxed(lean_object* v_inst_3149_, lean_object* v_R_3150_, lean_object* v_a_3151_, lean_object* v_b_3152_, lean_object* v_c_3153_, lean_object* v___y_3154_, lean_object* v___y_3155_, lean_object* v___y_3156_, lean_object* v___y_3157_, lean_object* v___y_3158_, lean_object* v___y_3159_, lean_object* v___y_3160_){
_start:
{
uint8_t v_b_boxed_3161_; lean_object* v_res_3162_; 
v_b_boxed_3161_ = lean_unbox(v_b_3152_);
v_res_3162_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__1(v_inst_3149_, v_R_3150_, v_a_3151_, v_b_boxed_3161_, v_c_3153_, v___y_3154_, v___y_3155_, v___y_3156_, v___y_3157_, v___y_3158_, v___y_3159_);
lean_dec(v___y_3159_);
lean_dec_ref(v___y_3158_);
lean_dec(v___y_3157_);
lean_dec_ref(v___y_3156_);
lean_dec(v___y_3155_);
lean_dec_ref(v___y_3154_);
return v_res_3162_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsTop_spec__0___redArg(lean_object* v_as_3163_, size_t v_sz_3164_, size_t v_i_3165_, uint8_t v_b_3166_, lean_object* v___y_3167_, lean_object* v___y_3168_){
_start:
{
uint8_t v_a_3171_; uint8_t v___x_3175_; 
v___x_3175_ = lean_usize_dec_lt(v_i_3165_, v_sz_3164_);
if (v___x_3175_ == 0)
{
lean_object* v___x_3176_; lean_object* v___x_3177_; 
v___x_3176_ = lean_box(v_b_3166_);
v___x_3177_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3177_, 0, v___x_3176_);
return v___x_3177_;
}
else
{
lean_object* v_a_3178_; lean_object* v_fvarId_3179_; lean_object* v___x_3180_; 
v_a_3178_ = lean_array_uget_borrowed(v_as_3163_, v_i_3165_);
v_fvarId_3179_ = lean_ctor_get(v_a_3178_, 0);
v___x_3180_ = l_Lean_Compiler_LCNF_UnreachableBranches_findVarValue___redArg(v_fvarId_3179_, v___y_3167_, v___y_3168_);
if (lean_obj_tag(v___x_3180_) == 0)
{
lean_object* v_a_3181_; lean_object* v___x_3182_; uint8_t v___x_3183_; 
v_a_3181_ = lean_ctor_get(v___x_3180_, 0);
lean_inc(v_a_3181_);
lean_dec_ref_known(v___x_3180_, 1);
v___x_3182_ = lean_box(1);
v___x_3183_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_beq(v___x_3182_, v_a_3181_);
lean_dec(v_a_3181_);
if (v___x_3183_ == 0)
{
lean_object* v___f_3184_; lean_object* v___x_3185_; 
lean_inc(v_fvarId_3179_);
v___f_3184_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__0___redArg___lam__0), 3, 2);
lean_closure_set(v___f_3184_, 0, v_fvarId_3179_);
lean_closure_set(v___f_3184_, 1, v___x_3182_);
v___x_3185_ = l_Lean_Compiler_LCNF_UnreachableBranches_modifyAssignment___redArg(v___f_3184_, v___y_3167_, v___y_3168_);
if (lean_obj_tag(v___x_3185_) == 0)
{
lean_dec_ref_known(v___x_3185_, 1);
v_a_3171_ = v___x_3175_;
goto v___jp_3170_;
}
else
{
lean_object* v_a_3186_; lean_object* v___x_3188_; uint8_t v_isShared_3189_; uint8_t v_isSharedCheck_3193_; 
v_a_3186_ = lean_ctor_get(v___x_3185_, 0);
v_isSharedCheck_3193_ = !lean_is_exclusive(v___x_3185_);
if (v_isSharedCheck_3193_ == 0)
{
v___x_3188_ = v___x_3185_;
v_isShared_3189_ = v_isSharedCheck_3193_;
goto v_resetjp_3187_;
}
else
{
lean_inc(v_a_3186_);
lean_dec(v___x_3185_);
v___x_3188_ = lean_box(0);
v_isShared_3189_ = v_isSharedCheck_3193_;
goto v_resetjp_3187_;
}
v_resetjp_3187_:
{
lean_object* v___x_3191_; 
if (v_isShared_3189_ == 0)
{
v___x_3191_ = v___x_3188_;
goto v_reusejp_3190_;
}
else
{
lean_object* v_reuseFailAlloc_3192_; 
v_reuseFailAlloc_3192_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3192_, 0, v_a_3186_);
v___x_3191_ = v_reuseFailAlloc_3192_;
goto v_reusejp_3190_;
}
v_reusejp_3190_:
{
return v___x_3191_;
}
}
}
}
else
{
v_a_3171_ = v_b_3166_;
goto v___jp_3170_;
}
}
else
{
lean_object* v_a_3194_; lean_object* v___x_3196_; uint8_t v_isShared_3197_; uint8_t v_isSharedCheck_3201_; 
v_a_3194_ = lean_ctor_get(v___x_3180_, 0);
v_isSharedCheck_3201_ = !lean_is_exclusive(v___x_3180_);
if (v_isSharedCheck_3201_ == 0)
{
v___x_3196_ = v___x_3180_;
v_isShared_3197_ = v_isSharedCheck_3201_;
goto v_resetjp_3195_;
}
else
{
lean_inc(v_a_3194_);
lean_dec(v___x_3180_);
v___x_3196_ = lean_box(0);
v_isShared_3197_ = v_isSharedCheck_3201_;
goto v_resetjp_3195_;
}
v_resetjp_3195_:
{
lean_object* v___x_3199_; 
if (v_isShared_3197_ == 0)
{
v___x_3199_ = v___x_3196_;
goto v_reusejp_3198_;
}
else
{
lean_object* v_reuseFailAlloc_3200_; 
v_reuseFailAlloc_3200_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3200_, 0, v_a_3194_);
v___x_3199_ = v_reuseFailAlloc_3200_;
goto v_reusejp_3198_;
}
v_reusejp_3198_:
{
return v___x_3199_;
}
}
}
}
v___jp_3170_:
{
size_t v___x_3172_; size_t v___x_3173_; 
v___x_3172_ = ((size_t)1ULL);
v___x_3173_ = lean_usize_add(v_i_3165_, v___x_3172_);
v_i_3165_ = v___x_3173_;
v_b_3166_ = v_a_3171_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsTop_spec__0___redArg___boxed(lean_object* v_as_3202_, lean_object* v_sz_3203_, lean_object* v_i_3204_, lean_object* v_b_3205_, lean_object* v___y_3206_, lean_object* v___y_3207_, lean_object* v___y_3208_){
_start:
{
size_t v_sz_boxed_3209_; size_t v_i_boxed_3210_; uint8_t v_b_boxed_3211_; lean_object* v_res_3212_; 
v_sz_boxed_3209_ = lean_unbox_usize(v_sz_3203_);
lean_dec(v_sz_3203_);
v_i_boxed_3210_ = lean_unbox_usize(v_i_3204_);
lean_dec(v_i_3204_);
v_b_boxed_3211_ = lean_unbox(v_b_3205_);
v_res_3212_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsTop_spec__0___redArg(v_as_3202_, v_sz_boxed_3209_, v_i_boxed_3210_, v_b_boxed_3211_, v___y_3206_, v___y_3207_);
lean_dec(v___y_3207_);
lean_dec_ref(v___y_3206_);
lean_dec_ref(v_as_3202_);
return v_res_3212_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsTop(lean_object* v_params_3213_, lean_object* v_a_3214_, lean_object* v_a_3215_, lean_object* v_a_3216_, lean_object* v_a_3217_, lean_object* v_a_3218_, lean_object* v_a_3219_){
_start:
{
uint8_t v_ret_3221_; size_t v_sz_3222_; size_t v___x_3223_; lean_object* v___x_3224_; 
v_ret_3221_ = 0;
v_sz_3222_ = lean_array_size(v_params_3213_);
v___x_3223_ = ((size_t)0ULL);
v___x_3224_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsTop_spec__0___redArg(v_params_3213_, v_sz_3222_, v___x_3223_, v_ret_3221_, v_a_3214_, v_a_3215_);
return v___x_3224_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsTop___boxed(lean_object* v_params_3225_, lean_object* v_a_3226_, lean_object* v_a_3227_, lean_object* v_a_3228_, lean_object* v_a_3229_, lean_object* v_a_3230_, lean_object* v_a_3231_, lean_object* v_a_3232_){
_start:
{
lean_object* v_res_3233_; 
v_res_3233_ = l_Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsTop(v_params_3225_, v_a_3226_, v_a_3227_, v_a_3228_, v_a_3229_, v_a_3230_, v_a_3231_);
lean_dec(v_a_3231_);
lean_dec_ref(v_a_3230_);
lean_dec(v_a_3229_);
lean_dec_ref(v_a_3228_);
lean_dec(v_a_3227_);
lean_dec_ref(v_a_3226_);
lean_dec_ref(v_params_3225_);
return v_res_3233_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsTop_spec__0(lean_object* v_as_3234_, size_t v_sz_3235_, size_t v_i_3236_, uint8_t v_b_3237_, lean_object* v___y_3238_, lean_object* v___y_3239_, lean_object* v___y_3240_, lean_object* v___y_3241_, lean_object* v___y_3242_, lean_object* v___y_3243_){
_start:
{
lean_object* v___x_3245_; 
v___x_3245_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsTop_spec__0___redArg(v_as_3234_, v_sz_3235_, v_i_3236_, v_b_3237_, v___y_3238_, v___y_3239_);
return v___x_3245_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsTop_spec__0___boxed(lean_object* v_as_3246_, lean_object* v_sz_3247_, lean_object* v_i_3248_, lean_object* v_b_3249_, lean_object* v___y_3250_, lean_object* v___y_3251_, lean_object* v___y_3252_, lean_object* v___y_3253_, lean_object* v___y_3254_, lean_object* v___y_3255_, lean_object* v___y_3256_){
_start:
{
size_t v_sz_boxed_3257_; size_t v_i_boxed_3258_; uint8_t v_b_boxed_3259_; lean_object* v_res_3260_; 
v_sz_boxed_3257_ = lean_unbox_usize(v_sz_3247_);
lean_dec(v_sz_3247_);
v_i_boxed_3258_ = lean_unbox_usize(v_i_3248_);
lean_dec(v_i_3248_);
v_b_boxed_3259_ = lean_unbox(v_b_3249_);
v_res_3260_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsTop_spec__0(v_as_3246_, v_sz_boxed_3257_, v_i_boxed_3258_, v_b_boxed_3259_, v___y_3250_, v___y_3251_, v___y_3252_, v___y_3253_, v___y_3254_, v___y_3255_);
lean_dec(v___y_3255_);
lean_dec_ref(v___y_3254_);
lean_dec(v___y_3253_);
lean_dec_ref(v___y_3252_);
lean_dec(v___y_3251_);
lean_dec_ref(v___y_3250_);
lean_dec_ref(v_as_3246_);
return v_res_3260_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams_spec__0___redArg(lean_object* v_as_3261_, size_t v_i_3262_, size_t v_stop_3263_, lean_object* v_b_3264_, lean_object* v___y_3265_, lean_object* v___y_3266_){
_start:
{
uint8_t v___x_3268_; 
v___x_3268_ = lean_usize_dec_eq(v_i_3262_, v_stop_3263_);
if (v___x_3268_ == 0)
{
lean_object* v___x_3269_; lean_object* v_fvarId_3270_; lean_object* v___x_3271_; 
v___x_3269_ = lean_array_uget_borrowed(v_as_3261_, v_i_3262_);
v_fvarId_3270_ = lean_ctor_get(v___x_3269_, 0);
lean_inc(v_fvarId_3270_);
v___x_3271_ = l_Lean_Compiler_LCNF_UnreachableBranches_resetVarAssignment___redArg(v_fvarId_3270_, v___y_3265_, v___y_3266_);
if (lean_obj_tag(v___x_3271_) == 0)
{
lean_object* v_a_3272_; size_t v___x_3273_; size_t v___x_3274_; 
v_a_3272_ = lean_ctor_get(v___x_3271_, 0);
lean_inc(v_a_3272_);
lean_dec_ref_known(v___x_3271_, 1);
v___x_3273_ = ((size_t)1ULL);
v___x_3274_ = lean_usize_add(v_i_3262_, v___x_3273_);
v_i_3262_ = v___x_3274_;
v_b_3264_ = v_a_3272_;
goto _start;
}
else
{
return v___x_3271_;
}
}
else
{
lean_object* v___x_3276_; 
v___x_3276_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3276_, 0, v_b_3264_);
return v___x_3276_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams_spec__0___redArg___boxed(lean_object* v_as_3277_, lean_object* v_i_3278_, lean_object* v_stop_3279_, lean_object* v_b_3280_, lean_object* v___y_3281_, lean_object* v___y_3282_, lean_object* v___y_3283_){
_start:
{
size_t v_i_boxed_3284_; size_t v_stop_boxed_3285_; lean_object* v_res_3286_; 
v_i_boxed_3284_ = lean_unbox_usize(v_i_3278_);
lean_dec(v_i_3278_);
v_stop_boxed_3285_ = lean_unbox_usize(v_stop_3279_);
lean_dec(v_stop_3279_);
v_res_3286_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams_spec__0___redArg(v_as_3277_, v_i_boxed_3284_, v_stop_boxed_3285_, v_b_3280_, v___y_3281_, v___y_3282_);
lean_dec(v___y_3282_);
lean_dec_ref(v___y_3281_);
lean_dec_ref(v_as_3277_);
return v_res_3286_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams(lean_object* v_x_3287_, lean_object* v_a_3288_, lean_object* v_a_3289_, lean_object* v_a_3290_, lean_object* v_a_3291_, lean_object* v_a_3292_, lean_object* v_a_3293_){
_start:
{
lean_object* v_decl_3296_; lean_object* v_k_3297_; lean_object* v___y_3298_; lean_object* v___y_3299_; lean_object* v___y_3300_; lean_object* v___y_3301_; lean_object* v___y_3302_; lean_object* v___y_3303_; 
switch(lean_obj_tag(v_x_3287_))
{
case 0:
{
lean_object* v_k_3314_; 
v_k_3314_ = lean_ctor_get(v_x_3287_, 1);
lean_inc_ref(v_k_3314_);
lean_dec_ref_known(v_x_3287_, 2);
v_x_3287_ = v_k_3314_;
goto _start;
}
case 3:
{
lean_object* v___x_3316_; lean_object* v___x_3317_; 
lean_dec_ref_known(v_x_3287_, 2);
v___x_3316_ = lean_box(0);
v___x_3317_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3317_, 0, v___x_3316_);
return v___x_3317_;
}
case 4:
{
lean_object* v_cases_3318_; lean_object* v___x_3320_; uint8_t v_isShared_3321_; uint8_t v_isSharedCheck_3333_; 
v_cases_3318_ = lean_ctor_get(v_x_3287_, 0);
v_isSharedCheck_3333_ = !lean_is_exclusive(v_x_3287_);
if (v_isSharedCheck_3333_ == 0)
{
v___x_3320_ = v_x_3287_;
v_isShared_3321_ = v_isSharedCheck_3333_;
goto v_resetjp_3319_;
}
else
{
lean_inc(v_cases_3318_);
lean_dec(v_x_3287_);
v___x_3320_ = lean_box(0);
v_isShared_3321_ = v_isSharedCheck_3333_;
goto v_resetjp_3319_;
}
v_resetjp_3319_:
{
lean_object* v_alts_3322_; lean_object* v___x_3323_; lean_object* v___x_3324_; lean_object* v___x_3325_; uint8_t v___x_3326_; 
v_alts_3322_ = lean_ctor_get(v_cases_3318_, 3);
lean_inc_ref(v_alts_3322_);
lean_dec_ref(v_cases_3318_);
v___x_3323_ = lean_unsigned_to_nat(0u);
v___x_3324_ = lean_array_get_size(v_alts_3322_);
v___x_3325_ = lean_box(0);
v___x_3326_ = lean_nat_dec_lt(v___x_3323_, v___x_3324_);
if (v___x_3326_ == 0)
{
lean_object* v___x_3328_; 
lean_dec_ref(v_alts_3322_);
if (v_isShared_3321_ == 0)
{
lean_ctor_set_tag(v___x_3320_, 0);
lean_ctor_set(v___x_3320_, 0, v___x_3325_);
v___x_3328_ = v___x_3320_;
goto v_reusejp_3327_;
}
else
{
lean_object* v_reuseFailAlloc_3329_; 
v_reuseFailAlloc_3329_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3329_, 0, v___x_3325_);
v___x_3328_ = v_reuseFailAlloc_3329_;
goto v_reusejp_3327_;
}
v_reusejp_3327_:
{
return v___x_3328_;
}
}
else
{
size_t v___x_3330_; size_t v___x_3331_; lean_object* v___x_3332_; 
lean_del_object(v___x_3320_);
v___x_3330_ = ((size_t)0ULL);
v___x_3331_ = lean_usize_of_nat(v___x_3324_);
v___x_3332_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams_spec__1(v_alts_3322_, v___x_3330_, v___x_3331_, v___x_3325_, v_a_3288_, v_a_3289_, v_a_3290_, v_a_3291_, v_a_3292_, v_a_3293_);
lean_dec_ref(v_alts_3322_);
return v___x_3332_;
}
}
}
case 5:
{
lean_object* v___x_3335_; uint8_t v_isShared_3336_; uint8_t v_isSharedCheck_3341_; 
v_isSharedCheck_3341_ = !lean_is_exclusive(v_x_3287_);
if (v_isSharedCheck_3341_ == 0)
{
lean_object* v_unused_3342_; 
v_unused_3342_ = lean_ctor_get(v_x_3287_, 0);
lean_dec(v_unused_3342_);
v___x_3335_ = v_x_3287_;
v_isShared_3336_ = v_isSharedCheck_3341_;
goto v_resetjp_3334_;
}
else
{
lean_dec(v_x_3287_);
v___x_3335_ = lean_box(0);
v_isShared_3336_ = v_isSharedCheck_3341_;
goto v_resetjp_3334_;
}
v_resetjp_3334_:
{
lean_object* v___x_3337_; lean_object* v___x_3339_; 
v___x_3337_ = lean_box(0);
if (v_isShared_3336_ == 0)
{
lean_ctor_set_tag(v___x_3335_, 0);
lean_ctor_set(v___x_3335_, 0, v___x_3337_);
v___x_3339_ = v___x_3335_;
goto v_reusejp_3338_;
}
else
{
lean_object* v_reuseFailAlloc_3340_; 
v_reuseFailAlloc_3340_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3340_, 0, v___x_3337_);
v___x_3339_ = v_reuseFailAlloc_3340_;
goto v_reusejp_3338_;
}
v_reusejp_3338_:
{
return v___x_3339_;
}
}
}
case 6:
{
lean_object* v___x_3344_; uint8_t v_isShared_3345_; uint8_t v_isSharedCheck_3350_; 
v_isSharedCheck_3350_ = !lean_is_exclusive(v_x_3287_);
if (v_isSharedCheck_3350_ == 0)
{
lean_object* v_unused_3351_; 
v_unused_3351_ = lean_ctor_get(v_x_3287_, 0);
lean_dec(v_unused_3351_);
v___x_3344_ = v_x_3287_;
v_isShared_3345_ = v_isSharedCheck_3350_;
goto v_resetjp_3343_;
}
else
{
lean_dec(v_x_3287_);
v___x_3344_ = lean_box(0);
v_isShared_3345_ = v_isSharedCheck_3350_;
goto v_resetjp_3343_;
}
v_resetjp_3343_:
{
lean_object* v___x_3346_; lean_object* v___x_3348_; 
v___x_3346_ = lean_box(0);
if (v_isShared_3345_ == 0)
{
lean_ctor_set_tag(v___x_3344_, 0);
lean_ctor_set(v___x_3344_, 0, v___x_3346_);
v___x_3348_ = v___x_3344_;
goto v_reusejp_3347_;
}
else
{
lean_object* v_reuseFailAlloc_3349_; 
v_reuseFailAlloc_3349_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3349_, 0, v___x_3346_);
v___x_3348_ = v_reuseFailAlloc_3349_;
goto v_reusejp_3347_;
}
v_reusejp_3347_:
{
return v___x_3348_;
}
}
}
default: 
{
lean_object* v_decl_3352_; lean_object* v_k_3353_; 
v_decl_3352_ = lean_ctor_get(v_x_3287_, 0);
lean_inc_ref(v_decl_3352_);
v_k_3353_ = lean_ctor_get(v_x_3287_, 1);
lean_inc_ref(v_k_3353_);
lean_dec_ref(v_x_3287_);
v_decl_3296_ = v_decl_3352_;
v_k_3297_ = v_k_3353_;
v___y_3298_ = v_a_3288_;
v___y_3299_ = v_a_3289_;
v___y_3300_ = v_a_3290_;
v___y_3301_ = v_a_3291_;
v___y_3302_ = v_a_3292_;
v___y_3303_ = v_a_3293_;
goto v___jp_3295_;
}
}
v___jp_3295_:
{
lean_object* v_params_3304_; lean_object* v___x_3305_; lean_object* v___x_3306_; uint8_t v___x_3307_; 
v_params_3304_ = lean_ctor_get(v_decl_3296_, 2);
lean_inc_ref(v_params_3304_);
lean_dec_ref(v_decl_3296_);
v___x_3305_ = lean_unsigned_to_nat(0u);
v___x_3306_ = lean_array_get_size(v_params_3304_);
v___x_3307_ = lean_nat_dec_lt(v___x_3305_, v___x_3306_);
if (v___x_3307_ == 0)
{
lean_dec_ref(v_params_3304_);
v_x_3287_ = v_k_3297_;
v_a_3288_ = v___y_3298_;
v_a_3289_ = v___y_3299_;
v_a_3290_ = v___y_3300_;
v_a_3291_ = v___y_3301_;
v_a_3292_ = v___y_3302_;
v_a_3293_ = v___y_3303_;
goto _start;
}
else
{
lean_object* v___x_3309_; size_t v___x_3310_; size_t v___x_3311_; lean_object* v___x_3312_; 
v___x_3309_ = lean_box(0);
v___x_3310_ = ((size_t)0ULL);
v___x_3311_ = lean_usize_of_nat(v___x_3306_);
v___x_3312_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams_spec__0___redArg(v_params_3304_, v___x_3310_, v___x_3311_, v___x_3309_, v___y_3298_, v___y_3299_);
lean_dec_ref(v_params_3304_);
if (lean_obj_tag(v___x_3312_) == 0)
{
lean_dec_ref_known(v___x_3312_, 1);
v_x_3287_ = v_k_3297_;
v_a_3288_ = v___y_3298_;
v_a_3289_ = v___y_3299_;
v_a_3290_ = v___y_3300_;
v_a_3291_ = v___y_3301_;
v_a_3292_ = v___y_3302_;
v_a_3293_ = v___y_3303_;
goto _start;
}
else
{
lean_dec_ref(v_k_3297_);
return v___x_3312_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams_spec__1(lean_object* v_as_3354_, size_t v_i_3355_, size_t v_stop_3356_, lean_object* v_b_3357_, lean_object* v___y_3358_, lean_object* v___y_3359_, lean_object* v___y_3360_, lean_object* v___y_3361_, lean_object* v___y_3362_, lean_object* v___y_3363_){
_start:
{
lean_object* v___y_3366_; uint8_t v___x_3372_; 
v___x_3372_ = lean_usize_dec_eq(v_i_3355_, v_stop_3356_);
if (v___x_3372_ == 0)
{
lean_object* v___x_3373_; 
v___x_3373_ = lean_array_uget_borrowed(v_as_3354_, v_i_3355_);
switch(lean_obj_tag(v___x_3373_))
{
case 0:
{
lean_object* v_code_3374_; 
v_code_3374_ = lean_ctor_get(v___x_3373_, 2);
lean_inc_ref(v_code_3374_);
v___y_3366_ = v_code_3374_;
goto v___jp_3365_;
}
case 1:
{
lean_object* v_code_3375_; 
v_code_3375_ = lean_ctor_get(v___x_3373_, 1);
lean_inc_ref(v_code_3375_);
v___y_3366_ = v_code_3375_;
goto v___jp_3365_;
}
default: 
{
lean_object* v_code_3376_; 
v_code_3376_ = lean_ctor_get(v___x_3373_, 0);
lean_inc_ref(v_code_3376_);
v___y_3366_ = v_code_3376_;
goto v___jp_3365_;
}
}
}
else
{
lean_object* v___x_3377_; 
v___x_3377_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3377_, 0, v_b_3357_);
return v___x_3377_;
}
v___jp_3365_:
{
lean_object* v___x_3367_; 
v___x_3367_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams(v___y_3366_, v___y_3358_, v___y_3359_, v___y_3360_, v___y_3361_, v___y_3362_, v___y_3363_);
if (lean_obj_tag(v___x_3367_) == 0)
{
lean_object* v_a_3368_; size_t v___x_3369_; size_t v___x_3370_; 
v_a_3368_ = lean_ctor_get(v___x_3367_, 0);
lean_inc(v_a_3368_);
lean_dec_ref_known(v___x_3367_, 1);
v___x_3369_ = ((size_t)1ULL);
v___x_3370_ = lean_usize_add(v_i_3355_, v___x_3369_);
v_i_3355_ = v___x_3370_;
v_b_3357_ = v_a_3368_;
goto _start;
}
else
{
return v___x_3367_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams_spec__1___boxed(lean_object* v_as_3378_, lean_object* v_i_3379_, lean_object* v_stop_3380_, lean_object* v_b_3381_, lean_object* v___y_3382_, lean_object* v___y_3383_, lean_object* v___y_3384_, lean_object* v___y_3385_, lean_object* v___y_3386_, lean_object* v___y_3387_, lean_object* v___y_3388_){
_start:
{
size_t v_i_boxed_3389_; size_t v_stop_boxed_3390_; lean_object* v_res_3391_; 
v_i_boxed_3389_ = lean_unbox_usize(v_i_3379_);
lean_dec(v_i_3379_);
v_stop_boxed_3390_ = lean_unbox_usize(v_stop_3380_);
lean_dec(v_stop_3380_);
v_res_3391_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams_spec__1(v_as_3378_, v_i_boxed_3389_, v_stop_boxed_3390_, v_b_3381_, v___y_3382_, v___y_3383_, v___y_3384_, v___y_3385_, v___y_3386_, v___y_3387_);
lean_dec(v___y_3387_);
lean_dec_ref(v___y_3386_);
lean_dec(v___y_3385_);
lean_dec_ref(v___y_3384_);
lean_dec(v___y_3383_);
lean_dec_ref(v___y_3382_);
lean_dec_ref(v_as_3378_);
return v_res_3391_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams___boxed(lean_object* v_x_3392_, lean_object* v_a_3393_, lean_object* v_a_3394_, lean_object* v_a_3395_, lean_object* v_a_3396_, lean_object* v_a_3397_, lean_object* v_a_3398_, lean_object* v_a_3399_){
_start:
{
lean_object* v_res_3400_; 
v_res_3400_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams(v_x_3392_, v_a_3393_, v_a_3394_, v_a_3395_, v_a_3396_, v_a_3397_, v_a_3398_);
lean_dec(v_a_3398_);
lean_dec_ref(v_a_3397_);
lean_dec(v_a_3396_);
lean_dec_ref(v_a_3395_);
lean_dec(v_a_3394_);
lean_dec_ref(v_a_3393_);
return v_res_3400_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams_spec__0(lean_object* v_as_3401_, size_t v_i_3402_, size_t v_stop_3403_, lean_object* v_b_3404_, lean_object* v___y_3405_, lean_object* v___y_3406_, lean_object* v___y_3407_, lean_object* v___y_3408_, lean_object* v___y_3409_, lean_object* v___y_3410_){
_start:
{
lean_object* v___x_3412_; 
v___x_3412_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams_spec__0___redArg(v_as_3401_, v_i_3402_, v_stop_3403_, v_b_3404_, v___y_3405_, v___y_3406_);
return v___x_3412_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams_spec__0___boxed(lean_object* v_as_3413_, lean_object* v_i_3414_, lean_object* v_stop_3415_, lean_object* v_b_3416_, lean_object* v___y_3417_, lean_object* v___y_3418_, lean_object* v___y_3419_, lean_object* v___y_3420_, lean_object* v___y_3421_, lean_object* v___y_3422_, lean_object* v___y_3423_){
_start:
{
size_t v_i_boxed_3424_; size_t v_stop_boxed_3425_; lean_object* v_res_3426_; 
v_i_boxed_3424_ = lean_unbox_usize(v_i_3414_);
lean_dec(v_i_3414_);
v_stop_boxed_3425_ = lean_unbox_usize(v_stop_3415_);
lean_dec(v_stop_3415_);
v_res_3426_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams_spec__0(v_as_3413_, v_i_boxed_3424_, v_stop_boxed_3425_, v_b_3416_, v___y_3417_, v___y_3418_, v___y_3419_, v___y_3420_, v___y_3421_, v___y_3422_);
lean_dec(v___y_3422_);
lean_dec_ref(v___y_3421_);
lean_dec(v___y_3420_);
lean_dec_ref(v___y_3419_);
lean_dec(v___y_3418_);
lean_dec_ref(v___y_3417_);
lean_dec_ref(v_as_3413_);
return v_res_3426_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__0___redArg(lean_object* v_a_3427_, lean_object* v_b_3428_){
_start:
{
lean_object* v_array_3429_; lean_object* v_start_3430_; lean_object* v_stop_3431_; lean_object* v___x_3433_; uint8_t v_isShared_3434_; uint8_t v_isSharedCheck_3444_; 
v_array_3429_ = lean_ctor_get(v_a_3427_, 0);
v_start_3430_ = lean_ctor_get(v_a_3427_, 1);
v_stop_3431_ = lean_ctor_get(v_a_3427_, 2);
v_isSharedCheck_3444_ = !lean_is_exclusive(v_a_3427_);
if (v_isSharedCheck_3444_ == 0)
{
v___x_3433_ = v_a_3427_;
v_isShared_3434_ = v_isSharedCheck_3444_;
goto v_resetjp_3432_;
}
else
{
lean_inc(v_stop_3431_);
lean_inc(v_start_3430_);
lean_inc(v_array_3429_);
lean_dec(v_a_3427_);
v___x_3433_ = lean_box(0);
v_isShared_3434_ = v_isSharedCheck_3444_;
goto v_resetjp_3432_;
}
v_resetjp_3432_:
{
uint8_t v___x_3435_; 
v___x_3435_ = lean_nat_dec_lt(v_start_3430_, v_stop_3431_);
if (v___x_3435_ == 0)
{
lean_del_object(v___x_3433_);
lean_dec(v_stop_3431_);
lean_dec(v_start_3430_);
lean_dec_ref(v_array_3429_);
return v_b_3428_;
}
else
{
lean_object* v___x_3436_; lean_object* v___x_3437_; lean_object* v___x_3439_; 
v___x_3436_ = lean_unsigned_to_nat(1u);
v___x_3437_ = lean_nat_add(v_start_3430_, v___x_3436_);
lean_inc_ref(v_array_3429_);
if (v_isShared_3434_ == 0)
{
lean_ctor_set(v___x_3433_, 1, v___x_3437_);
v___x_3439_ = v___x_3433_;
goto v_reusejp_3438_;
}
else
{
lean_object* v_reuseFailAlloc_3443_; 
v_reuseFailAlloc_3443_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3443_, 0, v_array_3429_);
lean_ctor_set(v_reuseFailAlloc_3443_, 1, v___x_3437_);
lean_ctor_set(v_reuseFailAlloc_3443_, 2, v_stop_3431_);
v___x_3439_ = v_reuseFailAlloc_3443_;
goto v_reusejp_3438_;
}
v_reusejp_3438_:
{
lean_object* v___x_3440_; lean_object* v___x_3441_; 
v___x_3440_ = lean_array_fget(v_array_3429_, v_start_3430_);
lean_dec(v_start_3430_);
lean_dec_ref(v_array_3429_);
v___x_3441_ = lean_array_push(v_b_3428_, v___x_3440_);
v_a_3427_ = v___x_3439_;
v_b_3428_ = v___x_3441_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__1___redArg(size_t v_sz_3445_, size_t v_i_3446_, lean_object* v_bs_3447_, lean_object* v___y_3448_, lean_object* v___y_3449_){
_start:
{
uint8_t v___x_3451_; 
v___x_3451_ = lean_usize_dec_lt(v_i_3446_, v_sz_3445_);
if (v___x_3451_ == 0)
{
lean_object* v___x_3452_; 
v___x_3452_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3452_, 0, v_bs_3447_);
return v___x_3452_;
}
else
{
lean_object* v_v_3453_; lean_object* v___x_3454_; lean_object* v_bs_x27_3455_; lean_object* v___x_3456_; 
v_v_3453_ = lean_array_uget(v_bs_3447_, v_i_3446_);
v___x_3454_ = lean_unsigned_to_nat(0u);
v_bs_x27_3455_ = lean_array_uset(v_bs_3447_, v_i_3446_, v___x_3454_);
v___x_3456_ = l_Lean_Compiler_LCNF_UnreachableBranches_findArgValue___redArg(v_v_3453_, v___y_3448_, v___y_3449_);
lean_dec(v_v_3453_);
if (lean_obj_tag(v___x_3456_) == 0)
{
lean_object* v_a_3457_; size_t v___x_3458_; size_t v___x_3459_; lean_object* v___x_3460_; 
v_a_3457_ = lean_ctor_get(v___x_3456_, 0);
lean_inc(v_a_3457_);
lean_dec_ref_known(v___x_3456_, 1);
v___x_3458_ = ((size_t)1ULL);
v___x_3459_ = lean_usize_add(v_i_3446_, v___x_3458_);
v___x_3460_ = lean_array_uset(v_bs_x27_3455_, v_i_3446_, v_a_3457_);
v_i_3446_ = v___x_3459_;
v_bs_3447_ = v___x_3460_;
goto _start;
}
else
{
lean_object* v_a_3462_; lean_object* v___x_3464_; uint8_t v_isShared_3465_; uint8_t v_isSharedCheck_3469_; 
lean_dec_ref(v_bs_x27_3455_);
v_a_3462_ = lean_ctor_get(v___x_3456_, 0);
v_isSharedCheck_3469_ = !lean_is_exclusive(v___x_3456_);
if (v_isSharedCheck_3469_ == 0)
{
v___x_3464_ = v___x_3456_;
v_isShared_3465_ = v_isSharedCheck_3469_;
goto v_resetjp_3463_;
}
else
{
lean_inc(v_a_3462_);
lean_dec(v___x_3456_);
v___x_3464_ = lean_box(0);
v_isShared_3465_ = v_isSharedCheck_3469_;
goto v_resetjp_3463_;
}
v_resetjp_3463_:
{
lean_object* v___x_3467_; 
if (v_isShared_3465_ == 0)
{
v___x_3467_ = v___x_3464_;
goto v_reusejp_3466_;
}
else
{
lean_object* v_reuseFailAlloc_3468_; 
v_reuseFailAlloc_3468_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3468_, 0, v_a_3462_);
v___x_3467_ = v_reuseFailAlloc_3468_;
goto v_reusejp_3466_;
}
v_reusejp_3466_:
{
return v___x_3467_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__1___redArg___boxed(lean_object* v_sz_3470_, lean_object* v_i_3471_, lean_object* v_bs_3472_, lean_object* v___y_3473_, lean_object* v___y_3474_, lean_object* v___y_3475_){
_start:
{
size_t v_sz_boxed_3476_; size_t v_i_boxed_3477_; lean_object* v_res_3478_; 
v_sz_boxed_3476_ = lean_unbox_usize(v_sz_3470_);
lean_dec(v_sz_3470_);
v_i_boxed_3477_ = lean_unbox_usize(v_i_3471_);
lean_dec(v_i_3471_);
v_res_3478_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__1___redArg(v_sz_boxed_3476_, v_i_boxed_3477_, v_bs_3472_, v___y_3473_, v___y_3474_);
lean_dec(v___y_3474_);
lean_dec_ref(v___y_3473_);
return v_res_3478_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__7___redArg(lean_object* v_as_3479_, size_t v_i_3480_, size_t v_stop_3481_, lean_object* v_b_3482_, lean_object* v___y_3483_, lean_object* v___y_3484_, lean_object* v___y_3485_){
_start:
{
uint8_t v___x_3487_; 
v___x_3487_ = lean_usize_dec_eq(v_i_3480_, v_stop_3481_);
if (v___x_3487_ == 0)
{
lean_object* v___x_3488_; lean_object* v_fvarId_3489_; lean_object* v___x_3490_; lean_object* v___x_3491_; 
v___x_3488_ = lean_array_uget_borrowed(v_as_3479_, v_i_3480_);
v_fvarId_3489_ = lean_ctor_get(v___x_3488_, 0);
v___x_3490_ = lean_box(1);
lean_inc(v_fvarId_3489_);
v___x_3491_ = l_Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment___redArg(v_fvarId_3489_, v___x_3490_, v___y_3483_, v___y_3484_, v___y_3485_);
if (lean_obj_tag(v___x_3491_) == 0)
{
lean_object* v_a_3492_; size_t v___x_3493_; size_t v___x_3494_; 
v_a_3492_ = lean_ctor_get(v___x_3491_, 0);
lean_inc(v_a_3492_);
lean_dec_ref_known(v___x_3491_, 1);
v___x_3493_ = ((size_t)1ULL);
v___x_3494_ = lean_usize_add(v_i_3480_, v___x_3493_);
v_i_3480_ = v___x_3494_;
v_b_3482_ = v_a_3492_;
goto _start;
}
else
{
return v___x_3491_;
}
}
else
{
lean_object* v___x_3496_; 
v___x_3496_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3496_, 0, v_b_3482_);
return v___x_3496_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__7___redArg___boxed(lean_object* v_as_3497_, lean_object* v_i_3498_, lean_object* v_stop_3499_, lean_object* v_b_3500_, lean_object* v___y_3501_, lean_object* v___y_3502_, lean_object* v___y_3503_, lean_object* v___y_3504_){
_start:
{
size_t v_i_boxed_3505_; size_t v_stop_boxed_3506_; lean_object* v_res_3507_; 
v_i_boxed_3505_ = lean_unbox_usize(v_i_3498_);
lean_dec(v_i_3498_);
v_stop_boxed_3506_ = lean_unbox_usize(v_stop_3499_);
lean_dec(v_stop_3499_);
v_res_3507_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__7___redArg(v_as_3497_, v_i_boxed_3505_, v_stop_boxed_3506_, v_b_3500_, v___y_3501_, v___y_3502_, v___y_3503_);
lean_dec(v___y_3503_);
lean_dec(v___y_3502_);
lean_dec_ref(v___y_3501_);
lean_dec_ref(v_as_3497_);
return v_res_3507_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__6___redArg(lean_object* v_as_3508_, size_t v_i_3509_, size_t v_stop_3510_, lean_object* v_b_3511_, lean_object* v___y_3512_, lean_object* v___y_3513_, lean_object* v___y_3514_){
_start:
{
uint8_t v___x_3516_; 
v___x_3516_ = lean_usize_dec_eq(v_i_3509_, v_stop_3510_);
if (v___x_3516_ == 0)
{
lean_object* v___x_3517_; lean_object* v_fst_3518_; lean_object* v_snd_3519_; lean_object* v_fvarId_3520_; lean_object* v___x_3521_; 
v___x_3517_ = lean_array_uget_borrowed(v_as_3508_, v_i_3509_);
v_fst_3518_ = lean_ctor_get(v___x_3517_, 0);
v_snd_3519_ = lean_ctor_get(v___x_3517_, 1);
v_fvarId_3520_ = lean_ctor_get(v_fst_3518_, 0);
lean_inc(v_snd_3519_);
lean_inc(v_fvarId_3520_);
v___x_3521_ = l_Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment___redArg(v_fvarId_3520_, v_snd_3519_, v___y_3512_, v___y_3513_, v___y_3514_);
if (lean_obj_tag(v___x_3521_) == 0)
{
lean_object* v_a_3522_; size_t v___x_3523_; size_t v___x_3524_; 
v_a_3522_ = lean_ctor_get(v___x_3521_, 0);
lean_inc(v_a_3522_);
lean_dec_ref_known(v___x_3521_, 1);
v___x_3523_ = ((size_t)1ULL);
v___x_3524_ = lean_usize_add(v_i_3509_, v___x_3523_);
v_i_3509_ = v___x_3524_;
v_b_3511_ = v_a_3522_;
goto _start;
}
else
{
return v___x_3521_;
}
}
else
{
lean_object* v___x_3526_; 
v___x_3526_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3526_, 0, v_b_3511_);
return v___x_3526_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__6___redArg___boxed(lean_object* v_as_3527_, lean_object* v_i_3528_, lean_object* v_stop_3529_, lean_object* v_b_3530_, lean_object* v___y_3531_, lean_object* v___y_3532_, lean_object* v___y_3533_, lean_object* v___y_3534_){
_start:
{
size_t v_i_boxed_3535_; size_t v_stop_boxed_3536_; lean_object* v_res_3537_; 
v_i_boxed_3535_ = lean_unbox_usize(v_i_3528_);
lean_dec(v_i_3528_);
v_stop_boxed_3536_ = lean_unbox_usize(v_stop_3529_);
lean_dec(v_stop_3529_);
v_res_3537_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__6___redArg(v_as_3527_, v_i_boxed_3535_, v_stop_boxed_3536_, v_b_3530_, v___y_3531_, v___y_3532_, v___y_3533_);
lean_dec(v___y_3533_);
lean_dec(v___y_3532_);
lean_dec_ref(v___y_3531_);
lean_dec_ref(v_as_3527_);
return v_res_3537_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__2(lean_object* v_as_3540_, size_t v_i_3541_, size_t v_stop_3542_, lean_object* v_b_3543_, lean_object* v___y_3544_, lean_object* v___y_3545_, lean_object* v___y_3546_, lean_object* v___y_3547_, lean_object* v___y_3548_, lean_object* v___y_3549_){
_start:
{
uint8_t v___x_3551_; 
v___x_3551_ = lean_usize_dec_eq(v_i_3541_, v_stop_3542_);
if (v___x_3551_ == 0)
{
lean_object* v___x_3552_; lean_object* v___x_3553_; 
v___x_3552_ = lean_array_uget_borrowed(v_as_3540_, v_i_3541_);
v___x_3553_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_handleFunArg(v___x_3552_, v___y_3544_, v___y_3545_, v___y_3546_, v___y_3547_, v___y_3548_, v___y_3549_);
if (lean_obj_tag(v___x_3553_) == 0)
{
lean_object* v_a_3554_; size_t v___x_3555_; size_t v___x_3556_; 
v_a_3554_ = lean_ctor_get(v___x_3553_, 0);
lean_inc(v_a_3554_);
lean_dec_ref_known(v___x_3553_, 1);
v___x_3555_ = ((size_t)1ULL);
v___x_3556_ = lean_usize_add(v_i_3541_, v___x_3555_);
v_i_3541_ = v___x_3556_;
v_b_3543_ = v_a_3554_;
goto _start;
}
else
{
return v___x_3553_;
}
}
else
{
lean_object* v___x_3558_; 
v___x_3558_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3558_, 0, v_b_3543_);
return v___x_3558_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue(lean_object* v_letVal_3559_, lean_object* v_a_3560_, lean_object* v_a_3561_, lean_object* v_a_3562_, lean_object* v_a_3563_, lean_object* v_a_3564_, lean_object* v_a_3565_){
_start:
{
switch(lean_obj_tag(v_letVal_3559_))
{
case 0:
{
lean_object* v_value_3573_; lean_object* v___x_3575_; uint8_t v_isShared_3576_; uint8_t v_isSharedCheck_3581_; 
v_value_3573_ = lean_ctor_get(v_letVal_3559_, 0);
v_isSharedCheck_3581_ = !lean_is_exclusive(v_letVal_3559_);
if (v_isSharedCheck_3581_ == 0)
{
v___x_3575_ = v_letVal_3559_;
v_isShared_3576_ = v_isSharedCheck_3581_;
goto v_resetjp_3574_;
}
else
{
lean_inc(v_value_3573_);
lean_dec(v_letVal_3559_);
v___x_3575_ = lean_box(0);
v_isShared_3576_ = v_isSharedCheck_3581_;
goto v_resetjp_3574_;
}
v_resetjp_3574_:
{
lean_object* v___x_3577_; lean_object* v___x_3579_; 
v___x_3577_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_ofLCNFLit(v_value_3573_);
lean_dec_ref(v_value_3573_);
if (v_isShared_3576_ == 0)
{
lean_ctor_set(v___x_3575_, 0, v___x_3577_);
v___x_3579_ = v___x_3575_;
goto v_reusejp_3578_;
}
else
{
lean_object* v_reuseFailAlloc_3580_; 
v_reuseFailAlloc_3580_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3580_, 0, v___x_3577_);
v___x_3579_ = v_reuseFailAlloc_3580_;
goto v_reusejp_3578_;
}
v_reusejp_3578_:
{
return v___x_3579_;
}
}
}
case 1:
{
lean_object* v___x_3582_; lean_object* v___x_3583_; 
v___x_3582_ = lean_box(1);
v___x_3583_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3583_, 0, v___x_3582_);
return v___x_3583_;
}
case 2:
{
lean_object* v_idx_3584_; lean_object* v_struct_3585_; lean_object* v___x_3586_; lean_object* v_env_3587_; lean_object* v___x_3588_; 
v_idx_3584_ = lean_ctor_get(v_letVal_3559_, 1);
lean_inc(v_idx_3584_);
v_struct_3585_ = lean_ctor_get(v_letVal_3559_, 2);
lean_inc(v_struct_3585_);
lean_dec_ref_known(v_letVal_3559_, 3);
v___x_3586_ = lean_st_ref_get(v_a_3565_);
v_env_3587_ = lean_ctor_get(v___x_3586_, 0);
lean_inc_ref(v_env_3587_);
lean_dec(v___x_3586_);
v___x_3588_ = l_Lean_Compiler_LCNF_UnreachableBranches_findVarValue___redArg(v_struct_3585_, v_a_3560_, v_a_3561_);
lean_dec(v_struct_3585_);
if (lean_obj_tag(v___x_3588_) == 0)
{
lean_object* v_a_3589_; lean_object* v___x_3591_; uint8_t v_isShared_3592_; uint8_t v_isSharedCheck_3597_; 
v_a_3589_ = lean_ctor_get(v___x_3588_, 0);
v_isSharedCheck_3597_ = !lean_is_exclusive(v___x_3588_);
if (v_isSharedCheck_3597_ == 0)
{
v___x_3591_ = v___x_3588_;
v_isShared_3592_ = v_isSharedCheck_3597_;
goto v_resetjp_3590_;
}
else
{
lean_inc(v_a_3589_);
lean_dec(v___x_3588_);
v___x_3591_ = lean_box(0);
v_isShared_3592_ = v_isSharedCheck_3597_;
goto v_resetjp_3590_;
}
v_resetjp_3590_:
{
lean_object* v___x_3593_; lean_object* v___x_3595_; 
v___x_3593_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_proj(v_env_3587_, v_a_3589_, v_idx_3584_);
lean_dec(v_idx_3584_);
lean_dec(v_a_3589_);
lean_dec_ref(v_env_3587_);
if (v_isShared_3592_ == 0)
{
lean_ctor_set(v___x_3591_, 0, v___x_3593_);
v___x_3595_ = v___x_3591_;
goto v_reusejp_3594_;
}
else
{
lean_object* v_reuseFailAlloc_3596_; 
v_reuseFailAlloc_3596_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3596_, 0, v___x_3593_);
v___x_3595_ = v_reuseFailAlloc_3596_;
goto v_reusejp_3594_;
}
v_reusejp_3594_:
{
return v___x_3595_;
}
}
}
else
{
lean_dec_ref(v_env_3587_);
lean_dec(v_idx_3584_);
return v___x_3588_;
}
}
case 3:
{
lean_object* v_declName_3598_; lean_object* v_args_3599_; lean_object* v___x_3600_; lean_object* v_env_3601_; lean_object* v___x_3602_; lean_object* v_numFields_3604_; lean_object* v_lower_3605_; lean_object* v_upper_3606_; lean_object* v___x_3634_; uint8_t v___x_3702_; 
v_declName_3598_ = lean_ctor_get(v_letVal_3559_, 0);
lean_inc(v_declName_3598_);
v_args_3599_ = lean_ctor_get(v_letVal_3559_, 2);
lean_inc_ref(v_args_3599_);
lean_dec_ref_known(v_letVal_3559_, 3);
v___x_3600_ = lean_st_ref_get(v_a_3565_);
v_env_3601_ = lean_ctor_get(v___x_3600_, 0);
lean_inc_ref(v_env_3601_);
lean_dec(v___x_3600_);
v___x_3602_ = lean_unsigned_to_nat(0u);
v___x_3634_ = lean_array_get_size(v_args_3599_);
v___x_3702_ = lean_nat_dec_lt(v___x_3602_, v___x_3634_);
if (v___x_3702_ == 0)
{
goto v___jp_3635_;
}
else
{
lean_object* v___x_3703_; size_t v___x_3704_; size_t v___x_3705_; lean_object* v___x_3706_; 
v___x_3703_ = lean_box(0);
v___x_3704_ = ((size_t)0ULL);
v___x_3705_ = lean_usize_of_nat(v___x_3634_);
v___x_3706_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__2(v_args_3599_, v___x_3704_, v___x_3705_, v___x_3703_, v_a_3560_, v_a_3561_, v_a_3562_, v_a_3563_, v_a_3564_, v_a_3565_);
if (lean_obj_tag(v___x_3706_) == 0)
{
lean_dec_ref_known(v___x_3706_, 1);
goto v___jp_3635_;
}
else
{
lean_object* v_a_3707_; lean_object* v___x_3709_; uint8_t v_isShared_3710_; uint8_t v_isSharedCheck_3714_; 
lean_dec_ref(v_env_3601_);
lean_dec_ref(v_args_3599_);
lean_dec(v_declName_3598_);
v_a_3707_ = lean_ctor_get(v___x_3706_, 0);
v_isSharedCheck_3714_ = !lean_is_exclusive(v___x_3706_);
if (v_isSharedCheck_3714_ == 0)
{
v___x_3709_ = v___x_3706_;
v_isShared_3710_ = v_isSharedCheck_3714_;
goto v_resetjp_3708_;
}
else
{
lean_inc(v_a_3707_);
lean_dec(v___x_3706_);
v___x_3709_ = lean_box(0);
v_isShared_3710_ = v_isSharedCheck_3714_;
goto v_resetjp_3708_;
}
v_resetjp_3708_:
{
lean_object* v___x_3712_; 
if (v_isShared_3710_ == 0)
{
v___x_3712_ = v___x_3709_;
goto v_reusejp_3711_;
}
else
{
lean_object* v_reuseFailAlloc_3713_; 
v_reuseFailAlloc_3713_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3713_, 0, v_a_3707_);
v___x_3712_ = v_reuseFailAlloc_3713_;
goto v_reusejp_3711_;
}
v_reusejp_3711_:
{
return v___x_3712_;
}
}
}
}
v___jp_3603_:
{
lean_object* v___x_3607_; lean_object* v___x_3608_; lean_object* v___x_3609_; lean_object* v___x_3610_; uint8_t v___x_3611_; 
v___x_3607_ = l_Array_toSubarray___redArg(v_args_3599_, v_lower_3605_, v_upper_3606_);
v___x_3608_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue___closed__0));
v___x_3609_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__0___redArg(v___x_3607_, v___x_3608_);
v___x_3610_ = lean_array_get_size(v___x_3609_);
v___x_3611_ = lean_nat_dec_eq(v_numFields_3604_, v___x_3610_);
lean_dec(v_numFields_3604_);
if (v___x_3611_ == 0)
{
lean_object* v___x_3612_; lean_object* v___x_3613_; 
lean_dec_ref(v___x_3609_);
lean_dec(v_declName_3598_);
v___x_3612_ = lean_box(1);
v___x_3613_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3613_, 0, v___x_3612_);
return v___x_3613_;
}
else
{
size_t v_sz_3614_; size_t v___x_3615_; lean_object* v___x_3616_; 
v_sz_3614_ = lean_array_size(v___x_3609_);
v___x_3615_ = ((size_t)0ULL);
v___x_3616_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__1___redArg(v_sz_3614_, v___x_3615_, v___x_3609_, v_a_3560_, v_a_3561_);
if (lean_obj_tag(v___x_3616_) == 0)
{
lean_object* v_a_3617_; lean_object* v___x_3619_; uint8_t v_isShared_3620_; uint8_t v_isSharedCheck_3625_; 
v_a_3617_ = lean_ctor_get(v___x_3616_, 0);
v_isSharedCheck_3625_ = !lean_is_exclusive(v___x_3616_);
if (v_isSharedCheck_3625_ == 0)
{
v___x_3619_ = v___x_3616_;
v_isShared_3620_ = v_isSharedCheck_3625_;
goto v_resetjp_3618_;
}
else
{
lean_inc(v_a_3617_);
lean_dec(v___x_3616_);
v___x_3619_ = lean_box(0);
v_isShared_3620_ = v_isSharedCheck_3625_;
goto v_resetjp_3618_;
}
v_resetjp_3618_:
{
lean_object* v___x_3621_; lean_object* v___x_3623_; 
v___x_3621_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3621_, 0, v_declName_3598_);
lean_ctor_set(v___x_3621_, 1, v_a_3617_);
if (v_isShared_3620_ == 0)
{
lean_ctor_set(v___x_3619_, 0, v___x_3621_);
v___x_3623_ = v___x_3619_;
goto v_reusejp_3622_;
}
else
{
lean_object* v_reuseFailAlloc_3624_; 
v_reuseFailAlloc_3624_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3624_, 0, v___x_3621_);
v___x_3623_ = v_reuseFailAlloc_3624_;
goto v_reusejp_3622_;
}
v_reusejp_3622_:
{
return v___x_3623_;
}
}
}
else
{
lean_object* v_a_3626_; lean_object* v___x_3628_; uint8_t v_isShared_3629_; uint8_t v_isSharedCheck_3633_; 
lean_dec(v_declName_3598_);
v_a_3626_ = lean_ctor_get(v___x_3616_, 0);
v_isSharedCheck_3633_ = !lean_is_exclusive(v___x_3616_);
if (v_isSharedCheck_3633_ == 0)
{
v___x_3628_ = v___x_3616_;
v_isShared_3629_ = v_isSharedCheck_3633_;
goto v_resetjp_3627_;
}
else
{
lean_inc(v_a_3626_);
lean_dec(v___x_3616_);
v___x_3628_ = lean_box(0);
v_isShared_3629_ = v_isSharedCheck_3633_;
goto v_resetjp_3627_;
}
v_resetjp_3627_:
{
lean_object* v___x_3631_; 
if (v_isShared_3629_ == 0)
{
v___x_3631_ = v___x_3628_;
goto v_reusejp_3630_;
}
else
{
lean_object* v_reuseFailAlloc_3632_; 
v_reuseFailAlloc_3632_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3632_, 0, v_a_3626_);
v___x_3631_ = v_reuseFailAlloc_3632_;
goto v_reusejp_3630_;
}
v_reusejp_3630_:
{
return v___x_3631_;
}
}
}
}
}
v___jp_3635_:
{
lean_object* v___x_3636_; 
v___x_3636_ = l_Lean_Compiler_LCNF_getPhase___redArg(v_a_3562_);
if (lean_obj_tag(v___x_3636_) == 0)
{
lean_object* v_a_3637_; uint8_t v___x_3638_; lean_object* v___x_3639_; 
v_a_3637_ = lean_ctor_get(v___x_3636_, 0);
lean_inc(v_a_3637_);
lean_dec_ref_known(v___x_3636_, 1);
v___x_3638_ = lean_unbox(v_a_3637_);
lean_dec(v_a_3637_);
lean_inc(v_declName_3598_);
v___x_3639_ = l_Lean_Compiler_LCNF_getDeclAt_x3f(v_declName_3598_, v___x_3638_, v_a_3564_, v_a_3565_);
if (lean_obj_tag(v___x_3639_) == 0)
{
lean_object* v_a_3640_; lean_object* v___x_3642_; uint8_t v_isShared_3643_; uint8_t v_isSharedCheck_3685_; 
v_a_3640_ = lean_ctor_get(v___x_3639_, 0);
v_isSharedCheck_3685_ = !lean_is_exclusive(v___x_3639_);
if (v_isSharedCheck_3685_ == 0)
{
v___x_3642_ = v___x_3639_;
v_isShared_3643_ = v_isSharedCheck_3685_;
goto v_resetjp_3641_;
}
else
{
lean_inc(v_a_3640_);
lean_dec(v___x_3639_);
v___x_3642_ = lean_box(0);
v_isShared_3643_ = v_isSharedCheck_3685_;
goto v_resetjp_3641_;
}
v_resetjp_3641_:
{
if (lean_obj_tag(v_a_3640_) == 1)
{
lean_object* v_val_3644_; lean_object* v___x_3645_; uint8_t v___x_3646_; 
lean_dec_ref(v_args_3599_);
v_val_3644_ = lean_ctor_get(v_a_3640_, 0);
lean_inc(v_val_3644_);
lean_dec_ref_known(v_a_3640_, 1);
v___x_3645_ = l_Lean_Compiler_LCNF_Decl_getArity___redArg(v_val_3644_);
lean_dec(v_val_3644_);
v___x_3646_ = lean_nat_dec_eq(v___x_3645_, v___x_3634_);
lean_dec(v___x_3645_);
if (v___x_3646_ == 0)
{
lean_object* v___x_3647_; lean_object* v___x_3649_; 
lean_dec_ref(v_env_3601_);
lean_dec(v_declName_3598_);
v___x_3647_ = lean_box(1);
if (v_isShared_3643_ == 0)
{
lean_ctor_set(v___x_3642_, 0, v___x_3647_);
v___x_3649_ = v___x_3642_;
goto v_reusejp_3648_;
}
else
{
lean_object* v_reuseFailAlloc_3650_; 
v_reuseFailAlloc_3650_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3650_, 0, v___x_3647_);
v___x_3649_ = v_reuseFailAlloc_3650_;
goto v_reusejp_3648_;
}
v_reusejp_3648_:
{
return v___x_3649_;
}
}
else
{
lean_object* v___x_3651_; 
lean_inc(v_declName_3598_);
v___x_3651_ = l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f(v_env_3601_, v_declName_3598_);
lean_dec_ref(v_env_3601_);
if (lean_obj_tag(v___x_3651_) == 0)
{
lean_object* v___x_3652_; 
lean_del_object(v___x_3642_);
v___x_3652_ = l_Lean_Compiler_LCNF_UnreachableBranches_findFunVal_x3f___redArg(v_declName_3598_, v_a_3560_, v_a_3561_);
lean_dec(v_declName_3598_);
if (lean_obj_tag(v___x_3652_) == 0)
{
lean_object* v_a_3653_; lean_object* v___x_3655_; uint8_t v_isShared_3656_; uint8_t v_isSharedCheck_3665_; 
v_a_3653_ = lean_ctor_get(v___x_3652_, 0);
v_isSharedCheck_3665_ = !lean_is_exclusive(v___x_3652_);
if (v_isSharedCheck_3665_ == 0)
{
v___x_3655_ = v___x_3652_;
v_isShared_3656_ = v_isSharedCheck_3665_;
goto v_resetjp_3654_;
}
else
{
lean_inc(v_a_3653_);
lean_dec(v___x_3652_);
v___x_3655_ = lean_box(0);
v_isShared_3656_ = v_isSharedCheck_3665_;
goto v_resetjp_3654_;
}
v_resetjp_3654_:
{
if (lean_obj_tag(v_a_3653_) == 0)
{
lean_object* v___x_3657_; lean_object* v___x_3659_; 
v___x_3657_ = lean_box(1);
if (v_isShared_3656_ == 0)
{
lean_ctor_set(v___x_3655_, 0, v___x_3657_);
v___x_3659_ = v___x_3655_;
goto v_reusejp_3658_;
}
else
{
lean_object* v_reuseFailAlloc_3660_; 
v_reuseFailAlloc_3660_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3660_, 0, v___x_3657_);
v___x_3659_ = v_reuseFailAlloc_3660_;
goto v_reusejp_3658_;
}
v_reusejp_3658_:
{
return v___x_3659_;
}
}
else
{
lean_object* v_val_3661_; lean_object* v___x_3663_; 
v_val_3661_ = lean_ctor_get(v_a_3653_, 0);
lean_inc(v_val_3661_);
lean_dec_ref_known(v_a_3653_, 1);
if (v_isShared_3656_ == 0)
{
lean_ctor_set(v___x_3655_, 0, v_val_3661_);
v___x_3663_ = v___x_3655_;
goto v_reusejp_3662_;
}
else
{
lean_object* v_reuseFailAlloc_3664_; 
v_reuseFailAlloc_3664_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3664_, 0, v_val_3661_);
v___x_3663_ = v_reuseFailAlloc_3664_;
goto v_reusejp_3662_;
}
v_reusejp_3662_:
{
return v___x_3663_;
}
}
}
}
else
{
lean_object* v_a_3666_; lean_object* v___x_3668_; uint8_t v_isShared_3669_; uint8_t v_isSharedCheck_3673_; 
v_a_3666_ = lean_ctor_get(v___x_3652_, 0);
v_isSharedCheck_3673_ = !lean_is_exclusive(v___x_3652_);
if (v_isSharedCheck_3673_ == 0)
{
v___x_3668_ = v___x_3652_;
v_isShared_3669_ = v_isSharedCheck_3673_;
goto v_resetjp_3667_;
}
else
{
lean_inc(v_a_3666_);
lean_dec(v___x_3652_);
v___x_3668_ = lean_box(0);
v_isShared_3669_ = v_isSharedCheck_3673_;
goto v_resetjp_3667_;
}
v_resetjp_3667_:
{
lean_object* v___x_3671_; 
if (v_isShared_3669_ == 0)
{
v___x_3671_ = v___x_3668_;
goto v_reusejp_3670_;
}
else
{
lean_object* v_reuseFailAlloc_3672_; 
v_reuseFailAlloc_3672_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3672_, 0, v_a_3666_);
v___x_3671_ = v_reuseFailAlloc_3672_;
goto v_reusejp_3670_;
}
v_reusejp_3670_:
{
return v___x_3671_;
}
}
}
}
else
{
lean_object* v_val_3674_; lean_object* v___x_3676_; 
lean_dec(v_declName_3598_);
v_val_3674_ = lean_ctor_get(v___x_3651_, 0);
lean_inc(v_val_3674_);
lean_dec_ref_known(v___x_3651_, 1);
if (v_isShared_3643_ == 0)
{
lean_ctor_set(v___x_3642_, 0, v_val_3674_);
v___x_3676_ = v___x_3642_;
goto v_reusejp_3675_;
}
else
{
lean_object* v_reuseFailAlloc_3677_; 
v_reuseFailAlloc_3677_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3677_, 0, v_val_3674_);
v___x_3676_ = v_reuseFailAlloc_3677_;
goto v_reusejp_3675_;
}
v_reusejp_3675_:
{
return v___x_3676_;
}
}
}
}
else
{
uint8_t v___x_3678_; lean_object* v___x_3679_; 
lean_del_object(v___x_3642_);
lean_dec(v_a_3640_);
v___x_3678_ = 0;
v___x_3679_ = l_Lean_Environment_find_x3f(v_env_3601_, v_declName_3598_, v___x_3678_);
lean_dec_ref(v_env_3601_);
if (lean_obj_tag(v___x_3679_) == 1)
{
lean_object* v_val_3680_; 
v_val_3680_ = lean_ctor_get(v___x_3679_, 0);
lean_inc(v_val_3680_);
lean_dec_ref_known(v___x_3679_, 1);
if (lean_obj_tag(v_val_3680_) == 6)
{
lean_object* v_val_3681_; lean_object* v_numParams_3682_; lean_object* v_numFields_3683_; uint8_t v___x_3684_; 
v_val_3681_ = lean_ctor_get(v_val_3680_, 0);
lean_inc_ref(v_val_3681_);
lean_dec_ref_known(v_val_3680_, 1);
v_numParams_3682_ = lean_ctor_get(v_val_3681_, 3);
lean_inc(v_numParams_3682_);
v_numFields_3683_ = lean_ctor_get(v_val_3681_, 4);
lean_inc(v_numFields_3683_);
lean_dec_ref(v_val_3681_);
v___x_3684_ = lean_nat_dec_le(v_numParams_3682_, v___x_3602_);
if (v___x_3684_ == 0)
{
v_numFields_3604_ = v_numFields_3683_;
v_lower_3605_ = v_numParams_3682_;
v_upper_3606_ = v___x_3634_;
goto v___jp_3603_;
}
else
{
lean_dec(v_numParams_3682_);
v_numFields_3604_ = v_numFields_3683_;
v_lower_3605_ = v___x_3602_;
v_upper_3606_ = v___x_3634_;
goto v___jp_3603_;
}
}
else
{
lean_dec(v_val_3680_);
lean_dec_ref(v_args_3599_);
lean_dec(v_declName_3598_);
goto v___jp_3567_;
}
}
else
{
lean_dec(v___x_3679_);
lean_dec_ref(v_args_3599_);
lean_dec(v_declName_3598_);
goto v___jp_3567_;
}
}
}
}
else
{
lean_object* v_a_3686_; lean_object* v___x_3688_; uint8_t v_isShared_3689_; uint8_t v_isSharedCheck_3693_; 
lean_dec_ref(v_env_3601_);
lean_dec_ref(v_args_3599_);
lean_dec(v_declName_3598_);
v_a_3686_ = lean_ctor_get(v___x_3639_, 0);
v_isSharedCheck_3693_ = !lean_is_exclusive(v___x_3639_);
if (v_isSharedCheck_3693_ == 0)
{
v___x_3688_ = v___x_3639_;
v_isShared_3689_ = v_isSharedCheck_3693_;
goto v_resetjp_3687_;
}
else
{
lean_inc(v_a_3686_);
lean_dec(v___x_3639_);
v___x_3688_ = lean_box(0);
v_isShared_3689_ = v_isSharedCheck_3693_;
goto v_resetjp_3687_;
}
v_resetjp_3687_:
{
lean_object* v___x_3691_; 
if (v_isShared_3689_ == 0)
{
v___x_3691_ = v___x_3688_;
goto v_reusejp_3690_;
}
else
{
lean_object* v_reuseFailAlloc_3692_; 
v_reuseFailAlloc_3692_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3692_, 0, v_a_3686_);
v___x_3691_ = v_reuseFailAlloc_3692_;
goto v_reusejp_3690_;
}
v_reusejp_3690_:
{
return v___x_3691_;
}
}
}
}
else
{
lean_object* v_a_3694_; lean_object* v___x_3696_; uint8_t v_isShared_3697_; uint8_t v_isSharedCheck_3701_; 
lean_dec_ref(v_env_3601_);
lean_dec_ref(v_args_3599_);
lean_dec(v_declName_3598_);
v_a_3694_ = lean_ctor_get(v___x_3636_, 0);
v_isSharedCheck_3701_ = !lean_is_exclusive(v___x_3636_);
if (v_isSharedCheck_3701_ == 0)
{
v___x_3696_ = v___x_3636_;
v_isShared_3697_ = v_isSharedCheck_3701_;
goto v_resetjp_3695_;
}
else
{
lean_inc(v_a_3694_);
lean_dec(v___x_3636_);
v___x_3696_ = lean_box(0);
v_isShared_3697_ = v_isSharedCheck_3701_;
goto v_resetjp_3695_;
}
v_resetjp_3695_:
{
lean_object* v___x_3699_; 
if (v_isShared_3697_ == 0)
{
v___x_3699_ = v___x_3696_;
goto v_reusejp_3698_;
}
else
{
lean_object* v_reuseFailAlloc_3700_; 
v_reuseFailAlloc_3700_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3700_, 0, v_a_3694_);
v___x_3699_ = v_reuseFailAlloc_3700_;
goto v_reusejp_3698_;
}
v_reusejp_3698_:
{
return v___x_3699_;
}
}
}
}
}
default: 
{
lean_object* v_args_3715_; lean_object* v___x_3716_; lean_object* v___x_3717_; uint8_t v___x_3718_; 
v_args_3715_ = lean_ctor_get(v_letVal_3559_, 1);
lean_inc_ref(v_args_3715_);
lean_dec_ref_known(v_letVal_3559_, 2);
v___x_3716_ = lean_unsigned_to_nat(0u);
v___x_3717_ = lean_array_get_size(v_args_3715_);
v___x_3718_ = lean_nat_dec_lt(v___x_3716_, v___x_3717_);
if (v___x_3718_ == 0)
{
lean_dec_ref(v_args_3715_);
goto v___jp_3570_;
}
else
{
lean_object* v___x_3719_; size_t v___x_3720_; size_t v___x_3721_; lean_object* v___x_3722_; 
v___x_3719_ = lean_box(0);
v___x_3720_ = ((size_t)0ULL);
v___x_3721_ = lean_usize_of_nat(v___x_3717_);
v___x_3722_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__2(v_args_3715_, v___x_3720_, v___x_3721_, v___x_3719_, v_a_3560_, v_a_3561_, v_a_3562_, v_a_3563_, v_a_3564_, v_a_3565_);
lean_dec_ref(v_args_3715_);
if (lean_obj_tag(v___x_3722_) == 0)
{
lean_dec_ref_known(v___x_3722_, 1);
goto v___jp_3570_;
}
else
{
lean_object* v_a_3723_; lean_object* v___x_3725_; uint8_t v_isShared_3726_; uint8_t v_isSharedCheck_3730_; 
v_a_3723_ = lean_ctor_get(v___x_3722_, 0);
v_isSharedCheck_3730_ = !lean_is_exclusive(v___x_3722_);
if (v_isSharedCheck_3730_ == 0)
{
v___x_3725_ = v___x_3722_;
v_isShared_3726_ = v_isSharedCheck_3730_;
goto v_resetjp_3724_;
}
else
{
lean_inc(v_a_3723_);
lean_dec(v___x_3722_);
v___x_3725_ = lean_box(0);
v_isShared_3726_ = v_isSharedCheck_3730_;
goto v_resetjp_3724_;
}
v_resetjp_3724_:
{
lean_object* v___x_3728_; 
if (v_isShared_3726_ == 0)
{
v___x_3728_ = v___x_3725_;
goto v_reusejp_3727_;
}
else
{
lean_object* v_reuseFailAlloc_3729_; 
v_reuseFailAlloc_3729_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3729_, 0, v_a_3723_);
v___x_3728_ = v_reuseFailAlloc_3729_;
goto v_reusejp_3727_;
}
v_reusejp_3727_:
{
return v___x_3728_;
}
}
}
}
}
}
v___jp_3567_:
{
lean_object* v___x_3568_; lean_object* v___x_3569_; 
v___x_3568_ = lean_box(1);
v___x_3569_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3569_, 0, v___x_3568_);
return v___x_3569_;
}
v___jp_3570_:
{
lean_object* v___x_3571_; lean_object* v___x_3572_; 
v___x_3571_ = lean_box(1);
v___x_3572_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3572_, 0, v___x_3571_);
return v___x_3572_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpFunCall(lean_object* v_funDecl_3731_, lean_object* v_args_3732_, lean_object* v_a_3733_, lean_object* v_a_3734_, lean_object* v_a_3735_, lean_object* v_a_3736_, lean_object* v_a_3737_, lean_object* v_a_3738_){
_start:
{
lean_object* v_params_3740_; lean_object* v_value_3741_; lean_object* v___x_3742_; 
v_params_3740_ = lean_ctor_get(v_funDecl_3731_, 2);
lean_inc_ref(v_params_3740_);
v_value_3741_ = lean_ctor_get(v_funDecl_3731_, 4);
lean_inc_ref(v_value_3741_);
lean_dec_ref(v_funDecl_3731_);
v___x_3742_ = l_Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment(v_params_3740_, v_args_3732_, v_a_3733_, v_a_3734_, v_a_3735_, v_a_3736_, v_a_3737_, v_a_3738_);
if (lean_obj_tag(v___x_3742_) == 0)
{
lean_object* v_a_3743_; lean_object* v___x_3745_; uint8_t v_isShared_3746_; uint8_t v_isSharedCheck_3754_; 
v_a_3743_ = lean_ctor_get(v___x_3742_, 0);
v_isSharedCheck_3754_ = !lean_is_exclusive(v___x_3742_);
if (v_isSharedCheck_3754_ == 0)
{
v___x_3745_ = v___x_3742_;
v_isShared_3746_ = v_isSharedCheck_3754_;
goto v_resetjp_3744_;
}
else
{
lean_inc(v_a_3743_);
lean_dec(v___x_3742_);
v___x_3745_ = lean_box(0);
v_isShared_3746_ = v_isSharedCheck_3754_;
goto v_resetjp_3744_;
}
v_resetjp_3744_:
{
uint8_t v___x_3747_; 
v___x_3747_ = lean_unbox(v_a_3743_);
lean_dec(v_a_3743_);
if (v___x_3747_ == 0)
{
lean_object* v___x_3748_; lean_object* v___x_3750_; 
lean_dec_ref(v_value_3741_);
v___x_3748_ = lean_box(0);
if (v_isShared_3746_ == 0)
{
lean_ctor_set(v___x_3745_, 0, v___x_3748_);
v___x_3750_ = v___x_3745_;
goto v_reusejp_3749_;
}
else
{
lean_object* v_reuseFailAlloc_3751_; 
v_reuseFailAlloc_3751_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3751_, 0, v___x_3748_);
v___x_3750_ = v_reuseFailAlloc_3751_;
goto v_reusejp_3749_;
}
v_reusejp_3749_:
{
return v___x_3750_;
}
}
else
{
lean_object* v___x_3752_; 
lean_del_object(v___x_3745_);
lean_inc_ref(v_value_3741_);
v___x_3752_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams(v_value_3741_, v_a_3733_, v_a_3734_, v_a_3735_, v_a_3736_, v_a_3737_, v_a_3738_);
if (lean_obj_tag(v___x_3752_) == 0)
{
lean_object* v___x_3753_; 
lean_dec_ref_known(v___x_3752_, 1);
v___x_3753_ = l_Lean_Compiler_LCNF_UnreachableBranches_interpCode(v_value_3741_, v_a_3733_, v_a_3734_, v_a_3735_, v_a_3736_, v_a_3737_, v_a_3738_);
return v___x_3753_;
}
else
{
lean_dec_ref(v_value_3741_);
return v___x_3752_;
}
}
}
}
else
{
lean_object* v_a_3755_; lean_object* v___x_3757_; uint8_t v_isShared_3758_; uint8_t v_isSharedCheck_3762_; 
lean_dec_ref(v_value_3741_);
v_a_3755_ = lean_ctor_get(v___x_3742_, 0);
v_isSharedCheck_3762_ = !lean_is_exclusive(v___x_3742_);
if (v_isSharedCheck_3762_ == 0)
{
v___x_3757_ = v___x_3742_;
v_isShared_3758_ = v_isSharedCheck_3762_;
goto v_resetjp_3756_;
}
else
{
lean_inc(v_a_3755_);
lean_dec(v___x_3742_);
v___x_3757_ = lean_box(0);
v_isShared_3758_ = v_isSharedCheck_3762_;
goto v_resetjp_3756_;
}
v_resetjp_3756_:
{
lean_object* v___x_3760_; 
if (v_isShared_3758_ == 0)
{
v___x_3760_ = v___x_3757_;
goto v_reusejp_3759_;
}
else
{
lean_object* v_reuseFailAlloc_3761_; 
v_reuseFailAlloc_3761_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3761_, 0, v_a_3755_);
v___x_3760_ = v_reuseFailAlloc_3761_;
goto v_reusejp_3759_;
}
v_reusejp_3759_:
{
return v___x_3760_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__8(lean_object* v_a_3763_, lean_object* v_as_3764_, size_t v_sz_3765_, size_t v_i_3766_, lean_object* v_b_3767_, lean_object* v___y_3768_, lean_object* v___y_3769_, lean_object* v___y_3770_, lean_object* v___y_3771_, lean_object* v___y_3772_, lean_object* v___y_3773_){
_start:
{
lean_object* v_a_3776_; uint8_t v___x_3780_; 
v___x_3780_ = lean_usize_dec_lt(v_i_3766_, v_sz_3765_);
if (v___x_3780_ == 0)
{
lean_object* v___x_3781_; 
v___x_3781_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3781_, 0, v_b_3767_);
return v___x_3781_;
}
else
{
lean_object* v___x_3782_; lean_object* v_a_3783_; 
v___x_3782_ = lean_box(0);
v_a_3783_ = lean_array_uget_borrowed(v_as_3764_, v_i_3766_);
if (lean_obj_tag(v_a_3783_) == 0)
{
lean_object* v_ctorName_3784_; lean_object* v_params_3785_; lean_object* v_code_3786_; lean_object* v___y_3788_; lean_object* v___y_3789_; lean_object* v___y_3790_; lean_object* v___y_3791_; lean_object* v___y_3792_; lean_object* v___y_3793_; lean_object* v___x_3795_; 
v_ctorName_3784_ = lean_ctor_get(v_a_3783_, 0);
v_params_3785_ = lean_ctor_get(v_a_3783_, 1);
v_code_3786_ = lean_ctor_get(v_a_3783_, 2);
v___x_3795_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_getCtorArgs(v_a_3763_, v_ctorName_3784_);
if (lean_obj_tag(v___x_3795_) == 1)
{
lean_object* v_val_3796_; lean_object* v___x_3797_; lean_object* v___x_3798_; lean_object* v___x_3799_; uint8_t v___x_3800_; 
v_val_3796_ = lean_ctor_get(v___x_3795_, 0);
lean_inc(v_val_3796_);
lean_dec_ref_known(v___x_3795_, 1);
v___x_3797_ = l_Array_zip___redArg(v_params_3785_, v_val_3796_);
lean_dec(v_val_3796_);
v___x_3798_ = lean_unsigned_to_nat(0u);
v___x_3799_ = lean_array_get_size(v___x_3797_);
v___x_3800_ = lean_nat_dec_lt(v___x_3798_, v___x_3799_);
if (v___x_3800_ == 0)
{
lean_dec_ref(v___x_3797_);
v___y_3788_ = v___y_3768_;
v___y_3789_ = v___y_3769_;
v___y_3790_ = v___y_3770_;
v___y_3791_ = v___y_3771_;
v___y_3792_ = v___y_3772_;
v___y_3793_ = v___y_3773_;
goto v___jp_3787_;
}
else
{
size_t v___x_3801_; size_t v___x_3802_; lean_object* v___x_3803_; 
v___x_3801_ = ((size_t)0ULL);
v___x_3802_ = lean_usize_of_nat(v___x_3799_);
v___x_3803_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__6___redArg(v___x_3797_, v___x_3801_, v___x_3802_, v___x_3782_, v___y_3768_, v___y_3769_, v___y_3773_);
lean_dec_ref(v___x_3797_);
if (lean_obj_tag(v___x_3803_) == 0)
{
lean_dec_ref_known(v___x_3803_, 1);
v___y_3788_ = v___y_3768_;
v___y_3789_ = v___y_3769_;
v___y_3790_ = v___y_3770_;
v___y_3791_ = v___y_3771_;
v___y_3792_ = v___y_3772_;
v___y_3793_ = v___y_3773_;
goto v___jp_3787_;
}
else
{
return v___x_3803_;
}
}
}
else
{
lean_object* v___x_3804_; lean_object* v___x_3805_; uint8_t v___x_3806_; 
lean_dec(v___x_3795_);
v___x_3804_ = lean_unsigned_to_nat(0u);
v___x_3805_ = lean_array_get_size(v_params_3785_);
v___x_3806_ = lean_nat_dec_lt(v___x_3804_, v___x_3805_);
if (v___x_3806_ == 0)
{
v___y_3788_ = v___y_3768_;
v___y_3789_ = v___y_3769_;
v___y_3790_ = v___y_3770_;
v___y_3791_ = v___y_3771_;
v___y_3792_ = v___y_3772_;
v___y_3793_ = v___y_3773_;
goto v___jp_3787_;
}
else
{
size_t v___x_3807_; size_t v___x_3808_; lean_object* v___x_3809_; 
v___x_3807_ = ((size_t)0ULL);
v___x_3808_ = lean_usize_of_nat(v___x_3805_);
v___x_3809_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__7___redArg(v_params_3785_, v___x_3807_, v___x_3808_, v___x_3782_, v___y_3768_, v___y_3769_, v___y_3773_);
if (lean_obj_tag(v___x_3809_) == 0)
{
lean_dec_ref_known(v___x_3809_, 1);
v___y_3788_ = v___y_3768_;
v___y_3789_ = v___y_3769_;
v___y_3790_ = v___y_3770_;
v___y_3791_ = v___y_3771_;
v___y_3792_ = v___y_3772_;
v___y_3793_ = v___y_3773_;
goto v___jp_3787_;
}
else
{
return v___x_3809_;
}
}
}
v___jp_3787_:
{
lean_object* v___x_3794_; 
lean_inc_ref(v_code_3786_);
v___x_3794_ = l_Lean_Compiler_LCNF_UnreachableBranches_interpCode(v_code_3786_, v___y_3788_, v___y_3789_, v___y_3790_, v___y_3791_, v___y_3792_, v___y_3793_);
if (lean_obj_tag(v___x_3794_) == 0)
{
lean_dec_ref_known(v___x_3794_, 1);
v_a_3776_ = v___x_3782_;
goto v___jp_3775_;
}
else
{
return v___x_3794_;
}
}
}
else
{
lean_object* v_code_3810_; lean_object* v___x_3811_; 
v_code_3810_ = lean_ctor_get(v_a_3783_, 0);
lean_inc_ref(v_code_3810_);
v___x_3811_ = l_Lean_Compiler_LCNF_UnreachableBranches_interpCode(v_code_3810_, v___y_3768_, v___y_3769_, v___y_3770_, v___y_3771_, v___y_3772_, v___y_3773_);
if (lean_obj_tag(v___x_3811_) == 0)
{
lean_dec_ref_known(v___x_3811_, 1);
v_a_3776_ = v___x_3782_;
goto v___jp_3775_;
}
else
{
return v___x_3811_;
}
}
}
v___jp_3775_:
{
size_t v___x_3777_; size_t v___x_3778_; 
v___x_3777_ = ((size_t)1ULL);
v___x_3778_ = lean_usize_add(v_i_3766_, v___x_3777_);
v_i_3766_ = v___x_3778_;
v_b_3767_ = v_a_3776_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_interpCode(lean_object* v_x_3812_, lean_object* v_a_3813_, lean_object* v_a_3814_, lean_object* v_a_3815_, lean_object* v_a_3816_, lean_object* v_a_3817_, lean_object* v_a_3818_){
_start:
{
lean_object* v_decl_3821_; lean_object* v_k_3822_; lean_object* v___y_3823_; lean_object* v___y_3824_; lean_object* v___y_3825_; lean_object* v___y_3826_; lean_object* v___y_3827_; lean_object* v___y_3828_; 
switch(lean_obj_tag(v_x_3812_))
{
case 0:
{
lean_object* v_decl_3832_; lean_object* v_k_3833_; lean_object* v_fvarId_3834_; lean_object* v_value_3835_; lean_object* v___x_3836_; 
v_decl_3832_ = lean_ctor_get(v_x_3812_, 0);
lean_inc_ref(v_decl_3832_);
v_k_3833_ = lean_ctor_get(v_x_3812_, 1);
lean_inc_ref(v_k_3833_);
lean_dec_ref_known(v_x_3812_, 2);
v_fvarId_3834_ = lean_ctor_get(v_decl_3832_, 0);
lean_inc(v_fvarId_3834_);
v_value_3835_ = lean_ctor_get(v_decl_3832_, 3);
lean_inc_n(v_value_3835_, 2);
lean_dec_ref(v_decl_3832_);
v___x_3836_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue(v_value_3835_, v_a_3813_, v_a_3814_, v_a_3815_, v_a_3816_, v_a_3817_, v_a_3818_);
if (lean_obj_tag(v___x_3836_) == 0)
{
lean_object* v_a_3837_; lean_object* v___x_3838_; 
v_a_3837_ = lean_ctor_get(v___x_3836_, 0);
lean_inc(v_a_3837_);
lean_dec_ref_known(v___x_3836_, 1);
v___x_3838_ = l_Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment___redArg(v_fvarId_3834_, v_a_3837_, v_a_3813_, v_a_3814_, v_a_3818_);
if (lean_obj_tag(v___x_3838_) == 0)
{
lean_dec_ref_known(v___x_3838_, 1);
if (lean_obj_tag(v_value_3835_) == 4)
{
lean_object* v_fvarId_3839_; lean_object* v_args_3840_; uint8_t v___x_3841_; lean_object* v___x_3842_; 
v_fvarId_3839_ = lean_ctor_get(v_value_3835_, 0);
lean_inc(v_fvarId_3839_);
v_args_3840_ = lean_ctor_get(v_value_3835_, 1);
lean_inc_ref(v_args_3840_);
lean_dec_ref_known(v_value_3835_, 2);
v___x_3841_ = 0;
v___x_3842_ = l_Lean_Compiler_LCNF_findFunDecl_x3f___redArg(v___x_3841_, v_fvarId_3839_, v_a_3816_);
lean_dec(v_fvarId_3839_);
if (lean_obj_tag(v___x_3842_) == 0)
{
lean_object* v_a_3843_; 
v_a_3843_ = lean_ctor_get(v___x_3842_, 0);
lean_inc(v_a_3843_);
lean_dec_ref_known(v___x_3842_, 1);
if (lean_obj_tag(v_a_3843_) == 1)
{
lean_object* v_val_3844_; lean_object* v___x_3845_; 
v_val_3844_ = lean_ctor_get(v_a_3843_, 0);
lean_inc(v_val_3844_);
lean_dec_ref_known(v_a_3843_, 1);
v___x_3845_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpFunCall(v_val_3844_, v_args_3840_, v_a_3813_, v_a_3814_, v_a_3815_, v_a_3816_, v_a_3817_, v_a_3818_);
if (lean_obj_tag(v___x_3845_) == 0)
{
lean_dec_ref_known(v___x_3845_, 1);
v_x_3812_ = v_k_3833_;
goto _start;
}
else
{
lean_dec_ref(v_k_3833_);
return v___x_3845_;
}
}
else
{
lean_dec(v_a_3843_);
lean_dec_ref(v_args_3840_);
v_x_3812_ = v_k_3833_;
goto _start;
}
}
else
{
lean_object* v_a_3848_; lean_object* v___x_3850_; uint8_t v_isShared_3851_; uint8_t v_isSharedCheck_3855_; 
lean_dec_ref(v_args_3840_);
lean_dec_ref(v_k_3833_);
v_a_3848_ = lean_ctor_get(v___x_3842_, 0);
v_isSharedCheck_3855_ = !lean_is_exclusive(v___x_3842_);
if (v_isSharedCheck_3855_ == 0)
{
v___x_3850_ = v___x_3842_;
v_isShared_3851_ = v_isSharedCheck_3855_;
goto v_resetjp_3849_;
}
else
{
lean_inc(v_a_3848_);
lean_dec(v___x_3842_);
v___x_3850_ = lean_box(0);
v_isShared_3851_ = v_isSharedCheck_3855_;
goto v_resetjp_3849_;
}
v_resetjp_3849_:
{
lean_object* v___x_3853_; 
if (v_isShared_3851_ == 0)
{
v___x_3853_ = v___x_3850_;
goto v_reusejp_3852_;
}
else
{
lean_object* v_reuseFailAlloc_3854_; 
v_reuseFailAlloc_3854_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3854_, 0, v_a_3848_);
v___x_3853_ = v_reuseFailAlloc_3854_;
goto v_reusejp_3852_;
}
v_reusejp_3852_:
{
return v___x_3853_;
}
}
}
}
else
{
lean_dec(v_value_3835_);
v_x_3812_ = v_k_3833_;
goto _start;
}
}
else
{
lean_dec(v_value_3835_);
lean_dec_ref(v_k_3833_);
return v___x_3838_;
}
}
else
{
lean_object* v_a_3857_; lean_object* v___x_3859_; uint8_t v_isShared_3860_; uint8_t v_isSharedCheck_3864_; 
lean_dec(v_value_3835_);
lean_dec(v_fvarId_3834_);
lean_dec_ref(v_k_3833_);
v_a_3857_ = lean_ctor_get(v___x_3836_, 0);
v_isSharedCheck_3864_ = !lean_is_exclusive(v___x_3836_);
if (v_isSharedCheck_3864_ == 0)
{
v___x_3859_ = v___x_3836_;
v_isShared_3860_ = v_isSharedCheck_3864_;
goto v_resetjp_3858_;
}
else
{
lean_inc(v_a_3857_);
lean_dec(v___x_3836_);
v___x_3859_ = lean_box(0);
v_isShared_3860_ = v_isSharedCheck_3864_;
goto v_resetjp_3858_;
}
v_resetjp_3858_:
{
lean_object* v___x_3862_; 
if (v_isShared_3860_ == 0)
{
v___x_3862_ = v___x_3859_;
goto v_reusejp_3861_;
}
else
{
lean_object* v_reuseFailAlloc_3863_; 
v_reuseFailAlloc_3863_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3863_, 0, v_a_3857_);
v___x_3862_ = v_reuseFailAlloc_3863_;
goto v_reusejp_3861_;
}
v_reusejp_3861_:
{
return v___x_3862_;
}
}
}
}
case 3:
{
lean_object* v_fvarId_3865_; lean_object* v_args_3866_; uint8_t v___x_3867_; lean_object* v___x_3868_; 
v_fvarId_3865_ = lean_ctor_get(v_x_3812_, 0);
lean_inc(v_fvarId_3865_);
v_args_3866_ = lean_ctor_get(v_x_3812_, 1);
lean_inc_ref(v_args_3866_);
lean_dec_ref_known(v_x_3812_, 2);
v___x_3867_ = 0;
v___x_3868_ = l_Lean_Compiler_LCNF_getFunDecl(v___x_3867_, v_fvarId_3865_, v_a_3815_, v_a_3816_, v_a_3817_, v_a_3818_);
if (lean_obj_tag(v___x_3868_) == 0)
{
lean_object* v_a_3869_; lean_object* v___x_3870_; lean_object* v___x_3871_; uint8_t v___x_3872_; 
v_a_3869_ = lean_ctor_get(v___x_3868_, 0);
lean_inc(v_a_3869_);
lean_dec_ref_known(v___x_3868_, 1);
v___x_3870_ = lean_unsigned_to_nat(0u);
v___x_3871_ = lean_array_get_size(v_args_3866_);
v___x_3872_ = lean_nat_dec_lt(v___x_3870_, v___x_3871_);
if (v___x_3872_ == 0)
{
lean_object* v___x_3873_; 
v___x_3873_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpFunCall(v_a_3869_, v_args_3866_, v_a_3813_, v_a_3814_, v_a_3815_, v_a_3816_, v_a_3817_, v_a_3818_);
return v___x_3873_;
}
else
{
lean_object* v___x_3874_; size_t v___x_3875_; size_t v___x_3876_; lean_object* v___x_3877_; 
v___x_3874_ = lean_box(0);
v___x_3875_ = ((size_t)0ULL);
v___x_3876_ = lean_usize_of_nat(v___x_3871_);
v___x_3877_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__2(v_args_3866_, v___x_3875_, v___x_3876_, v___x_3874_, v_a_3813_, v_a_3814_, v_a_3815_, v_a_3816_, v_a_3817_, v_a_3818_);
if (lean_obj_tag(v___x_3877_) == 0)
{
lean_object* v___x_3878_; 
lean_dec_ref_known(v___x_3877_, 1);
v___x_3878_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpFunCall(v_a_3869_, v_args_3866_, v_a_3813_, v_a_3814_, v_a_3815_, v_a_3816_, v_a_3817_, v_a_3818_);
return v___x_3878_;
}
else
{
lean_dec(v_a_3869_);
lean_dec_ref(v_args_3866_);
return v___x_3877_;
}
}
}
else
{
lean_object* v_a_3879_; lean_object* v___x_3881_; uint8_t v_isShared_3882_; uint8_t v_isSharedCheck_3886_; 
lean_dec_ref(v_args_3866_);
v_a_3879_ = lean_ctor_get(v___x_3868_, 0);
v_isSharedCheck_3886_ = !lean_is_exclusive(v___x_3868_);
if (v_isSharedCheck_3886_ == 0)
{
v___x_3881_ = v___x_3868_;
v_isShared_3882_ = v_isSharedCheck_3886_;
goto v_resetjp_3880_;
}
else
{
lean_inc(v_a_3879_);
lean_dec(v___x_3868_);
v___x_3881_ = lean_box(0);
v_isShared_3882_ = v_isSharedCheck_3886_;
goto v_resetjp_3880_;
}
v_resetjp_3880_:
{
lean_object* v___x_3884_; 
if (v_isShared_3882_ == 0)
{
v___x_3884_ = v___x_3881_;
goto v_reusejp_3883_;
}
else
{
lean_object* v_reuseFailAlloc_3885_; 
v_reuseFailAlloc_3885_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3885_, 0, v_a_3879_);
v___x_3884_ = v_reuseFailAlloc_3885_;
goto v_reusejp_3883_;
}
v_reusejp_3883_:
{
return v___x_3884_;
}
}
}
}
case 4:
{
lean_object* v_cases_3887_; lean_object* v_discr_3888_; lean_object* v_alts_3889_; lean_object* v___x_3890_; 
v_cases_3887_ = lean_ctor_get(v_x_3812_, 0);
lean_inc_ref(v_cases_3887_);
lean_dec_ref_known(v_x_3812_, 1);
v_discr_3888_ = lean_ctor_get(v_cases_3887_, 2);
lean_inc(v_discr_3888_);
v_alts_3889_ = lean_ctor_get(v_cases_3887_, 3);
lean_inc_ref(v_alts_3889_);
lean_dec_ref(v_cases_3887_);
v___x_3890_ = l_Lean_Compiler_LCNF_UnreachableBranches_findVarValue___redArg(v_discr_3888_, v_a_3813_, v_a_3814_);
lean_dec(v_discr_3888_);
if (lean_obj_tag(v___x_3890_) == 0)
{
lean_object* v_a_3891_; lean_object* v___x_3892_; size_t v_sz_3893_; size_t v___x_3894_; lean_object* v___x_3895_; 
v_a_3891_ = lean_ctor_get(v___x_3890_, 0);
lean_inc(v_a_3891_);
lean_dec_ref_known(v___x_3890_, 1);
v___x_3892_ = lean_box(0);
v_sz_3893_ = lean_array_size(v_alts_3889_);
v___x_3894_ = ((size_t)0ULL);
v___x_3895_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__8(v_a_3891_, v_alts_3889_, v_sz_3893_, v___x_3894_, v___x_3892_, v_a_3813_, v_a_3814_, v_a_3815_, v_a_3816_, v_a_3817_, v_a_3818_);
lean_dec_ref(v_alts_3889_);
lean_dec(v_a_3891_);
if (lean_obj_tag(v___x_3895_) == 0)
{
lean_object* v___x_3897_; uint8_t v_isShared_3898_; uint8_t v_isSharedCheck_3902_; 
v_isSharedCheck_3902_ = !lean_is_exclusive(v___x_3895_);
if (v_isSharedCheck_3902_ == 0)
{
lean_object* v_unused_3903_; 
v_unused_3903_ = lean_ctor_get(v___x_3895_, 0);
lean_dec(v_unused_3903_);
v___x_3897_ = v___x_3895_;
v_isShared_3898_ = v_isSharedCheck_3902_;
goto v_resetjp_3896_;
}
else
{
lean_dec(v___x_3895_);
v___x_3897_ = lean_box(0);
v_isShared_3898_ = v_isSharedCheck_3902_;
goto v_resetjp_3896_;
}
v_resetjp_3896_:
{
lean_object* v___x_3900_; 
if (v_isShared_3898_ == 0)
{
lean_ctor_set(v___x_3897_, 0, v___x_3892_);
v___x_3900_ = v___x_3897_;
goto v_reusejp_3899_;
}
else
{
lean_object* v_reuseFailAlloc_3901_; 
v_reuseFailAlloc_3901_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3901_, 0, v___x_3892_);
v___x_3900_ = v_reuseFailAlloc_3901_;
goto v_reusejp_3899_;
}
v_reusejp_3899_:
{
return v___x_3900_;
}
}
}
else
{
return v___x_3895_;
}
}
else
{
lean_object* v_a_3904_; lean_object* v___x_3906_; uint8_t v_isShared_3907_; uint8_t v_isSharedCheck_3911_; 
lean_dec_ref(v_alts_3889_);
v_a_3904_ = lean_ctor_get(v___x_3890_, 0);
v_isSharedCheck_3911_ = !lean_is_exclusive(v___x_3890_);
if (v_isSharedCheck_3911_ == 0)
{
v___x_3906_ = v___x_3890_;
v_isShared_3907_ = v_isSharedCheck_3911_;
goto v_resetjp_3905_;
}
else
{
lean_inc(v_a_3904_);
lean_dec(v___x_3890_);
v___x_3906_ = lean_box(0);
v_isShared_3907_ = v_isSharedCheck_3911_;
goto v_resetjp_3905_;
}
v_resetjp_3905_:
{
lean_object* v___x_3909_; 
if (v_isShared_3907_ == 0)
{
v___x_3909_ = v___x_3906_;
goto v_reusejp_3908_;
}
else
{
lean_object* v_reuseFailAlloc_3910_; 
v_reuseFailAlloc_3910_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3910_, 0, v_a_3904_);
v___x_3909_ = v_reuseFailAlloc_3910_;
goto v_reusejp_3908_;
}
v_reusejp_3908_:
{
return v___x_3909_;
}
}
}
}
case 5:
{
lean_object* v_fvarId_3912_; lean_object* v___x_3913_; 
v_fvarId_3912_ = lean_ctor_get(v_x_3812_, 0);
lean_inc(v_fvarId_3912_);
lean_dec_ref_known(v_x_3812_, 1);
v___x_3913_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_handleFunVar(v_fvarId_3912_, v_a_3813_, v_a_3814_, v_a_3815_, v_a_3816_, v_a_3817_, v_a_3818_);
if (lean_obj_tag(v___x_3913_) == 0)
{
lean_object* v___x_3914_; 
lean_dec_ref_known(v___x_3913_, 1);
v___x_3914_ = l_Lean_Compiler_LCNF_UnreachableBranches_findVarValue___redArg(v_fvarId_3912_, v_a_3813_, v_a_3814_);
lean_dec(v_fvarId_3912_);
if (lean_obj_tag(v___x_3914_) == 0)
{
lean_object* v_a_3915_; lean_object* v___x_3916_; 
v_a_3915_ = lean_ctor_get(v___x_3914_, 0);
lean_inc(v_a_3915_);
lean_dec_ref_known(v___x_3914_, 1);
v___x_3916_ = l_Lean_Compiler_LCNF_UnreachableBranches_updateCurrFnSummary___redArg(v_a_3915_, v_a_3813_, v_a_3814_, v_a_3818_);
return v___x_3916_;
}
else
{
lean_object* v_a_3917_; lean_object* v___x_3919_; uint8_t v_isShared_3920_; uint8_t v_isSharedCheck_3924_; 
v_a_3917_ = lean_ctor_get(v___x_3914_, 0);
v_isSharedCheck_3924_ = !lean_is_exclusive(v___x_3914_);
if (v_isSharedCheck_3924_ == 0)
{
v___x_3919_ = v___x_3914_;
v_isShared_3920_ = v_isSharedCheck_3924_;
goto v_resetjp_3918_;
}
else
{
lean_inc(v_a_3917_);
lean_dec(v___x_3914_);
v___x_3919_ = lean_box(0);
v_isShared_3920_ = v_isSharedCheck_3924_;
goto v_resetjp_3918_;
}
v_resetjp_3918_:
{
lean_object* v___x_3922_; 
if (v_isShared_3920_ == 0)
{
v___x_3922_ = v___x_3919_;
goto v_reusejp_3921_;
}
else
{
lean_object* v_reuseFailAlloc_3923_; 
v_reuseFailAlloc_3923_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3923_, 0, v_a_3917_);
v___x_3922_ = v_reuseFailAlloc_3923_;
goto v_reusejp_3921_;
}
v_reusejp_3921_:
{
return v___x_3922_;
}
}
}
}
else
{
lean_dec(v_fvarId_3912_);
return v___x_3913_;
}
}
case 6:
{
lean_object* v___x_3926_; uint8_t v_isShared_3927_; uint8_t v_isSharedCheck_3932_; 
v_isSharedCheck_3932_ = !lean_is_exclusive(v_x_3812_);
if (v_isSharedCheck_3932_ == 0)
{
lean_object* v_unused_3933_; 
v_unused_3933_ = lean_ctor_get(v_x_3812_, 0);
lean_dec(v_unused_3933_);
v___x_3926_ = v_x_3812_;
v_isShared_3927_ = v_isSharedCheck_3932_;
goto v_resetjp_3925_;
}
else
{
lean_dec(v_x_3812_);
v___x_3926_ = lean_box(0);
v_isShared_3927_ = v_isSharedCheck_3932_;
goto v_resetjp_3925_;
}
v_resetjp_3925_:
{
lean_object* v___x_3928_; lean_object* v___x_3930_; 
v___x_3928_ = lean_box(0);
if (v_isShared_3927_ == 0)
{
lean_ctor_set_tag(v___x_3926_, 0);
lean_ctor_set(v___x_3926_, 0, v___x_3928_);
v___x_3930_ = v___x_3926_;
goto v_reusejp_3929_;
}
else
{
lean_object* v_reuseFailAlloc_3931_; 
v_reuseFailAlloc_3931_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3931_, 0, v___x_3928_);
v___x_3930_ = v_reuseFailAlloc_3931_;
goto v_reusejp_3929_;
}
v_reusejp_3929_:
{
return v___x_3930_;
}
}
}
default: 
{
lean_object* v_decl_3934_; lean_object* v_k_3935_; 
v_decl_3934_ = lean_ctor_get(v_x_3812_, 0);
lean_inc_ref(v_decl_3934_);
v_k_3935_ = lean_ctor_get(v_x_3812_, 1);
lean_inc_ref(v_k_3935_);
lean_dec_ref(v_x_3812_);
v_decl_3821_ = v_decl_3934_;
v_k_3822_ = v_k_3935_;
v___y_3823_ = v_a_3813_;
v___y_3824_ = v_a_3814_;
v___y_3825_ = v_a_3815_;
v___y_3826_ = v_a_3816_;
v___y_3827_ = v_a_3817_;
v___y_3828_ = v_a_3818_;
goto v___jp_3820_;
}
}
v___jp_3820_:
{
lean_object* v_value_3829_; lean_object* v___x_3830_; 
v_value_3829_ = lean_ctor_get(v_decl_3821_, 4);
lean_inc_ref(v_value_3829_);
lean_dec_ref(v_decl_3821_);
v___x_3830_ = l_Lean_Compiler_LCNF_UnreachableBranches_interpCode(v_value_3829_, v___y_3823_, v___y_3824_, v___y_3825_, v___y_3826_, v___y_3827_, v___y_3828_);
if (lean_obj_tag(v___x_3830_) == 0)
{
lean_dec_ref_known(v___x_3830_, 1);
v_x_3812_ = v_k_3822_;
v_a_3813_ = v___y_3823_;
v_a_3814_ = v___y_3824_;
v_a_3815_ = v___y_3825_;
v_a_3816_ = v___y_3826_;
v_a_3817_ = v___y_3827_;
v_a_3818_ = v___y_3828_;
goto _start;
}
else
{
lean_dec_ref(v_k_3822_);
return v___x_3830_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_handleFunVar(lean_object* v_var_3936_, lean_object* v_a_3937_, lean_object* v_a_3938_, lean_object* v_a_3939_, lean_object* v_a_3940_, lean_object* v_a_3941_, lean_object* v_a_3942_){
_start:
{
uint8_t v___x_3944_; lean_object* v___x_3945_; 
v___x_3944_ = 0;
v___x_3945_ = l_Lean_Compiler_LCNF_findFunDecl_x3f___redArg(v___x_3944_, v_var_3936_, v_a_3940_);
if (lean_obj_tag(v___x_3945_) == 0)
{
lean_object* v_a_3946_; lean_object* v___x_3948_; uint8_t v_isShared_3949_; uint8_t v_isSharedCheck_3978_; 
v_a_3946_ = lean_ctor_get(v___x_3945_, 0);
v_isSharedCheck_3978_ = !lean_is_exclusive(v___x_3945_);
if (v_isSharedCheck_3978_ == 0)
{
v___x_3948_ = v___x_3945_;
v_isShared_3949_ = v_isSharedCheck_3978_;
goto v_resetjp_3947_;
}
else
{
lean_inc(v_a_3946_);
lean_dec(v___x_3945_);
v___x_3948_ = lean_box(0);
v_isShared_3949_ = v_isSharedCheck_3978_;
goto v_resetjp_3947_;
}
v_resetjp_3947_:
{
if (lean_obj_tag(v_a_3946_) == 1)
{
lean_object* v_val_3950_; lean_object* v_params_3951_; lean_object* v_value_3952_; lean_object* v___x_3953_; 
lean_del_object(v___x_3948_);
v_val_3950_ = lean_ctor_get(v_a_3946_, 0);
lean_inc(v_val_3950_);
lean_dec_ref_known(v_a_3946_, 1);
v_params_3951_ = lean_ctor_get(v_val_3950_, 2);
lean_inc_ref(v_params_3951_);
v_value_3952_ = lean_ctor_get(v_val_3950_, 4);
lean_inc_ref(v_value_3952_);
lean_dec(v_val_3950_);
v___x_3953_ = l_Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsTop(v_params_3951_, v_a_3937_, v_a_3938_, v_a_3939_, v_a_3940_, v_a_3941_, v_a_3942_);
lean_dec_ref(v_params_3951_);
if (lean_obj_tag(v___x_3953_) == 0)
{
lean_object* v_a_3954_; lean_object* v___x_3956_; uint8_t v_isShared_3957_; uint8_t v_isSharedCheck_3965_; 
v_a_3954_ = lean_ctor_get(v___x_3953_, 0);
v_isSharedCheck_3965_ = !lean_is_exclusive(v___x_3953_);
if (v_isSharedCheck_3965_ == 0)
{
v___x_3956_ = v___x_3953_;
v_isShared_3957_ = v_isSharedCheck_3965_;
goto v_resetjp_3955_;
}
else
{
lean_inc(v_a_3954_);
lean_dec(v___x_3953_);
v___x_3956_ = lean_box(0);
v_isShared_3957_ = v_isSharedCheck_3965_;
goto v_resetjp_3955_;
}
v_resetjp_3955_:
{
uint8_t v___x_3958_; 
v___x_3958_ = lean_unbox(v_a_3954_);
lean_dec(v_a_3954_);
if (v___x_3958_ == 0)
{
lean_object* v___x_3959_; lean_object* v___x_3961_; 
lean_dec_ref(v_value_3952_);
v___x_3959_ = lean_box(0);
if (v_isShared_3957_ == 0)
{
lean_ctor_set(v___x_3956_, 0, v___x_3959_);
v___x_3961_ = v___x_3956_;
goto v_reusejp_3960_;
}
else
{
lean_object* v_reuseFailAlloc_3962_; 
v_reuseFailAlloc_3962_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3962_, 0, v___x_3959_);
v___x_3961_ = v_reuseFailAlloc_3962_;
goto v_reusejp_3960_;
}
v_reusejp_3960_:
{
return v___x_3961_;
}
}
else
{
lean_object* v___x_3963_; 
lean_del_object(v___x_3956_);
lean_inc_ref(v_value_3952_);
v___x_3963_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams(v_value_3952_, v_a_3937_, v_a_3938_, v_a_3939_, v_a_3940_, v_a_3941_, v_a_3942_);
if (lean_obj_tag(v___x_3963_) == 0)
{
lean_object* v___x_3964_; 
lean_dec_ref_known(v___x_3963_, 1);
v___x_3964_ = l_Lean_Compiler_LCNF_UnreachableBranches_interpCode(v_value_3952_, v_a_3937_, v_a_3938_, v_a_3939_, v_a_3940_, v_a_3941_, v_a_3942_);
return v___x_3964_;
}
else
{
lean_dec_ref(v_value_3952_);
return v___x_3963_;
}
}
}
}
else
{
lean_object* v_a_3966_; lean_object* v___x_3968_; uint8_t v_isShared_3969_; uint8_t v_isSharedCheck_3973_; 
lean_dec_ref(v_value_3952_);
v_a_3966_ = lean_ctor_get(v___x_3953_, 0);
v_isSharedCheck_3973_ = !lean_is_exclusive(v___x_3953_);
if (v_isSharedCheck_3973_ == 0)
{
v___x_3968_ = v___x_3953_;
v_isShared_3969_ = v_isSharedCheck_3973_;
goto v_resetjp_3967_;
}
else
{
lean_inc(v_a_3966_);
lean_dec(v___x_3953_);
v___x_3968_ = lean_box(0);
v_isShared_3969_ = v_isSharedCheck_3973_;
goto v_resetjp_3967_;
}
v_resetjp_3967_:
{
lean_object* v___x_3971_; 
if (v_isShared_3969_ == 0)
{
v___x_3971_ = v___x_3968_;
goto v_reusejp_3970_;
}
else
{
lean_object* v_reuseFailAlloc_3972_; 
v_reuseFailAlloc_3972_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3972_, 0, v_a_3966_);
v___x_3971_ = v_reuseFailAlloc_3972_;
goto v_reusejp_3970_;
}
v_reusejp_3970_:
{
return v___x_3971_;
}
}
}
}
else
{
lean_object* v___x_3974_; lean_object* v___x_3976_; 
lean_dec(v_a_3946_);
v___x_3974_ = lean_box(0);
if (v_isShared_3949_ == 0)
{
lean_ctor_set(v___x_3948_, 0, v___x_3974_);
v___x_3976_ = v___x_3948_;
goto v_reusejp_3975_;
}
else
{
lean_object* v_reuseFailAlloc_3977_; 
v_reuseFailAlloc_3977_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3977_, 0, v___x_3974_);
v___x_3976_ = v_reuseFailAlloc_3977_;
goto v_reusejp_3975_;
}
v_reusejp_3975_:
{
return v___x_3976_;
}
}
}
}
else
{
lean_object* v_a_3979_; lean_object* v___x_3981_; uint8_t v_isShared_3982_; uint8_t v_isSharedCheck_3986_; 
v_a_3979_ = lean_ctor_get(v___x_3945_, 0);
v_isSharedCheck_3986_ = !lean_is_exclusive(v___x_3945_);
if (v_isSharedCheck_3986_ == 0)
{
v___x_3981_ = v___x_3945_;
v_isShared_3982_ = v_isSharedCheck_3986_;
goto v_resetjp_3980_;
}
else
{
lean_inc(v_a_3979_);
lean_dec(v___x_3945_);
v___x_3981_ = lean_box(0);
v_isShared_3982_ = v_isSharedCheck_3986_;
goto v_resetjp_3980_;
}
v_resetjp_3980_:
{
lean_object* v___x_3984_; 
if (v_isShared_3982_ == 0)
{
v___x_3984_ = v___x_3981_;
goto v_reusejp_3983_;
}
else
{
lean_object* v_reuseFailAlloc_3985_; 
v_reuseFailAlloc_3985_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3985_, 0, v_a_3979_);
v___x_3984_ = v_reuseFailAlloc_3985_;
goto v_reusejp_3983_;
}
v_reusejp_3983_:
{
return v___x_3984_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_handleFunArg(lean_object* v_arg_3987_, lean_object* v_a_3988_, lean_object* v_a_3989_, lean_object* v_a_3990_, lean_object* v_a_3991_, lean_object* v_a_3992_, lean_object* v_a_3993_){
_start:
{
if (lean_obj_tag(v_arg_3987_) == 1)
{
lean_object* v_fvarId_3995_; lean_object* v___x_3996_; 
v_fvarId_3995_ = lean_ctor_get(v_arg_3987_, 0);
v___x_3996_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_handleFunVar(v_fvarId_3995_, v_a_3988_, v_a_3989_, v_a_3990_, v_a_3991_, v_a_3992_, v_a_3993_);
return v___x_3996_;
}
else
{
lean_object* v___x_3997_; lean_object* v___x_3998_; 
v___x_3997_ = lean_box(0);
v___x_3998_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3998_, 0, v___x_3997_);
return v___x_3998_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_handleFunArg___boxed(lean_object* v_arg_3999_, lean_object* v_a_4000_, lean_object* v_a_4001_, lean_object* v_a_4002_, lean_object* v_a_4003_, lean_object* v_a_4004_, lean_object* v_a_4005_, lean_object* v_a_4006_){
_start:
{
lean_object* v_res_4007_; 
v_res_4007_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_handleFunArg(v_arg_3999_, v_a_4000_, v_a_4001_, v_a_4002_, v_a_4003_, v_a_4004_, v_a_4005_);
lean_dec(v_a_4005_);
lean_dec_ref(v_a_4004_);
lean_dec(v_a_4003_);
lean_dec_ref(v_a_4002_);
lean_dec(v_a_4001_);
lean_dec_ref(v_a_4000_);
lean_dec(v_arg_3999_);
return v_res_4007_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__2___boxed(lean_object* v_as_4008_, lean_object* v_i_4009_, lean_object* v_stop_4010_, lean_object* v_b_4011_, lean_object* v___y_4012_, lean_object* v___y_4013_, lean_object* v___y_4014_, lean_object* v___y_4015_, lean_object* v___y_4016_, lean_object* v___y_4017_, lean_object* v___y_4018_){
_start:
{
size_t v_i_boxed_4019_; size_t v_stop_boxed_4020_; lean_object* v_res_4021_; 
v_i_boxed_4019_ = lean_unbox_usize(v_i_4009_);
lean_dec(v_i_4009_);
v_stop_boxed_4020_ = lean_unbox_usize(v_stop_4010_);
lean_dec(v_stop_4010_);
v_res_4021_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__2(v_as_4008_, v_i_boxed_4019_, v_stop_boxed_4020_, v_b_4011_, v___y_4012_, v___y_4013_, v___y_4014_, v___y_4015_, v___y_4016_, v___y_4017_);
lean_dec(v___y_4017_);
lean_dec_ref(v___y_4016_);
lean_dec(v___y_4015_);
lean_dec_ref(v___y_4014_);
lean_dec(v___y_4013_);
lean_dec_ref(v___y_4012_);
lean_dec_ref(v_as_4008_);
return v_res_4021_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpFunCall___boxed(lean_object* v_funDecl_4022_, lean_object* v_args_4023_, lean_object* v_a_4024_, lean_object* v_a_4025_, lean_object* v_a_4026_, lean_object* v_a_4027_, lean_object* v_a_4028_, lean_object* v_a_4029_, lean_object* v_a_4030_){
_start:
{
lean_object* v_res_4031_; 
v_res_4031_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpFunCall(v_funDecl_4022_, v_args_4023_, v_a_4024_, v_a_4025_, v_a_4026_, v_a_4027_, v_a_4028_, v_a_4029_);
lean_dec(v_a_4029_);
lean_dec_ref(v_a_4028_);
lean_dec(v_a_4027_);
lean_dec_ref(v_a_4026_);
lean_dec(v_a_4025_);
lean_dec_ref(v_a_4024_);
return v_res_4031_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_handleFunVar___boxed(lean_object* v_var_4032_, lean_object* v_a_4033_, lean_object* v_a_4034_, lean_object* v_a_4035_, lean_object* v_a_4036_, lean_object* v_a_4037_, lean_object* v_a_4038_, lean_object* v_a_4039_){
_start:
{
lean_object* v_res_4040_; 
v_res_4040_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_handleFunVar(v_var_4032_, v_a_4033_, v_a_4034_, v_a_4035_, v_a_4036_, v_a_4037_, v_a_4038_);
lean_dec(v_a_4038_);
lean_dec_ref(v_a_4037_);
lean_dec(v_a_4036_);
lean_dec_ref(v_a_4035_);
lean_dec(v_a_4034_);
lean_dec_ref(v_a_4033_);
lean_dec(v_var_4032_);
return v_res_4040_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__8___boxed(lean_object* v_a_4041_, lean_object* v_as_4042_, lean_object* v_sz_4043_, lean_object* v_i_4044_, lean_object* v_b_4045_, lean_object* v___y_4046_, lean_object* v___y_4047_, lean_object* v___y_4048_, lean_object* v___y_4049_, lean_object* v___y_4050_, lean_object* v___y_4051_, lean_object* v___y_4052_){
_start:
{
size_t v_sz_boxed_4053_; size_t v_i_boxed_4054_; lean_object* v_res_4055_; 
v_sz_boxed_4053_ = lean_unbox_usize(v_sz_4043_);
lean_dec(v_sz_4043_);
v_i_boxed_4054_ = lean_unbox_usize(v_i_4044_);
lean_dec(v_i_4044_);
v_res_4055_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__8(v_a_4041_, v_as_4042_, v_sz_boxed_4053_, v_i_boxed_4054_, v_b_4045_, v___y_4046_, v___y_4047_, v___y_4048_, v___y_4049_, v___y_4050_, v___y_4051_);
lean_dec(v___y_4051_);
lean_dec_ref(v___y_4050_);
lean_dec(v___y_4049_);
lean_dec_ref(v___y_4048_);
lean_dec(v___y_4047_);
lean_dec_ref(v___y_4046_);
lean_dec_ref(v_as_4042_);
lean_dec(v_a_4041_);
return v_res_4055_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_interpCode___boxed(lean_object* v_x_4056_, lean_object* v_a_4057_, lean_object* v_a_4058_, lean_object* v_a_4059_, lean_object* v_a_4060_, lean_object* v_a_4061_, lean_object* v_a_4062_, lean_object* v_a_4063_){
_start:
{
lean_object* v_res_4064_; 
v_res_4064_ = l_Lean_Compiler_LCNF_UnreachableBranches_interpCode(v_x_4056_, v_a_4057_, v_a_4058_, v_a_4059_, v_a_4060_, v_a_4061_, v_a_4062_);
lean_dec(v_a_4062_);
lean_dec_ref(v_a_4061_);
lean_dec(v_a_4060_);
lean_dec_ref(v_a_4059_);
lean_dec(v_a_4058_);
lean_dec_ref(v_a_4057_);
return v_res_4064_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue___boxed(lean_object* v_letVal_4065_, lean_object* v_a_4066_, lean_object* v_a_4067_, lean_object* v_a_4068_, lean_object* v_a_4069_, lean_object* v_a_4070_, lean_object* v_a_4071_, lean_object* v_a_4072_){
_start:
{
lean_object* v_res_4073_; 
v_res_4073_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue(v_letVal_4065_, v_a_4066_, v_a_4067_, v_a_4068_, v_a_4069_, v_a_4070_, v_a_4071_);
lean_dec(v_a_4071_);
lean_dec_ref(v_a_4070_);
lean_dec(v_a_4069_);
lean_dec_ref(v_a_4068_);
lean_dec(v_a_4067_);
lean_dec_ref(v_a_4066_);
return v_res_4073_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__0(lean_object* v_inst_4074_, lean_object* v_R_4075_, lean_object* v_a_4076_, lean_object* v_b_4077_){
_start:
{
lean_object* v___x_4078_; 
v___x_4078_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__0___redArg(v_a_4076_, v_b_4077_);
return v___x_4078_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__1(size_t v_sz_4079_, size_t v_i_4080_, lean_object* v_bs_4081_, lean_object* v___y_4082_, lean_object* v___y_4083_, lean_object* v___y_4084_, lean_object* v___y_4085_, lean_object* v___y_4086_, lean_object* v___y_4087_){
_start:
{
lean_object* v___x_4089_; 
v___x_4089_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__1___redArg(v_sz_4079_, v_i_4080_, v_bs_4081_, v___y_4082_, v___y_4083_);
return v___x_4089_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__1___boxed(lean_object* v_sz_4090_, lean_object* v_i_4091_, lean_object* v_bs_4092_, lean_object* v___y_4093_, lean_object* v___y_4094_, lean_object* v___y_4095_, lean_object* v___y_4096_, lean_object* v___y_4097_, lean_object* v___y_4098_, lean_object* v___y_4099_){
_start:
{
size_t v_sz_boxed_4100_; size_t v_i_boxed_4101_; lean_object* v_res_4102_; 
v_sz_boxed_4100_ = lean_unbox_usize(v_sz_4090_);
lean_dec(v_sz_4090_);
v_i_boxed_4101_ = lean_unbox_usize(v_i_4091_);
lean_dec(v_i_4091_);
v_res_4102_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__1(v_sz_boxed_4100_, v_i_boxed_4101_, v_bs_4092_, v___y_4093_, v___y_4094_, v___y_4095_, v___y_4096_, v___y_4097_, v___y_4098_);
lean_dec(v___y_4098_);
lean_dec_ref(v___y_4097_);
lean_dec(v___y_4096_);
lean_dec_ref(v___y_4095_);
lean_dec(v___y_4094_);
lean_dec_ref(v___y_4093_);
return v_res_4102_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__6(lean_object* v_as_4103_, size_t v_i_4104_, size_t v_stop_4105_, lean_object* v_b_4106_, lean_object* v___y_4107_, lean_object* v___y_4108_, lean_object* v___y_4109_, lean_object* v___y_4110_, lean_object* v___y_4111_, lean_object* v___y_4112_){
_start:
{
lean_object* v___x_4114_; 
v___x_4114_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__6___redArg(v_as_4103_, v_i_4104_, v_stop_4105_, v_b_4106_, v___y_4107_, v___y_4108_, v___y_4112_);
return v___x_4114_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__6___boxed(lean_object* v_as_4115_, lean_object* v_i_4116_, lean_object* v_stop_4117_, lean_object* v_b_4118_, lean_object* v___y_4119_, lean_object* v___y_4120_, lean_object* v___y_4121_, lean_object* v___y_4122_, lean_object* v___y_4123_, lean_object* v___y_4124_, lean_object* v___y_4125_){
_start:
{
size_t v_i_boxed_4126_; size_t v_stop_boxed_4127_; lean_object* v_res_4128_; 
v_i_boxed_4126_ = lean_unbox_usize(v_i_4116_);
lean_dec(v_i_4116_);
v_stop_boxed_4127_ = lean_unbox_usize(v_stop_4117_);
lean_dec(v_stop_4117_);
v_res_4128_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__6(v_as_4115_, v_i_boxed_4126_, v_stop_boxed_4127_, v_b_4118_, v___y_4119_, v___y_4120_, v___y_4121_, v___y_4122_, v___y_4123_, v___y_4124_);
lean_dec(v___y_4124_);
lean_dec_ref(v___y_4123_);
lean_dec(v___y_4122_);
lean_dec_ref(v___y_4121_);
lean_dec(v___y_4120_);
lean_dec_ref(v___y_4119_);
lean_dec_ref(v_as_4115_);
return v_res_4128_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__7(lean_object* v_as_4129_, size_t v_i_4130_, size_t v_stop_4131_, lean_object* v_b_4132_, lean_object* v___y_4133_, lean_object* v___y_4134_, lean_object* v___y_4135_, lean_object* v___y_4136_, lean_object* v___y_4137_, lean_object* v___y_4138_){
_start:
{
lean_object* v___x_4140_; 
v___x_4140_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__7___redArg(v_as_4129_, v_i_4130_, v_stop_4131_, v_b_4132_, v___y_4133_, v___y_4134_, v___y_4138_);
return v___x_4140_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__7___boxed(lean_object* v_as_4141_, lean_object* v_i_4142_, lean_object* v_stop_4143_, lean_object* v_b_4144_, lean_object* v___y_4145_, lean_object* v___y_4146_, lean_object* v___y_4147_, lean_object* v___y_4148_, lean_object* v___y_4149_, lean_object* v___y_4150_, lean_object* v___y_4151_){
_start:
{
size_t v_i_boxed_4152_; size_t v_stop_boxed_4153_; lean_object* v_res_4154_; 
v_i_boxed_4152_ = lean_unbox_usize(v_i_4142_);
lean_dec(v_i_4142_);
v_stop_boxed_4153_ = lean_unbox_usize(v_stop_4143_);
lean_dec(v_stop_4143_);
v_res_4154_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__7(v_as_4141_, v_i_boxed_4152_, v_stop_boxed_4153_, v_b_4144_, v___y_4145_, v___y_4146_, v___y_4147_, v___y_4148_, v___y_4149_, v___y_4150_);
lean_dec(v___y_4150_);
lean_dec_ref(v___y_4149_);
lean_dec(v___y_4148_);
lean_dec_ref(v___y_4147_);
lean_dec(v___y_4146_);
lean_dec_ref(v___y_4145_);
lean_dec_ref(v_as_4141_);
return v_res_4154_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_4155_; lean_object* v___x_4156_; lean_object* v___x_4157_; 
v___x_4155_ = lean_unsigned_to_nat(32u);
v___x_4156_ = lean_mk_empty_array_with_capacity(v___x_4155_);
v___x_4157_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4157_, 0, v___x_4156_);
return v___x_4157_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0___redArg___closed__1(void){
_start:
{
size_t v___x_4158_; lean_object* v___x_4159_; lean_object* v___x_4160_; lean_object* v___x_4161_; lean_object* v___x_4162_; lean_object* v___x_4163_; 
v___x_4158_ = ((size_t)5ULL);
v___x_4159_ = lean_unsigned_to_nat(0u);
v___x_4160_ = lean_unsigned_to_nat(32u);
v___x_4161_ = lean_mk_empty_array_with_capacity(v___x_4160_);
v___x_4162_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0___redArg___closed__0, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0___redArg___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0___redArg___closed__0);
v___x_4163_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_4163_, 0, v___x_4162_);
lean_ctor_set(v___x_4163_, 1, v___x_4161_);
lean_ctor_set(v___x_4163_, 2, v___x_4159_);
lean_ctor_set(v___x_4163_, 3, v___x_4159_);
lean_ctor_set_usize(v___x_4163_, 4, v___x_4158_);
return v___x_4163_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0___redArg(lean_object* v___y_4164_){
_start:
{
lean_object* v___x_4166_; lean_object* v_traceState_4167_; lean_object* v_traces_4168_; lean_object* v___x_4169_; lean_object* v_traceState_4170_; lean_object* v_env_4171_; lean_object* v_nextMacroScope_4172_; lean_object* v_ngen_4173_; lean_object* v_auxDeclNGen_4174_; lean_object* v_cache_4175_; lean_object* v_recordedDeps_4176_; lean_object* v_messages_4177_; lean_object* v_infoState_4178_; lean_object* v_snapshotTasks_4179_; lean_object* v___x_4181_; uint8_t v_isShared_4182_; uint8_t v_isSharedCheck_4198_; 
v___x_4166_ = lean_st_ref_get(v___y_4164_);
v_traceState_4167_ = lean_ctor_get(v___x_4166_, 4);
lean_inc_ref(v_traceState_4167_);
lean_dec(v___x_4166_);
v_traces_4168_ = lean_ctor_get(v_traceState_4167_, 0);
lean_inc_ref(v_traces_4168_);
lean_dec_ref(v_traceState_4167_);
v___x_4169_ = lean_st_ref_take(v___y_4164_);
v_traceState_4170_ = lean_ctor_get(v___x_4169_, 4);
v_env_4171_ = lean_ctor_get(v___x_4169_, 0);
v_nextMacroScope_4172_ = lean_ctor_get(v___x_4169_, 1);
v_ngen_4173_ = lean_ctor_get(v___x_4169_, 2);
v_auxDeclNGen_4174_ = lean_ctor_get(v___x_4169_, 3);
v_cache_4175_ = lean_ctor_get(v___x_4169_, 5);
v_recordedDeps_4176_ = lean_ctor_get(v___x_4169_, 6);
v_messages_4177_ = lean_ctor_get(v___x_4169_, 7);
v_infoState_4178_ = lean_ctor_get(v___x_4169_, 8);
v_snapshotTasks_4179_ = lean_ctor_get(v___x_4169_, 9);
v_isSharedCheck_4198_ = !lean_is_exclusive(v___x_4169_);
if (v_isSharedCheck_4198_ == 0)
{
v___x_4181_ = v___x_4169_;
v_isShared_4182_ = v_isSharedCheck_4198_;
goto v_resetjp_4180_;
}
else
{
lean_inc(v_snapshotTasks_4179_);
lean_inc(v_infoState_4178_);
lean_inc(v_messages_4177_);
lean_inc(v_recordedDeps_4176_);
lean_inc(v_cache_4175_);
lean_inc(v_traceState_4170_);
lean_inc(v_auxDeclNGen_4174_);
lean_inc(v_ngen_4173_);
lean_inc(v_nextMacroScope_4172_);
lean_inc(v_env_4171_);
lean_dec(v___x_4169_);
v___x_4181_ = lean_box(0);
v_isShared_4182_ = v_isSharedCheck_4198_;
goto v_resetjp_4180_;
}
v_resetjp_4180_:
{
uint64_t v_tid_4183_; lean_object* v___x_4185_; uint8_t v_isShared_4186_; uint8_t v_isSharedCheck_4196_; 
v_tid_4183_ = lean_ctor_get_uint64(v_traceState_4170_, sizeof(void*)*1);
v_isSharedCheck_4196_ = !lean_is_exclusive(v_traceState_4170_);
if (v_isSharedCheck_4196_ == 0)
{
lean_object* v_unused_4197_; 
v_unused_4197_ = lean_ctor_get(v_traceState_4170_, 0);
lean_dec(v_unused_4197_);
v___x_4185_ = v_traceState_4170_;
v_isShared_4186_ = v_isSharedCheck_4196_;
goto v_resetjp_4184_;
}
else
{
lean_dec(v_traceState_4170_);
v___x_4185_ = lean_box(0);
v_isShared_4186_ = v_isSharedCheck_4196_;
goto v_resetjp_4184_;
}
v_resetjp_4184_:
{
lean_object* v___x_4187_; lean_object* v___x_4189_; 
v___x_4187_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0___redArg___closed__1);
if (v_isShared_4186_ == 0)
{
lean_ctor_set(v___x_4185_, 0, v___x_4187_);
v___x_4189_ = v___x_4185_;
goto v_reusejp_4188_;
}
else
{
lean_object* v_reuseFailAlloc_4195_; 
v_reuseFailAlloc_4195_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_4195_, 0, v___x_4187_);
lean_ctor_set_uint64(v_reuseFailAlloc_4195_, sizeof(void*)*1, v_tid_4183_);
v___x_4189_ = v_reuseFailAlloc_4195_;
goto v_reusejp_4188_;
}
v_reusejp_4188_:
{
lean_object* v___x_4191_; 
if (v_isShared_4182_ == 0)
{
lean_ctor_set(v___x_4181_, 4, v___x_4189_);
v___x_4191_ = v___x_4181_;
goto v_reusejp_4190_;
}
else
{
lean_object* v_reuseFailAlloc_4194_; 
v_reuseFailAlloc_4194_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4194_, 0, v_env_4171_);
lean_ctor_set(v_reuseFailAlloc_4194_, 1, v_nextMacroScope_4172_);
lean_ctor_set(v_reuseFailAlloc_4194_, 2, v_ngen_4173_);
lean_ctor_set(v_reuseFailAlloc_4194_, 3, v_auxDeclNGen_4174_);
lean_ctor_set(v_reuseFailAlloc_4194_, 4, v___x_4189_);
lean_ctor_set(v_reuseFailAlloc_4194_, 5, v_cache_4175_);
lean_ctor_set(v_reuseFailAlloc_4194_, 6, v_recordedDeps_4176_);
lean_ctor_set(v_reuseFailAlloc_4194_, 7, v_messages_4177_);
lean_ctor_set(v_reuseFailAlloc_4194_, 8, v_infoState_4178_);
lean_ctor_set(v_reuseFailAlloc_4194_, 9, v_snapshotTasks_4179_);
v___x_4191_ = v_reuseFailAlloc_4194_;
goto v_reusejp_4190_;
}
v_reusejp_4190_:
{
lean_object* v___x_4192_; lean_object* v___x_4193_; 
v___x_4192_ = lean_st_ref_put(v___y_4164_, v___x_4191_);
v___x_4193_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4193_, 0, v_traces_4168_);
return v___x_4193_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0___redArg___boxed(lean_object* v___y_4199_, lean_object* v___y_4200_){
_start:
{
lean_object* v_res_4201_; 
v_res_4201_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0___redArg(v___y_4199_);
lean_dec(v___y_4199_);
return v_res_4201_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0(lean_object* v___y_4202_, lean_object* v___y_4203_, lean_object* v___y_4204_, lean_object* v___y_4205_, lean_object* v___y_4206_, lean_object* v___y_4207_){
_start:
{
lean_object* v___x_4209_; 
v___x_4209_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0___redArg(v___y_4207_);
return v___x_4209_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0___boxed(lean_object* v___y_4210_, lean_object* v___y_4211_, lean_object* v___y_4212_, lean_object* v___y_4213_, lean_object* v___y_4214_, lean_object* v___y_4215_, lean_object* v___y_4216_){
_start:
{
lean_object* v_res_4217_; 
v_res_4217_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0(v___y_4210_, v___y_4211_, v___y_4212_, v___y_4213_, v___y_4214_, v___y_4215_);
lean_dec(v___y_4215_);
lean_dec_ref(v___y_4214_);
lean_dec(v___y_4213_);
lean_dec_ref(v___y_4212_);
lean_dec(v___y_4211_);
lean_dec_ref(v___y_4210_);
return v_res_4217_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__1(lean_object* v_opts_4218_, lean_object* v_opt_4219_){
_start:
{
lean_object* v_name_4220_; lean_object* v_defValue_4221_; lean_object* v_map_4222_; lean_object* v___x_4223_; 
v_name_4220_ = lean_ctor_get(v_opt_4219_, 0);
v_defValue_4221_ = lean_ctor_get(v_opt_4219_, 1);
v_map_4222_ = lean_ctor_get(v_opts_4218_, 0);
v___x_4223_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_4222_, v_name_4220_);
if (lean_obj_tag(v___x_4223_) == 0)
{
uint8_t v___x_4224_; 
v___x_4224_ = lean_unbox(v_defValue_4221_);
return v___x_4224_;
}
else
{
lean_object* v_val_4225_; 
v_val_4225_ = lean_ctor_get(v___x_4223_, 0);
lean_inc(v_val_4225_);
lean_dec_ref_known(v___x_4223_, 1);
if (lean_obj_tag(v_val_4225_) == 1)
{
uint8_t v_v_4226_; 
v_v_4226_ = lean_ctor_get_uint8(v_val_4225_, 0);
lean_dec_ref_known(v_val_4225_, 0);
return v_v_4226_;
}
else
{
uint8_t v___x_4227_; 
lean_dec(v_val_4225_);
v___x_4227_ = lean_unbox(v_defValue_4221_);
return v___x_4227_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__1___boxed(lean_object* v_opts_4228_, lean_object* v_opt_4229_){
_start:
{
uint8_t v_res_4230_; lean_object* v_r_4231_; 
v_res_4230_ = l_Lean_Option_get___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__1(v_opts_4228_, v_opt_4229_);
lean_dec_ref(v_opt_4229_);
lean_dec_ref(v_opts_4228_);
v_r_4231_ = lean_box(v_res_4230_);
return v_r_4231_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_4233_; lean_object* v___x_4234_; 
v___x_4233_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___lam__0___closed__0));
v___x_4234_ = l_Lean_stringToMessageData(v___x_4233_);
return v___x_4234_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___lam__0(lean_object* v_name_4235_, lean_object* v_x_4236_, lean_object* v___y_4237_, lean_object* v___y_4238_, lean_object* v___y_4239_, lean_object* v___y_4240_, lean_object* v___y_4241_, lean_object* v___y_4242_){
_start:
{
lean_object* v___x_4244_; lean_object* v___x_4245_; lean_object* v___x_4246_; lean_object* v___x_4247_; 
v___x_4244_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___lam__0___closed__1, &l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___lam__0___closed__1_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___lam__0___closed__1);
v___x_4245_ = l_Lean_MessageData_ofName(v_name_4235_);
v___x_4246_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4246_, 0, v___x_4244_);
lean_ctor_set(v___x_4246_, 1, v___x_4245_);
v___x_4247_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4247_, 0, v___x_4246_);
return v___x_4247_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___lam__0___boxed(lean_object* v_name_4248_, lean_object* v_x_4249_, lean_object* v___y_4250_, lean_object* v___y_4251_, lean_object* v___y_4252_, lean_object* v___y_4253_, lean_object* v___y_4254_, lean_object* v___y_4255_, lean_object* v___y_4256_){
_start:
{
lean_object* v_res_4257_; 
v_res_4257_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___lam__0(v_name_4248_, v_x_4249_, v___y_4250_, v___y_4251_, v___y_4252_, v___y_4253_, v___y_4254_, v___y_4255_);
lean_dec(v___y_4255_);
lean_dec_ref(v___y_4254_);
lean_dec(v___y_4253_);
lean_dec_ref(v___y_4252_);
lean_dec(v___y_4251_);
lean_dec_ref(v___y_4250_);
lean_dec_ref(v_x_4249_);
return v_res_4257_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__5(lean_object* v_opts_4258_, lean_object* v_opt_4259_){
_start:
{
lean_object* v_name_4260_; lean_object* v_defValue_4261_; lean_object* v_map_4262_; lean_object* v___x_4263_; 
v_name_4260_ = lean_ctor_get(v_opt_4259_, 0);
v_defValue_4261_ = lean_ctor_get(v_opt_4259_, 1);
v_map_4262_ = lean_ctor_get(v_opts_4258_, 0);
v___x_4263_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_4262_, v_name_4260_);
if (lean_obj_tag(v___x_4263_) == 0)
{
lean_inc(v_defValue_4261_);
return v_defValue_4261_;
}
else
{
lean_object* v_val_4264_; 
v_val_4264_ = lean_ctor_get(v___x_4263_, 0);
lean_inc(v_val_4264_);
lean_dec_ref_known(v___x_4263_, 1);
if (lean_obj_tag(v_val_4264_) == 3)
{
lean_object* v_v_4265_; 
v_v_4265_ = lean_ctor_get(v_val_4264_, 0);
lean_inc(v_v_4265_);
lean_dec_ref_known(v_val_4264_, 1);
return v_v_4265_;
}
else
{
lean_dec(v_val_4264_);
lean_inc(v_defValue_4261_);
return v_defValue_4261_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__5___boxed(lean_object* v_opts_4266_, lean_object* v_opt_4267_){
_start:
{
lean_object* v_res_4268_; 
v_res_4268_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__5(v_opts_4266_, v_opt_4267_);
lean_dec_ref(v_opt_4267_);
lean_dec_ref(v_opts_4266_);
return v_res_4268_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__4(lean_object* v_e_4269_){
_start:
{
if (lean_obj_tag(v_e_4269_) == 0)
{
uint8_t v___x_4270_; 
v___x_4270_ = 2;
return v___x_4270_;
}
else
{
uint8_t v___x_4271_; 
v___x_4271_ = 0;
return v___x_4271_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__4___boxed(lean_object* v_e_4272_){
_start:
{
uint8_t v_res_4273_; lean_object* v_r_4274_; 
v_res_4273_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__4(v_e_4272_);
lean_dec_ref(v_e_4272_);
v_r_4274_ = lean_box(v_res_4273_);
return v_r_4274_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__3___redArg(lean_object* v_x_4275_){
_start:
{
if (lean_obj_tag(v_x_4275_) == 0)
{
lean_object* v_a_4277_; lean_object* v___x_4279_; uint8_t v_isShared_4280_; uint8_t v_isSharedCheck_4284_; 
v_a_4277_ = lean_ctor_get(v_x_4275_, 0);
v_isSharedCheck_4284_ = !lean_is_exclusive(v_x_4275_);
if (v_isSharedCheck_4284_ == 0)
{
v___x_4279_ = v_x_4275_;
v_isShared_4280_ = v_isSharedCheck_4284_;
goto v_resetjp_4278_;
}
else
{
lean_inc(v_a_4277_);
lean_dec(v_x_4275_);
v___x_4279_ = lean_box(0);
v_isShared_4280_ = v_isSharedCheck_4284_;
goto v_resetjp_4278_;
}
v_resetjp_4278_:
{
lean_object* v___x_4282_; 
if (v_isShared_4280_ == 0)
{
lean_ctor_set_tag(v___x_4279_, 1);
v___x_4282_ = v___x_4279_;
goto v_reusejp_4281_;
}
else
{
lean_object* v_reuseFailAlloc_4283_; 
v_reuseFailAlloc_4283_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4283_, 0, v_a_4277_);
v___x_4282_ = v_reuseFailAlloc_4283_;
goto v_reusejp_4281_;
}
v_reusejp_4281_:
{
return v___x_4282_;
}
}
}
else
{
lean_object* v_a_4285_; lean_object* v___x_4287_; uint8_t v_isShared_4288_; uint8_t v_isSharedCheck_4292_; 
v_a_4285_ = lean_ctor_get(v_x_4275_, 0);
v_isSharedCheck_4292_ = !lean_is_exclusive(v_x_4275_);
if (v_isSharedCheck_4292_ == 0)
{
v___x_4287_ = v_x_4275_;
v_isShared_4288_ = v_isSharedCheck_4292_;
goto v_resetjp_4286_;
}
else
{
lean_inc(v_a_4285_);
lean_dec(v_x_4275_);
v___x_4287_ = lean_box(0);
v_isShared_4288_ = v_isSharedCheck_4292_;
goto v_resetjp_4286_;
}
v_resetjp_4286_:
{
lean_object* v___x_4290_; 
if (v_isShared_4288_ == 0)
{
lean_ctor_set_tag(v___x_4287_, 0);
v___x_4290_ = v___x_4287_;
goto v_reusejp_4289_;
}
else
{
lean_object* v_reuseFailAlloc_4291_; 
v_reuseFailAlloc_4291_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4291_, 0, v_a_4285_);
v___x_4290_ = v_reuseFailAlloc_4291_;
goto v_reusejp_4289_;
}
v_reusejp_4289_:
{
return v___x_4290_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__3___redArg___boxed(lean_object* v_x_4293_, lean_object* v___y_4294_){
_start:
{
lean_object* v_res_4295_; 
v_res_4295_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__3___redArg(v_x_4293_);
return v_res_4295_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2_spec__3(size_t v_sz_4296_, size_t v_i_4297_, lean_object* v_bs_4298_){
_start:
{
uint8_t v___x_4299_; 
v___x_4299_ = lean_usize_dec_lt(v_i_4297_, v_sz_4296_);
if (v___x_4299_ == 0)
{
return v_bs_4298_;
}
else
{
lean_object* v_v_4300_; lean_object* v_msg_4301_; lean_object* v___x_4302_; lean_object* v_bs_x27_4303_; size_t v___x_4304_; size_t v___x_4305_; lean_object* v___x_4306_; 
v_v_4300_ = lean_array_uget_borrowed(v_bs_4298_, v_i_4297_);
v_msg_4301_ = lean_ctor_get(v_v_4300_, 1);
lean_inc_ref(v_msg_4301_);
v___x_4302_ = lean_unsigned_to_nat(0u);
v_bs_x27_4303_ = lean_array_uset(v_bs_4298_, v_i_4297_, v___x_4302_);
v___x_4304_ = ((size_t)1ULL);
v___x_4305_ = lean_usize_add(v_i_4297_, v___x_4304_);
v___x_4306_ = lean_array_uset(v_bs_x27_4303_, v_i_4297_, v_msg_4301_);
v_i_4297_ = v___x_4305_;
v_bs_4298_ = v___x_4306_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2_spec__3___boxed(lean_object* v_sz_4308_, lean_object* v_i_4309_, lean_object* v_bs_4310_){
_start:
{
size_t v_sz_boxed_4311_; size_t v_i_boxed_4312_; lean_object* v_res_4313_; 
v_sz_boxed_4311_ = lean_unbox_usize(v_sz_4308_);
lean_dec(v_sz_4308_);
v_i_boxed_4312_ = lean_unbox_usize(v_i_4309_);
lean_dec(v_i_4309_);
v_res_4313_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2_spec__3(v_sz_boxed_4311_, v_i_boxed_4312_, v_bs_4310_);
return v_res_4313_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_4314_; lean_object* v___x_4315_; 
v___x_4314_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__3___closed__0_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__3___closed__0_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__3___closed__0_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_);
v___x_4315_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4315_, 0, v___x_4314_);
return v___x_4315_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg___closed__1(void){
_start:
{
lean_object* v___x_4316_; lean_object* v___x_4317_; lean_object* v___x_4318_; 
v___x_4316_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg___closed__0, &l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg___closed__0);
v___x_4317_ = lean_unsigned_to_nat(0u);
v___x_4318_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_4318_, 0, v___x_4317_);
lean_ctor_set(v___x_4318_, 1, v___x_4317_);
lean_ctor_set(v___x_4318_, 2, v___x_4317_);
lean_ctor_set(v___x_4318_, 3, v___x_4317_);
lean_ctor_set(v___x_4318_, 4, v___x_4316_);
lean_ctor_set(v___x_4318_, 5, v___x_4316_);
lean_ctor_set(v___x_4318_, 6, v___x_4316_);
lean_ctor_set(v___x_4318_, 7, v___x_4316_);
lean_ctor_set(v___x_4318_, 8, v___x_4316_);
lean_ctor_set(v___x_4318_, 9, v___x_4316_);
lean_ctor_set(v___x_4318_, 10, v___x_4316_);
return v___x_4318_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg(lean_object* v_oldTraces_4319_, lean_object* v_data_4320_, lean_object* v_ref_4321_, lean_object* v_msg_4322_, lean_object* v___y_4323_, lean_object* v___y_4324_, lean_object* v___y_4325_, lean_object* v___y_4326_){
_start:
{
lean_object* v_toCold_4328_; lean_object* v_currRecDepth_4329_; lean_object* v_ref_4330_; uint16_t v_optionFlags_4331_; uint8_t v_suppressElabErrors_4332_; uint8_t v_checkDeprecated_4333_; uint8_t v_isRecordingDeps_4334_; lean_object* v_ref_4335_; lean_object* v___x_4336_; lean_object* v___x_4337_; lean_object* v_traceState_4338_; lean_object* v_traces_4339_; lean_object* v___x_4340_; size_t v_sz_4341_; size_t v___x_4342_; lean_object* v___x_4343_; lean_object* v_msg_4344_; lean_object* v___x_4345_; lean_object* v_env_4346_; lean_object* v___x_4347_; lean_object* v___x_4348_; 
v_toCold_4328_ = lean_ctor_get(v___y_4325_, 0);
v_currRecDepth_4329_ = lean_ctor_get(v___y_4325_, 1);
v_ref_4330_ = lean_ctor_get(v___y_4325_, 2);
v_optionFlags_4331_ = lean_ctor_get_uint16(v___y_4325_, sizeof(void*)*3);
v_suppressElabErrors_4332_ = lean_ctor_get_uint8(v___y_4325_, sizeof(void*)*3 + 2);
v_checkDeprecated_4333_ = lean_ctor_get_uint8(v___y_4325_, sizeof(void*)*3 + 3);
v_isRecordingDeps_4334_ = lean_ctor_get_uint8(v___y_4325_, sizeof(void*)*3 + 4);
v_ref_4335_ = l_Lean_replaceRef(v_ref_4321_, v_ref_4330_);
lean_inc(v_currRecDepth_4329_);
lean_inc_ref(v_toCold_4328_);
v___x_4336_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_4336_, 0, v_toCold_4328_);
lean_ctor_set(v___x_4336_, 1, v_currRecDepth_4329_);
lean_ctor_set(v___x_4336_, 2, v_ref_4335_);
lean_ctor_set_uint16(v___x_4336_, sizeof(void*)*3, v_optionFlags_4331_);
lean_ctor_set_uint8(v___x_4336_, sizeof(void*)*3 + 2, v_suppressElabErrors_4332_);
lean_ctor_set_uint8(v___x_4336_, sizeof(void*)*3 + 3, v_checkDeprecated_4333_);
lean_ctor_set_uint8(v___x_4336_, sizeof(void*)*3 + 4, v_isRecordingDeps_4334_);
v___x_4337_ = lean_st_ref_get(v___y_4326_);
v_traceState_4338_ = lean_ctor_get(v___x_4337_, 4);
lean_inc_ref(v_traceState_4338_);
lean_dec(v___x_4337_);
v_traces_4339_ = lean_ctor_get(v_traceState_4338_, 0);
lean_inc_ref(v_traces_4339_);
lean_dec_ref(v_traceState_4338_);
v___x_4340_ = l_Lean_PersistentArray_toArray___redArg(v_traces_4339_);
lean_dec_ref(v_traces_4339_);
v_sz_4341_ = lean_array_size(v___x_4340_);
v___x_4342_ = ((size_t)0ULL);
v___x_4343_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2_spec__3(v_sz_4341_, v___x_4342_, v___x_4340_);
v_msg_4344_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v_msg_4344_, 0, v_data_4320_);
lean_ctor_set(v_msg_4344_, 1, v_msg_4322_);
lean_ctor_set(v_msg_4344_, 2, v___x_4343_);
v___x_4345_ = lean_st_ref_get(v___y_4326_);
v_env_4346_ = lean_ctor_get(v___x_4345_, 0);
lean_inc_ref(v_env_4346_);
lean_dec(v___x_4345_);
v___x_4347_ = lean_st_ref_get(v___y_4324_);
v___x_4348_ = l_Lean_Compiler_LCNF_getPurity___redArg(v___y_4323_);
if (lean_obj_tag(v___x_4348_) == 0)
{
lean_object* v_a_4349_; lean_object* v___x_4351_; uint8_t v_isShared_4352_; uint8_t v_isSharedCheck_4401_; 
v_a_4349_ = lean_ctor_get(v___x_4348_, 0);
v_isSharedCheck_4401_ = !lean_is_exclusive(v___x_4348_);
if (v_isSharedCheck_4401_ == 0)
{
v___x_4351_ = v___x_4348_;
v_isShared_4352_ = v_isSharedCheck_4401_;
goto v_resetjp_4350_;
}
else
{
lean_inc(v_a_4349_);
lean_dec(v___x_4348_);
v___x_4351_ = lean_box(0);
v_isShared_4352_ = v_isSharedCheck_4401_;
goto v_resetjp_4350_;
}
v_resetjp_4350_:
{
lean_object* v_lctx_4353_; lean_object* v___x_4355_; uint8_t v_isShared_4356_; uint8_t v_isSharedCheck_4399_; 
v_lctx_4353_ = lean_ctor_get(v___x_4347_, 0);
v_isSharedCheck_4399_ = !lean_is_exclusive(v___x_4347_);
if (v_isSharedCheck_4399_ == 0)
{
lean_object* v_unused_4400_; 
v_unused_4400_ = lean_ctor_get(v___x_4347_, 1);
lean_dec(v_unused_4400_);
v___x_4355_ = v___x_4347_;
v_isShared_4356_ = v_isSharedCheck_4399_;
goto v_resetjp_4354_;
}
else
{
lean_inc(v_lctx_4353_);
lean_dec(v___x_4347_);
v___x_4355_ = lean_box(0);
v_isShared_4356_ = v_isSharedCheck_4399_;
goto v_resetjp_4354_;
}
v_resetjp_4354_:
{
uint8_t v___x_4357_; lean_object* v___x_4358_; lean_object* v___x_4359_; lean_object* v___x_4360_; lean_object* v___x_4361_; lean_object* v___x_4363_; 
v___x_4357_ = lean_unbox(v_a_4349_);
lean_dec(v_a_4349_);
v___x_4358_ = l_Lean_Compiler_LCNF_LCtx_toLocalContext(v_lctx_4353_, v___x_4357_);
lean_dec_ref(v_lctx_4353_);
v___x_4359_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___x_4336_);
lean_dec_ref_known(v___x_4336_, 3);
v___x_4360_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg___closed__1);
v___x_4361_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_4361_, 0, v_env_4346_);
lean_ctor_set(v___x_4361_, 1, v___x_4360_);
lean_ctor_set(v___x_4361_, 2, v___x_4358_);
lean_ctor_set(v___x_4361_, 3, v___x_4359_);
if (v_isShared_4356_ == 0)
{
lean_ctor_set_tag(v___x_4355_, 3);
lean_ctor_set(v___x_4355_, 1, v_msg_4344_);
lean_ctor_set(v___x_4355_, 0, v___x_4361_);
v___x_4363_ = v___x_4355_;
goto v_reusejp_4362_;
}
else
{
lean_object* v_reuseFailAlloc_4398_; 
v_reuseFailAlloc_4398_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4398_, 0, v___x_4361_);
lean_ctor_set(v_reuseFailAlloc_4398_, 1, v_msg_4344_);
v___x_4363_ = v_reuseFailAlloc_4398_;
goto v_reusejp_4362_;
}
v_reusejp_4362_:
{
lean_object* v___x_4364_; lean_object* v_traceState_4365_; lean_object* v_env_4366_; lean_object* v_nextMacroScope_4367_; lean_object* v_ngen_4368_; lean_object* v_auxDeclNGen_4369_; lean_object* v_cache_4370_; lean_object* v_recordedDeps_4371_; lean_object* v_messages_4372_; lean_object* v_infoState_4373_; lean_object* v_snapshotTasks_4374_; lean_object* v___x_4376_; uint8_t v_isShared_4377_; uint8_t v_isSharedCheck_4397_; 
v___x_4364_ = lean_st_ref_take(v___y_4326_);
v_traceState_4365_ = lean_ctor_get(v___x_4364_, 4);
v_env_4366_ = lean_ctor_get(v___x_4364_, 0);
v_nextMacroScope_4367_ = lean_ctor_get(v___x_4364_, 1);
v_ngen_4368_ = lean_ctor_get(v___x_4364_, 2);
v_auxDeclNGen_4369_ = lean_ctor_get(v___x_4364_, 3);
v_cache_4370_ = lean_ctor_get(v___x_4364_, 5);
v_recordedDeps_4371_ = lean_ctor_get(v___x_4364_, 6);
v_messages_4372_ = lean_ctor_get(v___x_4364_, 7);
v_infoState_4373_ = lean_ctor_get(v___x_4364_, 8);
v_snapshotTasks_4374_ = lean_ctor_get(v___x_4364_, 9);
v_isSharedCheck_4397_ = !lean_is_exclusive(v___x_4364_);
if (v_isSharedCheck_4397_ == 0)
{
v___x_4376_ = v___x_4364_;
v_isShared_4377_ = v_isSharedCheck_4397_;
goto v_resetjp_4375_;
}
else
{
lean_inc(v_snapshotTasks_4374_);
lean_inc(v_infoState_4373_);
lean_inc(v_messages_4372_);
lean_inc(v_recordedDeps_4371_);
lean_inc(v_cache_4370_);
lean_inc(v_traceState_4365_);
lean_inc(v_auxDeclNGen_4369_);
lean_inc(v_ngen_4368_);
lean_inc(v_nextMacroScope_4367_);
lean_inc(v_env_4366_);
lean_dec(v___x_4364_);
v___x_4376_ = lean_box(0);
v_isShared_4377_ = v_isSharedCheck_4397_;
goto v_resetjp_4375_;
}
v_resetjp_4375_:
{
uint64_t v_tid_4378_; lean_object* v___x_4380_; uint8_t v_isShared_4381_; uint8_t v_isSharedCheck_4395_; 
v_tid_4378_ = lean_ctor_get_uint64(v_traceState_4365_, sizeof(void*)*1);
v_isSharedCheck_4395_ = !lean_is_exclusive(v_traceState_4365_);
if (v_isSharedCheck_4395_ == 0)
{
lean_object* v_unused_4396_; 
v_unused_4396_ = lean_ctor_get(v_traceState_4365_, 0);
lean_dec(v_unused_4396_);
v___x_4380_ = v_traceState_4365_;
v_isShared_4381_ = v_isSharedCheck_4395_;
goto v_resetjp_4379_;
}
else
{
lean_dec(v_traceState_4365_);
v___x_4380_ = lean_box(0);
v_isShared_4381_ = v_isSharedCheck_4395_;
goto v_resetjp_4379_;
}
v_resetjp_4379_:
{
lean_object* v___x_4382_; lean_object* v___x_4383_; lean_object* v___x_4384_; lean_object* v___x_4386_; 
v___x_4382_ = lean_box(0);
v___x_4383_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4383_, 0, v_ref_4321_);
lean_ctor_set(v___x_4383_, 1, v___x_4363_);
v___x_4384_ = l_Lean_PersistentArray_push___redArg(v_oldTraces_4319_, v___x_4383_);
if (v_isShared_4381_ == 0)
{
lean_ctor_set(v___x_4380_, 0, v___x_4384_);
v___x_4386_ = v___x_4380_;
goto v_reusejp_4385_;
}
else
{
lean_object* v_reuseFailAlloc_4394_; 
v_reuseFailAlloc_4394_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_4394_, 0, v___x_4384_);
lean_ctor_set_uint64(v_reuseFailAlloc_4394_, sizeof(void*)*1, v_tid_4378_);
v___x_4386_ = v_reuseFailAlloc_4394_;
goto v_reusejp_4385_;
}
v_reusejp_4385_:
{
lean_object* v___x_4388_; 
if (v_isShared_4377_ == 0)
{
lean_ctor_set(v___x_4376_, 4, v___x_4386_);
v___x_4388_ = v___x_4376_;
goto v_reusejp_4387_;
}
else
{
lean_object* v_reuseFailAlloc_4393_; 
v_reuseFailAlloc_4393_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4393_, 0, v_env_4366_);
lean_ctor_set(v_reuseFailAlloc_4393_, 1, v_nextMacroScope_4367_);
lean_ctor_set(v_reuseFailAlloc_4393_, 2, v_ngen_4368_);
lean_ctor_set(v_reuseFailAlloc_4393_, 3, v_auxDeclNGen_4369_);
lean_ctor_set(v_reuseFailAlloc_4393_, 4, v___x_4386_);
lean_ctor_set(v_reuseFailAlloc_4393_, 5, v_cache_4370_);
lean_ctor_set(v_reuseFailAlloc_4393_, 6, v_recordedDeps_4371_);
lean_ctor_set(v_reuseFailAlloc_4393_, 7, v_messages_4372_);
lean_ctor_set(v_reuseFailAlloc_4393_, 8, v_infoState_4373_);
lean_ctor_set(v_reuseFailAlloc_4393_, 9, v_snapshotTasks_4374_);
v___x_4388_ = v_reuseFailAlloc_4393_;
goto v_reusejp_4387_;
}
v_reusejp_4387_:
{
lean_object* v___x_4389_; lean_object* v___x_4391_; 
v___x_4389_ = lean_st_ref_put(v___y_4326_, v___x_4388_);
if (v_isShared_4352_ == 0)
{
lean_ctor_set(v___x_4351_, 0, v___x_4382_);
v___x_4391_ = v___x_4351_;
goto v_reusejp_4390_;
}
else
{
lean_object* v_reuseFailAlloc_4392_; 
v_reuseFailAlloc_4392_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4392_, 0, v___x_4382_);
v___x_4391_ = v_reuseFailAlloc_4392_;
goto v_reusejp_4390_;
}
v_reusejp_4390_:
{
return v___x_4391_;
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
lean_object* v_a_4402_; lean_object* v___x_4404_; uint8_t v_isShared_4405_; uint8_t v_isSharedCheck_4409_; 
lean_dec(v___x_4347_);
lean_dec_ref(v_env_4346_);
lean_dec_ref_known(v_msg_4344_, 3);
lean_dec_ref_known(v___x_4336_, 3);
lean_dec(v_ref_4321_);
lean_dec_ref(v_oldTraces_4319_);
v_a_4402_ = lean_ctor_get(v___x_4348_, 0);
v_isSharedCheck_4409_ = !lean_is_exclusive(v___x_4348_);
if (v_isSharedCheck_4409_ == 0)
{
v___x_4404_ = v___x_4348_;
v_isShared_4405_ = v_isSharedCheck_4409_;
goto v_resetjp_4403_;
}
else
{
lean_inc(v_a_4402_);
lean_dec(v___x_4348_);
v___x_4404_ = lean_box(0);
v_isShared_4405_ = v_isSharedCheck_4409_;
goto v_resetjp_4403_;
}
v_resetjp_4403_:
{
lean_object* v___x_4407_; 
if (v_isShared_4405_ == 0)
{
v___x_4407_ = v___x_4404_;
goto v_reusejp_4406_;
}
else
{
lean_object* v_reuseFailAlloc_4408_; 
v_reuseFailAlloc_4408_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4408_, 0, v_a_4402_);
v___x_4407_ = v_reuseFailAlloc_4408_;
goto v_reusejp_4406_;
}
v_reusejp_4406_:
{
return v___x_4407_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg___boxed(lean_object* v_oldTraces_4410_, lean_object* v_data_4411_, lean_object* v_ref_4412_, lean_object* v_msg_4413_, lean_object* v___y_4414_, lean_object* v___y_4415_, lean_object* v___y_4416_, lean_object* v___y_4417_, lean_object* v___y_4418_){
_start:
{
lean_object* v_res_4419_; 
v_res_4419_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg(v_oldTraces_4410_, v_data_4411_, v_ref_4412_, v_msg_4413_, v___y_4414_, v___y_4415_, v___y_4416_, v___y_4417_);
lean_dec(v___y_4417_);
lean_dec_ref(v___y_4416_);
lean_dec(v___y_4415_);
lean_dec_ref(v___y_4414_);
return v_res_4419_;
}
}
static double _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2___closed__0(void){
_start:
{
lean_object* v___x_4420_; double v___x_4421_; 
v___x_4420_ = lean_unsigned_to_nat(0u);
v___x_4421_ = lean_float_of_nat(v___x_4420_);
return v___x_4421_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2___closed__2(void){
_start:
{
lean_object* v___x_4423_; lean_object* v___x_4424_; 
v___x_4423_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2___closed__1));
v___x_4424_ = l_Lean_stringToMessageData(v___x_4423_);
return v___x_4424_;
}
}
static double _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2___closed__3(void){
_start:
{
lean_object* v___x_4425_; double v___x_4426_; 
v___x_4425_ = lean_unsigned_to_nat(1000u);
v___x_4426_ = lean_float_of_nat(v___x_4425_);
return v___x_4426_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2(lean_object* v_cls_4427_, uint8_t v_collapsed_4428_, lean_object* v_tag_4429_, lean_object* v_opts_4430_, uint8_t v_clsEnabled_4431_, lean_object* v_oldTraces_4432_, lean_object* v_msg_4433_, lean_object* v_resStartStop_4434_, lean_object* v___y_4435_, lean_object* v___y_4436_, lean_object* v___y_4437_, lean_object* v___y_4438_, lean_object* v___y_4439_, lean_object* v___y_4440_){
_start:
{
lean_object* v_fst_4442_; lean_object* v_snd_4443_; lean_object* v___y_4445_; lean_object* v___y_4446_; lean_object* v_data_4447_; lean_object* v_fst_4450_; lean_object* v_snd_4451_; lean_object* v___x_4452_; uint8_t v___x_4453_; lean_object* v___y_4455_; lean_object* v_a_4456_; uint8_t v___y_4471_; double v___y_4503_; 
v_fst_4442_ = lean_ctor_get(v_resStartStop_4434_, 0);
lean_inc(v_fst_4442_);
v_snd_4443_ = lean_ctor_get(v_resStartStop_4434_, 1);
lean_inc(v_snd_4443_);
lean_dec_ref(v_resStartStop_4434_);
v_fst_4450_ = lean_ctor_get(v_snd_4443_, 0);
lean_inc(v_fst_4450_);
v_snd_4451_ = lean_ctor_get(v_snd_4443_, 1);
lean_inc(v_snd_4451_);
lean_dec(v_snd_4443_);
v___x_4452_ = l_Lean_trace_profiler;
v___x_4453_ = l_Lean_Option_get___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__1(v_opts_4430_, v___x_4452_);
if (v___x_4453_ == 0)
{
v___y_4471_ = v___x_4453_;
goto v___jp_4470_;
}
else
{
lean_object* v___x_4508_; uint8_t v___x_4509_; 
v___x_4508_ = l_Lean_trace_profiler_useHeartbeats;
v___x_4509_ = l_Lean_Option_get___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__1(v_opts_4430_, v___x_4508_);
if (v___x_4509_ == 0)
{
lean_object* v___x_4510_; lean_object* v___x_4511_; double v___x_4512_; double v___x_4513_; double v___x_4514_; 
v___x_4510_ = l_Lean_trace_profiler_threshold;
v___x_4511_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__5(v_opts_4430_, v___x_4510_);
v___x_4512_ = lean_float_of_nat(v___x_4511_);
lean_dec(v___x_4511_);
v___x_4513_ = lean_float_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2___closed__3, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2___closed__3_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2___closed__3);
v___x_4514_ = lean_float_div(v___x_4512_, v___x_4513_);
v___y_4503_ = v___x_4514_;
goto v___jp_4502_;
}
else
{
lean_object* v___x_4515_; lean_object* v___x_4516_; double v___x_4517_; 
v___x_4515_ = l_Lean_trace_profiler_threshold;
v___x_4516_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__5(v_opts_4430_, v___x_4515_);
v___x_4517_ = lean_float_of_nat(v___x_4516_);
lean_dec(v___x_4516_);
v___y_4503_ = v___x_4517_;
goto v___jp_4502_;
}
}
v___jp_4444_:
{
lean_object* v___x_4448_; 
lean_inc(v___y_4446_);
v___x_4448_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg(v_oldTraces_4432_, v_data_4447_, v___y_4446_, v___y_4445_, v___y_4437_, v___y_4438_, v___y_4439_, v___y_4440_);
if (lean_obj_tag(v___x_4448_) == 0)
{
lean_object* v___x_4449_; 
lean_dec_ref_known(v___x_4448_, 1);
v___x_4449_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__3___redArg(v_fst_4442_);
return v___x_4449_;
}
else
{
lean_dec(v_fst_4442_);
return v___x_4448_;
}
}
v___jp_4454_:
{
uint8_t v_result_4457_; lean_object* v___x_4458_; lean_object* v___x_4459_; double v___x_4460_; lean_object* v_data_4461_; 
v_result_4457_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__4(v_fst_4442_);
v___x_4458_ = lean_box(v_result_4457_);
v___x_4459_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4459_, 0, v___x_4458_);
v___x_4460_ = lean_float_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2___closed__0, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2___closed__0);
lean_inc_ref(v_tag_4429_);
lean_inc_ref(v___x_4459_);
lean_inc(v_cls_4427_);
v_data_4461_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_4461_, 0, v_cls_4427_);
lean_ctor_set(v_data_4461_, 1, v___x_4459_);
lean_ctor_set(v_data_4461_, 2, v_tag_4429_);
lean_ctor_set_float(v_data_4461_, sizeof(void*)*3, v___x_4460_);
lean_ctor_set_float(v_data_4461_, sizeof(void*)*3 + 8, v___x_4460_);
lean_ctor_set_uint8(v_data_4461_, sizeof(void*)*3 + 16, v_collapsed_4428_);
if (v___x_4453_ == 0)
{
lean_dec_ref_known(v___x_4459_, 1);
lean_dec(v_snd_4451_);
lean_dec(v_fst_4450_);
lean_dec_ref(v_tag_4429_);
lean_dec(v_cls_4427_);
v___y_4445_ = v_a_4456_;
v___y_4446_ = v___y_4455_;
v_data_4447_ = v_data_4461_;
goto v___jp_4444_;
}
else
{
lean_object* v_data_4462_; double v___x_4463_; double v___x_4464_; 
lean_dec_ref_known(v_data_4461_, 3);
v_data_4462_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_4462_, 0, v_cls_4427_);
lean_ctor_set(v_data_4462_, 1, v___x_4459_);
lean_ctor_set(v_data_4462_, 2, v_tag_4429_);
v___x_4463_ = lean_unbox_float(v_fst_4450_);
lean_dec(v_fst_4450_);
lean_ctor_set_float(v_data_4462_, sizeof(void*)*3, v___x_4463_);
v___x_4464_ = lean_unbox_float(v_snd_4451_);
lean_dec(v_snd_4451_);
lean_ctor_set_float(v_data_4462_, sizeof(void*)*3 + 8, v___x_4464_);
lean_ctor_set_uint8(v_data_4462_, sizeof(void*)*3 + 16, v_collapsed_4428_);
v___y_4445_ = v_a_4456_;
v___y_4446_ = v___y_4455_;
v_data_4447_ = v_data_4462_;
goto v___jp_4444_;
}
}
v___jp_4465_:
{
lean_object* v_ref_4466_; lean_object* v___x_4467_; 
v_ref_4466_ = lean_ctor_get(v___y_4439_, 2);
lean_inc(v___y_4440_);
lean_inc_ref(v___y_4439_);
lean_inc(v___y_4438_);
lean_inc_ref(v___y_4437_);
lean_inc(v___y_4436_);
lean_inc_ref(v___y_4435_);
lean_inc(v_fst_4442_);
v___x_4467_ = lean_apply_8(v_msg_4433_, v_fst_4442_, v___y_4435_, v___y_4436_, v___y_4437_, v___y_4438_, v___y_4439_, v___y_4440_, lean_box(0));
if (lean_obj_tag(v___x_4467_) == 0)
{
lean_object* v_a_4468_; 
v_a_4468_ = lean_ctor_get(v___x_4467_, 0);
lean_inc(v_a_4468_);
lean_dec_ref_known(v___x_4467_, 1);
v___y_4455_ = v_ref_4466_;
v_a_4456_ = v_a_4468_;
goto v___jp_4454_;
}
else
{
lean_object* v___x_4469_; 
lean_dec_ref_known(v___x_4467_, 1);
v___x_4469_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2___closed__2, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2___closed__2_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2___closed__2);
v___y_4455_ = v_ref_4466_;
v_a_4456_ = v___x_4469_;
goto v___jp_4454_;
}
}
v___jp_4470_:
{
if (v_clsEnabled_4431_ == 0)
{
if (v___y_4471_ == 0)
{
lean_object* v___x_4472_; lean_object* v_traceState_4473_; lean_object* v_env_4474_; lean_object* v_nextMacroScope_4475_; lean_object* v_ngen_4476_; lean_object* v_auxDeclNGen_4477_; lean_object* v_cache_4478_; lean_object* v_recordedDeps_4479_; lean_object* v_messages_4480_; lean_object* v_infoState_4481_; lean_object* v_snapshotTasks_4482_; lean_object* v___x_4484_; uint8_t v_isShared_4485_; uint8_t v_isSharedCheck_4501_; 
lean_dec(v_snd_4451_);
lean_dec(v_fst_4450_);
lean_dec_ref(v_msg_4433_);
lean_dec_ref(v_tag_4429_);
lean_dec(v_cls_4427_);
v___x_4472_ = lean_st_ref_take(v___y_4440_);
v_traceState_4473_ = lean_ctor_get(v___x_4472_, 4);
v_env_4474_ = lean_ctor_get(v___x_4472_, 0);
v_nextMacroScope_4475_ = lean_ctor_get(v___x_4472_, 1);
v_ngen_4476_ = lean_ctor_get(v___x_4472_, 2);
v_auxDeclNGen_4477_ = lean_ctor_get(v___x_4472_, 3);
v_cache_4478_ = lean_ctor_get(v___x_4472_, 5);
v_recordedDeps_4479_ = lean_ctor_get(v___x_4472_, 6);
v_messages_4480_ = lean_ctor_get(v___x_4472_, 7);
v_infoState_4481_ = lean_ctor_get(v___x_4472_, 8);
v_snapshotTasks_4482_ = lean_ctor_get(v___x_4472_, 9);
v_isSharedCheck_4501_ = !lean_is_exclusive(v___x_4472_);
if (v_isSharedCheck_4501_ == 0)
{
v___x_4484_ = v___x_4472_;
v_isShared_4485_ = v_isSharedCheck_4501_;
goto v_resetjp_4483_;
}
else
{
lean_inc(v_snapshotTasks_4482_);
lean_inc(v_infoState_4481_);
lean_inc(v_messages_4480_);
lean_inc(v_recordedDeps_4479_);
lean_inc(v_cache_4478_);
lean_inc(v_traceState_4473_);
lean_inc(v_auxDeclNGen_4477_);
lean_inc(v_ngen_4476_);
lean_inc(v_nextMacroScope_4475_);
lean_inc(v_env_4474_);
lean_dec(v___x_4472_);
v___x_4484_ = lean_box(0);
v_isShared_4485_ = v_isSharedCheck_4501_;
goto v_resetjp_4483_;
}
v_resetjp_4483_:
{
uint64_t v_tid_4486_; lean_object* v_traces_4487_; lean_object* v___x_4489_; uint8_t v_isShared_4490_; uint8_t v_isSharedCheck_4500_; 
v_tid_4486_ = lean_ctor_get_uint64(v_traceState_4473_, sizeof(void*)*1);
v_traces_4487_ = lean_ctor_get(v_traceState_4473_, 0);
v_isSharedCheck_4500_ = !lean_is_exclusive(v_traceState_4473_);
if (v_isSharedCheck_4500_ == 0)
{
v___x_4489_ = v_traceState_4473_;
v_isShared_4490_ = v_isSharedCheck_4500_;
goto v_resetjp_4488_;
}
else
{
lean_inc(v_traces_4487_);
lean_dec(v_traceState_4473_);
v___x_4489_ = lean_box(0);
v_isShared_4490_ = v_isSharedCheck_4500_;
goto v_resetjp_4488_;
}
v_resetjp_4488_:
{
lean_object* v___x_4491_; lean_object* v___x_4493_; 
v___x_4491_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_4432_, v_traces_4487_);
lean_dec_ref(v_traces_4487_);
if (v_isShared_4490_ == 0)
{
lean_ctor_set(v___x_4489_, 0, v___x_4491_);
v___x_4493_ = v___x_4489_;
goto v_reusejp_4492_;
}
else
{
lean_object* v_reuseFailAlloc_4499_; 
v_reuseFailAlloc_4499_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_4499_, 0, v___x_4491_);
lean_ctor_set_uint64(v_reuseFailAlloc_4499_, sizeof(void*)*1, v_tid_4486_);
v___x_4493_ = v_reuseFailAlloc_4499_;
goto v_reusejp_4492_;
}
v_reusejp_4492_:
{
lean_object* v___x_4495_; 
if (v_isShared_4485_ == 0)
{
lean_ctor_set(v___x_4484_, 4, v___x_4493_);
v___x_4495_ = v___x_4484_;
goto v_reusejp_4494_;
}
else
{
lean_object* v_reuseFailAlloc_4498_; 
v_reuseFailAlloc_4498_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4498_, 0, v_env_4474_);
lean_ctor_set(v_reuseFailAlloc_4498_, 1, v_nextMacroScope_4475_);
lean_ctor_set(v_reuseFailAlloc_4498_, 2, v_ngen_4476_);
lean_ctor_set(v_reuseFailAlloc_4498_, 3, v_auxDeclNGen_4477_);
lean_ctor_set(v_reuseFailAlloc_4498_, 4, v___x_4493_);
lean_ctor_set(v_reuseFailAlloc_4498_, 5, v_cache_4478_);
lean_ctor_set(v_reuseFailAlloc_4498_, 6, v_recordedDeps_4479_);
lean_ctor_set(v_reuseFailAlloc_4498_, 7, v_messages_4480_);
lean_ctor_set(v_reuseFailAlloc_4498_, 8, v_infoState_4481_);
lean_ctor_set(v_reuseFailAlloc_4498_, 9, v_snapshotTasks_4482_);
v___x_4495_ = v_reuseFailAlloc_4498_;
goto v_reusejp_4494_;
}
v_reusejp_4494_:
{
lean_object* v___x_4496_; lean_object* v___x_4497_; 
v___x_4496_ = lean_st_ref_put(v___y_4440_, v___x_4495_);
v___x_4497_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__3___redArg(v_fst_4442_);
return v___x_4497_;
}
}
}
}
}
else
{
goto v___jp_4465_;
}
}
else
{
goto v___jp_4465_;
}
}
v___jp_4502_:
{
double v___x_4504_; double v___x_4505_; double v___x_4506_; uint8_t v___x_4507_; 
v___x_4504_ = lean_unbox_float(v_snd_4451_);
v___x_4505_ = lean_unbox_float(v_fst_4450_);
v___x_4506_ = lean_float_sub(v___x_4504_, v___x_4505_);
v___x_4507_ = lean_float_decLt(v___y_4503_, v___x_4506_);
v___y_4471_ = v___x_4507_;
goto v___jp_4470_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2___boxed(lean_object* v_cls_4518_, lean_object* v_collapsed_4519_, lean_object* v_tag_4520_, lean_object* v_opts_4521_, lean_object* v_clsEnabled_4522_, lean_object* v_oldTraces_4523_, lean_object* v_msg_4524_, lean_object* v_resStartStop_4525_, lean_object* v___y_4526_, lean_object* v___y_4527_, lean_object* v___y_4528_, lean_object* v___y_4529_, lean_object* v___y_4530_, lean_object* v___y_4531_, lean_object* v___y_4532_){
_start:
{
uint8_t v_collapsed_boxed_4533_; uint8_t v_clsEnabled_boxed_4534_; lean_object* v_res_4535_; 
v_collapsed_boxed_4533_ = lean_unbox(v_collapsed_4519_);
v_clsEnabled_boxed_4534_ = lean_unbox(v_clsEnabled_4522_);
v_res_4535_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2(v_cls_4518_, v_collapsed_boxed_4533_, v_tag_4520_, v_opts_4521_, v_clsEnabled_boxed_4534_, v_oldTraces_4523_, v_msg_4524_, v_resStartStop_4525_, v___y_4526_, v___y_4527_, v___y_4528_, v___y_4529_, v___y_4530_, v___y_4531_);
lean_dec(v___y_4531_);
lean_dec_ref(v___y_4530_);
lean_dec(v___y_4529_);
lean_dec_ref(v___y_4528_);
lean_dec(v___y_4527_);
lean_dec_ref(v___y_4526_);
lean_dec_ref(v_opts_4521_);
return v_res_4535_;
}
}
static double _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__1(void){
_start:
{
lean_object* v___x_4539_; double v___x_4540_; 
v___x_4539_ = lean_unsigned_to_nat(1000000000u);
v___x_4540_ = lean_float_of_nat(v___x_4539_);
return v___x_4540_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__7(void){
_start:
{
lean_object* v___x_4549_; lean_object* v___x_4550_; lean_object* v___x_4551_; 
v___x_4549_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__3));
v___x_4550_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__6));
v___x_4551_ = l_Lean_Name_append(v___x_4550_, v___x_4549_);
return v___x_4551_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg(lean_object* v_upperBound_4552_, lean_object* v___x_4553_, lean_object* v_a_4554_, lean_object* v_b_4555_, lean_object* v___y_4556_, lean_object* v___y_4557_, lean_object* v___y_4558_, lean_object* v___y_4559_, lean_object* v___y_4560_, lean_object* v___y_4561_){
_start:
{
lean_object* v_a_4564_; uint8_t v___x_4568_; 
v___x_4568_ = lean_nat_dec_lt(v_a_4554_, v_upperBound_4552_);
if (v___x_4568_ == 0)
{
lean_object* v___x_4569_; 
lean_dec(v_a_4554_);
v___x_4569_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4569_, 0, v_b_4555_);
return v___x_4569_;
}
else
{
lean_object* v___x_4570_; lean_object* v_toSignature_4571_; lean_object* v_value_4572_; lean_object* v_name_4573_; lean_object* v_params_4574_; uint8_t v_safe_4575_; lean_object* v___x_4576_; lean_object* v___x_4577_; 
lean_dec_ref(v_b_4555_);
v___x_4570_ = lean_array_fget_borrowed(v___x_4553_, v_a_4554_);
v_toSignature_4571_ = lean_ctor_get(v___x_4570_, 0);
v_value_4572_ = lean_ctor_get(v___x_4570_, 1);
v_name_4573_ = lean_ctor_get(v_toSignature_4571_, 0);
v_params_4574_ = lean_ctor_get(v_toSignature_4571_, 3);
v_safe_4575_ = lean_ctor_get_uint8(v_toSignature_4571_, sizeof(void*)*4);
v___x_4576_ = lean_box(0);
v___x_4577_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__0));
if (v_safe_4575_ == 0)
{
v_a_4564_ = v___x_4577_;
goto v___jp_4563_;
}
else
{
lean_object* v___f_4578_; lean_object* v___x_4579_; 
lean_inc(v_name_4573_);
v___f_4578_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___lam__0___boxed), 9, 1);
lean_closure_set(v___f_4578_, 0, v_name_4573_);
v___x_4579_ = l_Lean_Compiler_LCNF_UnreachableBranches_getFunVal___redArg(v_a_4554_, v___y_4557_);
if (lean_obj_tag(v___x_4579_) == 0)
{
lean_object* v_a_4580_; lean_object* v___y_4582_; lean_object* v_decls_4612_; lean_object* v___x_4613_; lean_object* v___x_4614_; lean_object* v___x_4615_; lean_object* v___y_4617_; uint8_t v___y_4618_; lean_object* v___y_4619_; lean_object* v___y_4620_; lean_object* v___y_4621_; lean_object* v___y_4622_; lean_object* v_a_4623_; lean_object* v___y_4636_; uint8_t v___y_4637_; lean_object* v___y_4638_; lean_object* v___y_4639_; lean_object* v___y_4640_; lean_object* v___y_4641_; lean_object* v_a_4642_; uint8_t v___y_4652_; lean_object* v___y_4653_; lean_object* v___y_4654_; lean_object* v___y_4655_; lean_object* v___y_4656_; uint8_t v___x_4722_; 
v_a_4580_ = lean_ctor_get(v___x_4579_, 0);
lean_inc(v_a_4580_);
lean_dec_ref_known(v___x_4579_, 1);
v_decls_4612_ = lean_ctor_get(v___y_4556_, 0);
v___x_4613_ = lean_unsigned_to_nat(0u);
v___x_4614_ = lean_array_get_size(v_params_4574_);
lean_inc(v_a_4554_);
lean_inc_ref(v_decls_4612_);
v___x_4615_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4615_, 0, v_decls_4612_);
lean_ctor_set(v___x_4615_, 1, v_a_4554_);
v___x_4722_ = lean_nat_dec_lt(v___x_4613_, v___x_4614_);
if (v___x_4722_ == 0)
{
goto v___jp_4705_;
}
else
{
size_t v___x_4723_; size_t v___x_4724_; lean_object* v___x_4725_; 
v___x_4723_ = ((size_t)0ULL);
v___x_4724_ = lean_usize_of_nat(v___x_4614_);
v___x_4725_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__7___redArg(v_params_4574_, v___x_4723_, v___x_4724_, v___x_4576_, v___x_4615_, v___y_4557_, v___y_4561_);
if (lean_obj_tag(v___x_4725_) == 0)
{
lean_dec_ref_known(v___x_4725_, 1);
goto v___jp_4705_;
}
else
{
lean_object* v_a_4726_; lean_object* v___x_4728_; uint8_t v_isShared_4729_; uint8_t v_isSharedCheck_4733_; 
lean_dec_ref_known(v___x_4615_, 2);
lean_dec(v_a_4580_);
lean_dec_ref(v___f_4578_);
lean_dec(v_a_4554_);
v_a_4726_ = lean_ctor_get(v___x_4725_, 0);
v_isSharedCheck_4733_ = !lean_is_exclusive(v___x_4725_);
if (v_isSharedCheck_4733_ == 0)
{
v___x_4728_ = v___x_4725_;
v_isShared_4729_ = v_isSharedCheck_4733_;
goto v_resetjp_4727_;
}
else
{
lean_inc(v_a_4726_);
lean_dec(v___x_4725_);
v___x_4728_ = lean_box(0);
v_isShared_4729_ = v_isSharedCheck_4733_;
goto v_resetjp_4727_;
}
v_resetjp_4727_:
{
lean_object* v___x_4731_; 
if (v_isShared_4729_ == 0)
{
v___x_4731_ = v___x_4728_;
goto v_reusejp_4730_;
}
else
{
lean_object* v_reuseFailAlloc_4732_; 
v_reuseFailAlloc_4732_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4732_, 0, v_a_4726_);
v___x_4731_ = v_reuseFailAlloc_4732_;
goto v_reusejp_4730_;
}
v_reusejp_4730_:
{
return v___x_4731_;
}
}
}
}
v___jp_4581_:
{
if (lean_obj_tag(v___y_4582_) == 0)
{
lean_object* v___x_4583_; 
lean_dec_ref_known(v___y_4582_, 1);
v___x_4583_ = l_Lean_Compiler_LCNF_UnreachableBranches_getFunVal___redArg(v_a_4554_, v___y_4557_);
if (lean_obj_tag(v___x_4583_) == 0)
{
lean_object* v_a_4584_; lean_object* v___x_4586_; uint8_t v_isShared_4587_; uint8_t v_isSharedCheck_4595_; 
v_a_4584_ = lean_ctor_get(v___x_4583_, 0);
v_isSharedCheck_4595_ = !lean_is_exclusive(v___x_4583_);
if (v_isSharedCheck_4595_ == 0)
{
v___x_4586_ = v___x_4583_;
v_isShared_4587_ = v_isSharedCheck_4595_;
goto v_resetjp_4585_;
}
else
{
lean_inc(v_a_4584_);
lean_dec(v___x_4583_);
v___x_4586_ = lean_box(0);
v_isShared_4587_ = v_isSharedCheck_4595_;
goto v_resetjp_4585_;
}
v_resetjp_4585_:
{
uint8_t v___x_4588_; 
v___x_4588_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_beq(v_a_4580_, v_a_4584_);
lean_dec(v_a_4584_);
lean_dec(v_a_4580_);
if (v___x_4588_ == 0)
{
lean_object* v___x_4589_; lean_object* v___x_4590_; lean_object* v___x_4591_; lean_object* v___x_4593_; 
lean_dec(v_a_4554_);
v___x_4589_ = lean_box(v___x_4568_);
v___x_4590_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4590_, 0, v___x_4589_);
v___x_4591_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4591_, 0, v___x_4590_);
lean_ctor_set(v___x_4591_, 1, v___x_4576_);
if (v_isShared_4587_ == 0)
{
lean_ctor_set(v___x_4586_, 0, v___x_4591_);
v___x_4593_ = v___x_4586_;
goto v_reusejp_4592_;
}
else
{
lean_object* v_reuseFailAlloc_4594_; 
v_reuseFailAlloc_4594_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4594_, 0, v___x_4591_);
v___x_4593_ = v_reuseFailAlloc_4594_;
goto v_reusejp_4592_;
}
v_reusejp_4592_:
{
return v___x_4593_;
}
}
else
{
lean_del_object(v___x_4586_);
v_a_4564_ = v___x_4577_;
goto v___jp_4563_;
}
}
}
else
{
lean_object* v_a_4596_; lean_object* v___x_4598_; uint8_t v_isShared_4599_; uint8_t v_isSharedCheck_4603_; 
lean_dec(v_a_4580_);
lean_dec(v_a_4554_);
v_a_4596_ = lean_ctor_get(v___x_4583_, 0);
v_isSharedCheck_4603_ = !lean_is_exclusive(v___x_4583_);
if (v_isSharedCheck_4603_ == 0)
{
v___x_4598_ = v___x_4583_;
v_isShared_4599_ = v_isSharedCheck_4603_;
goto v_resetjp_4597_;
}
else
{
lean_inc(v_a_4596_);
lean_dec(v___x_4583_);
v___x_4598_ = lean_box(0);
v_isShared_4599_ = v_isSharedCheck_4603_;
goto v_resetjp_4597_;
}
v_resetjp_4597_:
{
lean_object* v___x_4601_; 
if (v_isShared_4599_ == 0)
{
v___x_4601_ = v___x_4598_;
goto v_reusejp_4600_;
}
else
{
lean_object* v_reuseFailAlloc_4602_; 
v_reuseFailAlloc_4602_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4602_, 0, v_a_4596_);
v___x_4601_ = v_reuseFailAlloc_4602_;
goto v_reusejp_4600_;
}
v_reusejp_4600_:
{
return v___x_4601_;
}
}
}
}
else
{
lean_object* v_a_4604_; lean_object* v___x_4606_; uint8_t v_isShared_4607_; uint8_t v_isSharedCheck_4611_; 
lean_dec(v_a_4580_);
lean_dec(v_a_4554_);
v_a_4604_ = lean_ctor_get(v___y_4582_, 0);
v_isSharedCheck_4611_ = !lean_is_exclusive(v___y_4582_);
if (v_isSharedCheck_4611_ == 0)
{
v___x_4606_ = v___y_4582_;
v_isShared_4607_ = v_isSharedCheck_4611_;
goto v_resetjp_4605_;
}
else
{
lean_inc(v_a_4604_);
lean_dec(v___y_4582_);
v___x_4606_ = lean_box(0);
v_isShared_4607_ = v_isSharedCheck_4611_;
goto v_resetjp_4605_;
}
v_resetjp_4605_:
{
lean_object* v___x_4609_; 
if (v_isShared_4607_ == 0)
{
v___x_4609_ = v___x_4606_;
goto v_reusejp_4608_;
}
else
{
lean_object* v_reuseFailAlloc_4610_; 
v_reuseFailAlloc_4610_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4610_, 0, v_a_4604_);
v___x_4609_ = v_reuseFailAlloc_4610_;
goto v_reusejp_4608_;
}
v_reusejp_4608_:
{
return v___x_4609_;
}
}
}
}
v___jp_4616_:
{
lean_object* v___x_4624_; double v___x_4625_; double v___x_4626_; double v___x_4627_; double v___x_4628_; double v___x_4629_; lean_object* v___x_4630_; lean_object* v___x_4631_; lean_object* v___x_4632_; lean_object* v___x_4633_; lean_object* v___x_4634_; 
v___x_4624_ = lean_io_mono_nanos_now();
v___x_4625_ = lean_float_of_nat(v___y_4621_);
lean_dec(v___y_4621_);
v___x_4626_ = lean_float_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__1, &l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__1_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__1);
v___x_4627_ = lean_float_div(v___x_4625_, v___x_4626_);
v___x_4628_ = lean_float_of_nat(v___x_4624_);
lean_dec(v___x_4624_);
v___x_4629_ = lean_float_div(v___x_4628_, v___x_4626_);
v___x_4630_ = lean_box_float(v___x_4627_);
v___x_4631_ = lean_box_float(v___x_4629_);
v___x_4632_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4632_, 0, v___x_4630_);
lean_ctor_set(v___x_4632_, 1, v___x_4631_);
v___x_4633_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4633_, 0, v_a_4623_);
lean_ctor_set(v___x_4633_, 1, v___x_4632_);
lean_inc_ref(v___y_4619_);
lean_inc(v___y_4622_);
v___x_4634_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2(v___y_4622_, v___x_4568_, v___y_4619_, v___y_4620_, v___y_4618_, v___y_4617_, v___f_4578_, v___x_4633_, v___x_4615_, v___y_4557_, v___y_4558_, v___y_4559_, v___y_4560_, v___y_4561_);
lean_dec_ref_known(v___x_4615_, 2);
v___y_4582_ = v___x_4634_;
goto v___jp_4581_;
}
v___jp_4635_:
{
lean_object* v___x_4643_; double v___x_4644_; double v___x_4645_; lean_object* v___x_4646_; lean_object* v___x_4647_; lean_object* v___x_4648_; lean_object* v___x_4649_; lean_object* v___x_4650_; 
v___x_4643_ = lean_io_get_num_heartbeats();
v___x_4644_ = lean_float_of_nat(v___y_4638_);
lean_dec(v___y_4638_);
v___x_4645_ = lean_float_of_nat(v___x_4643_);
lean_dec(v___x_4643_);
v___x_4646_ = lean_box_float(v___x_4644_);
v___x_4647_ = lean_box_float(v___x_4645_);
v___x_4648_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4648_, 0, v___x_4646_);
lean_ctor_set(v___x_4648_, 1, v___x_4647_);
v___x_4649_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4649_, 0, v_a_4642_);
lean_ctor_set(v___x_4649_, 1, v___x_4648_);
lean_inc_ref(v___y_4639_);
lean_inc(v___y_4641_);
v___x_4650_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2(v___y_4641_, v___x_4568_, v___y_4639_, v___y_4640_, v___y_4637_, v___y_4636_, v___f_4578_, v___x_4649_, v___x_4615_, v___y_4557_, v___y_4558_, v___y_4559_, v___y_4560_, v___y_4561_);
lean_dec_ref_known(v___x_4615_, 2);
v___y_4582_ = v___x_4650_;
goto v___jp_4581_;
}
v___jp_4651_:
{
lean_object* v___x_4657_; 
v___x_4657_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0___redArg(v___y_4561_);
if (lean_obj_tag(v___x_4657_) == 0)
{
lean_object* v_a_4658_; lean_object* v___x_4659_; uint8_t v___x_4660_; 
v_a_4658_ = lean_ctor_get(v___x_4657_, 0);
lean_inc(v_a_4658_);
lean_dec_ref_known(v___x_4657_, 1);
v___x_4659_ = l_Lean_trace_profiler_useHeartbeats;
v___x_4660_ = l_Lean_Option_get___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__1(v___y_4655_, v___x_4659_);
if (v___x_4660_ == 0)
{
lean_object* v___x_4661_; lean_object* v___x_4662_; 
v___x_4661_ = lean_io_mono_nanos_now();
v___x_4662_ = l_Lean_Compiler_LCNF_UnreachableBranches_interpCode(v___y_4653_, v___x_4615_, v___y_4557_, v___y_4558_, v___y_4559_, v___y_4560_, v___y_4561_);
if (lean_obj_tag(v___x_4662_) == 0)
{
lean_object* v_a_4663_; lean_object* v___x_4665_; uint8_t v_isShared_4666_; uint8_t v_isSharedCheck_4670_; 
v_a_4663_ = lean_ctor_get(v___x_4662_, 0);
v_isSharedCheck_4670_ = !lean_is_exclusive(v___x_4662_);
if (v_isSharedCheck_4670_ == 0)
{
v___x_4665_ = v___x_4662_;
v_isShared_4666_ = v_isSharedCheck_4670_;
goto v_resetjp_4664_;
}
else
{
lean_inc(v_a_4663_);
lean_dec(v___x_4662_);
v___x_4665_ = lean_box(0);
v_isShared_4666_ = v_isSharedCheck_4670_;
goto v_resetjp_4664_;
}
v_resetjp_4664_:
{
lean_object* v___x_4668_; 
if (v_isShared_4666_ == 0)
{
lean_ctor_set_tag(v___x_4665_, 1);
v___x_4668_ = v___x_4665_;
goto v_reusejp_4667_;
}
else
{
lean_object* v_reuseFailAlloc_4669_; 
v_reuseFailAlloc_4669_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4669_, 0, v_a_4663_);
v___x_4668_ = v_reuseFailAlloc_4669_;
goto v_reusejp_4667_;
}
v_reusejp_4667_:
{
v___y_4617_ = v_a_4658_;
v___y_4618_ = v___y_4652_;
v___y_4619_ = v___y_4654_;
v___y_4620_ = v___y_4655_;
v___y_4621_ = v___x_4661_;
v___y_4622_ = v___y_4656_;
v_a_4623_ = v___x_4668_;
goto v___jp_4616_;
}
}
}
else
{
lean_object* v_a_4671_; lean_object* v___x_4673_; uint8_t v_isShared_4674_; uint8_t v_isSharedCheck_4678_; 
v_a_4671_ = lean_ctor_get(v___x_4662_, 0);
v_isSharedCheck_4678_ = !lean_is_exclusive(v___x_4662_);
if (v_isSharedCheck_4678_ == 0)
{
v___x_4673_ = v___x_4662_;
v_isShared_4674_ = v_isSharedCheck_4678_;
goto v_resetjp_4672_;
}
else
{
lean_inc(v_a_4671_);
lean_dec(v___x_4662_);
v___x_4673_ = lean_box(0);
v_isShared_4674_ = v_isSharedCheck_4678_;
goto v_resetjp_4672_;
}
v_resetjp_4672_:
{
lean_object* v___x_4676_; 
if (v_isShared_4674_ == 0)
{
lean_ctor_set_tag(v___x_4673_, 0);
v___x_4676_ = v___x_4673_;
goto v_reusejp_4675_;
}
else
{
lean_object* v_reuseFailAlloc_4677_; 
v_reuseFailAlloc_4677_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4677_, 0, v_a_4671_);
v___x_4676_ = v_reuseFailAlloc_4677_;
goto v_reusejp_4675_;
}
v_reusejp_4675_:
{
v___y_4617_ = v_a_4658_;
v___y_4618_ = v___y_4652_;
v___y_4619_ = v___y_4654_;
v___y_4620_ = v___y_4655_;
v___y_4621_ = v___x_4661_;
v___y_4622_ = v___y_4656_;
v_a_4623_ = v___x_4676_;
goto v___jp_4616_;
}
}
}
}
else
{
lean_object* v___x_4679_; lean_object* v___x_4680_; 
v___x_4679_ = lean_io_get_num_heartbeats();
v___x_4680_ = l_Lean_Compiler_LCNF_UnreachableBranches_interpCode(v___y_4653_, v___x_4615_, v___y_4557_, v___y_4558_, v___y_4559_, v___y_4560_, v___y_4561_);
if (lean_obj_tag(v___x_4680_) == 0)
{
lean_object* v_a_4681_; lean_object* v___x_4683_; uint8_t v_isShared_4684_; uint8_t v_isSharedCheck_4688_; 
v_a_4681_ = lean_ctor_get(v___x_4680_, 0);
v_isSharedCheck_4688_ = !lean_is_exclusive(v___x_4680_);
if (v_isSharedCheck_4688_ == 0)
{
v___x_4683_ = v___x_4680_;
v_isShared_4684_ = v_isSharedCheck_4688_;
goto v_resetjp_4682_;
}
else
{
lean_inc(v_a_4681_);
lean_dec(v___x_4680_);
v___x_4683_ = lean_box(0);
v_isShared_4684_ = v_isSharedCheck_4688_;
goto v_resetjp_4682_;
}
v_resetjp_4682_:
{
lean_object* v___x_4686_; 
if (v_isShared_4684_ == 0)
{
lean_ctor_set_tag(v___x_4683_, 1);
v___x_4686_ = v___x_4683_;
goto v_reusejp_4685_;
}
else
{
lean_object* v_reuseFailAlloc_4687_; 
v_reuseFailAlloc_4687_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4687_, 0, v_a_4681_);
v___x_4686_ = v_reuseFailAlloc_4687_;
goto v_reusejp_4685_;
}
v_reusejp_4685_:
{
v___y_4636_ = v_a_4658_;
v___y_4637_ = v___y_4652_;
v___y_4638_ = v___x_4679_;
v___y_4639_ = v___y_4654_;
v___y_4640_ = v___y_4655_;
v___y_4641_ = v___y_4656_;
v_a_4642_ = v___x_4686_;
goto v___jp_4635_;
}
}
}
else
{
lean_object* v_a_4689_; lean_object* v___x_4691_; uint8_t v_isShared_4692_; uint8_t v_isSharedCheck_4696_; 
v_a_4689_ = lean_ctor_get(v___x_4680_, 0);
v_isSharedCheck_4696_ = !lean_is_exclusive(v___x_4680_);
if (v_isSharedCheck_4696_ == 0)
{
v___x_4691_ = v___x_4680_;
v_isShared_4692_ = v_isSharedCheck_4696_;
goto v_resetjp_4690_;
}
else
{
lean_inc(v_a_4689_);
lean_dec(v___x_4680_);
v___x_4691_ = lean_box(0);
v_isShared_4692_ = v_isSharedCheck_4696_;
goto v_resetjp_4690_;
}
v_resetjp_4690_:
{
lean_object* v___x_4694_; 
if (v_isShared_4692_ == 0)
{
lean_ctor_set_tag(v___x_4691_, 0);
v___x_4694_ = v___x_4691_;
goto v_reusejp_4693_;
}
else
{
lean_object* v_reuseFailAlloc_4695_; 
v_reuseFailAlloc_4695_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4695_, 0, v_a_4689_);
v___x_4694_ = v_reuseFailAlloc_4695_;
goto v_reusejp_4693_;
}
v_reusejp_4693_:
{
v___y_4636_ = v_a_4658_;
v___y_4637_ = v___y_4652_;
v___y_4638_ = v___x_4679_;
v___y_4639_ = v___y_4654_;
v___y_4640_ = v___y_4655_;
v___y_4641_ = v___y_4656_;
v_a_4642_ = v___x_4694_;
goto v___jp_4635_;
}
}
}
}
}
else
{
lean_object* v_a_4697_; lean_object* v___x_4699_; uint8_t v_isShared_4700_; uint8_t v_isSharedCheck_4704_; 
lean_dec_ref(v___y_4653_);
lean_dec_ref_known(v___x_4615_, 2);
lean_dec(v_a_4580_);
lean_dec_ref(v___f_4578_);
lean_dec(v_a_4554_);
v_a_4697_ = lean_ctor_get(v___x_4657_, 0);
v_isSharedCheck_4704_ = !lean_is_exclusive(v___x_4657_);
if (v_isSharedCheck_4704_ == 0)
{
v___x_4699_ = v___x_4657_;
v_isShared_4700_ = v_isSharedCheck_4704_;
goto v_resetjp_4698_;
}
else
{
lean_inc(v_a_4697_);
lean_dec(v___x_4657_);
v___x_4699_ = lean_box(0);
v_isShared_4700_ = v_isSharedCheck_4704_;
goto v_resetjp_4698_;
}
v_resetjp_4698_:
{
lean_object* v___x_4702_; 
if (v_isShared_4700_ == 0)
{
v___x_4702_ = v___x_4699_;
goto v_reusejp_4701_;
}
else
{
lean_object* v_reuseFailAlloc_4703_; 
v_reuseFailAlloc_4703_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4703_, 0, v_a_4697_);
v___x_4702_ = v_reuseFailAlloc_4703_;
goto v_reusejp_4701_;
}
v_reusejp_4701_:
{
return v___x_4702_;
}
}
}
}
v___jp_4705_:
{
if (lean_obj_tag(v_value_4572_) == 0)
{
lean_object* v_toCold_4706_; lean_object* v_options_4707_; uint8_t v_hasTrace_4708_; 
v_toCold_4706_ = lean_ctor_get(v___y_4560_, 0);
v_options_4707_ = lean_ctor_get(v_toCold_4706_, 2);
v_hasTrace_4708_ = lean_ctor_get_uint8(v_options_4707_, sizeof(void*)*1);
if (v_hasTrace_4708_ == 0)
{
lean_object* v_code_4709_; lean_object* v___x_4710_; 
lean_dec_ref(v___f_4578_);
v_code_4709_ = lean_ctor_get(v_value_4572_, 0);
lean_inc_ref(v_code_4709_);
v___x_4710_ = l_Lean_Compiler_LCNF_UnreachableBranches_interpCode(v_code_4709_, v___x_4615_, v___y_4557_, v___y_4558_, v___y_4559_, v___y_4560_, v___y_4561_);
lean_dec_ref_known(v___x_4615_, 2);
v___y_4582_ = v___x_4710_;
goto v___jp_4581_;
}
else
{
lean_object* v_code_4711_; lean_object* v_inheritedTraceOptions_4712_; lean_object* v___x_4713_; lean_object* v___x_4714_; lean_object* v___x_4715_; uint8_t v___x_4716_; 
v_code_4711_ = lean_ctor_get(v_value_4572_, 0);
v_inheritedTraceOptions_4712_ = lean_ctor_get(v_toCold_4706_, 11);
v___x_4713_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__3));
v___x_4714_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__4));
v___x_4715_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__7, &l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__7_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__7);
v___x_4716_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4712_, v_options_4707_, v___x_4715_);
if (v___x_4716_ == 0)
{
lean_object* v___x_4717_; uint8_t v___x_4718_; 
v___x_4717_ = l_Lean_trace_profiler;
v___x_4718_ = l_Lean_Option_get___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__1(v_options_4707_, v___x_4717_);
if (v___x_4718_ == 0)
{
lean_object* v___x_4719_; 
lean_dec_ref(v___f_4578_);
lean_inc_ref(v_code_4711_);
v___x_4719_ = l_Lean_Compiler_LCNF_UnreachableBranches_interpCode(v_code_4711_, v___x_4615_, v___y_4557_, v___y_4558_, v___y_4559_, v___y_4560_, v___y_4561_);
lean_dec_ref_known(v___x_4615_, 2);
v___y_4582_ = v___x_4719_;
goto v___jp_4581_;
}
else
{
lean_inc_ref(v_code_4711_);
v___y_4652_ = v___x_4716_;
v___y_4653_ = v_code_4711_;
v___y_4654_ = v___x_4714_;
v___y_4655_ = v_options_4707_;
v___y_4656_ = v___x_4713_;
goto v___jp_4651_;
}
}
else
{
lean_inc_ref(v_code_4711_);
v___y_4652_ = v___x_4716_;
v___y_4653_ = v_code_4711_;
v___y_4654_ = v___x_4714_;
v___y_4655_ = v_options_4707_;
v___y_4656_ = v___x_4713_;
goto v___jp_4651_;
}
}
}
else
{
lean_object* v___x_4720_; lean_object* v___x_4721_; 
lean_dec_ref(v___f_4578_);
v___x_4720_ = lean_box(1);
v___x_4721_ = l_Lean_Compiler_LCNF_UnreachableBranches_updateCurrFnSummary___redArg(v___x_4720_, v___x_4615_, v___y_4557_, v___y_4561_);
lean_dec_ref_known(v___x_4615_, 2);
v___y_4582_ = v___x_4721_;
goto v___jp_4581_;
}
}
}
else
{
lean_object* v_a_4734_; lean_object* v___x_4736_; uint8_t v_isShared_4737_; uint8_t v_isSharedCheck_4741_; 
lean_dec_ref(v___f_4578_);
lean_dec(v_a_4554_);
v_a_4734_ = lean_ctor_get(v___x_4579_, 0);
v_isSharedCheck_4741_ = !lean_is_exclusive(v___x_4579_);
if (v_isSharedCheck_4741_ == 0)
{
v___x_4736_ = v___x_4579_;
v_isShared_4737_ = v_isSharedCheck_4741_;
goto v_resetjp_4735_;
}
else
{
lean_inc(v_a_4734_);
lean_dec(v___x_4579_);
v___x_4736_ = lean_box(0);
v_isShared_4737_ = v_isSharedCheck_4741_;
goto v_resetjp_4735_;
}
v_resetjp_4735_:
{
lean_object* v___x_4739_; 
if (v_isShared_4737_ == 0)
{
v___x_4739_ = v___x_4736_;
goto v_reusejp_4738_;
}
else
{
lean_object* v_reuseFailAlloc_4740_; 
v_reuseFailAlloc_4740_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4740_, 0, v_a_4734_);
v___x_4739_ = v_reuseFailAlloc_4740_;
goto v_reusejp_4738_;
}
v_reusejp_4738_:
{
return v___x_4739_;
}
}
}
}
}
v___jp_4563_:
{
lean_object* v___x_4565_; lean_object* v___x_4566_; 
v___x_4565_ = lean_unsigned_to_nat(1u);
v___x_4566_ = lean_nat_add(v_a_4554_, v___x_4565_);
lean_dec(v_a_4554_);
lean_inc_ref(v_a_4564_);
v_a_4554_ = v___x_4566_;
v_b_4555_ = v_a_4564_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___boxed(lean_object* v_upperBound_4742_, lean_object* v___x_4743_, lean_object* v_a_4744_, lean_object* v_b_4745_, lean_object* v___y_4746_, lean_object* v___y_4747_, lean_object* v___y_4748_, lean_object* v___y_4749_, lean_object* v___y_4750_, lean_object* v___y_4751_, lean_object* v___y_4752_){
_start:
{
lean_object* v_res_4753_; 
v_res_4753_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg(v_upperBound_4742_, v___x_4743_, v_a_4744_, v_b_4745_, v___y_4746_, v___y_4747_, v___y_4748_, v___y_4749_, v___y_4750_, v___y_4751_);
lean_dec(v___y_4751_);
lean_dec_ref(v___y_4750_);
lean_dec(v___y_4749_);
lean_dec_ref(v___y_4748_);
lean_dec(v___y_4747_);
lean_dec_ref(v___y_4746_);
lean_dec_ref(v___x_4743_);
lean_dec(v_upperBound_4742_);
return v_res_4753_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_inferStep(lean_object* v_a_4754_, lean_object* v_a_4755_, lean_object* v_a_4756_, lean_object* v_a_4757_, lean_object* v_a_4758_, lean_object* v_a_4759_){
_start:
{
lean_object* v_decls_4761_; lean_object* v___x_4762_; lean_object* v___x_4763_; lean_object* v___x_4764_; lean_object* v___x_4765_; 
v_decls_4761_ = lean_ctor_get(v_a_4754_, 0);
v___x_4762_ = lean_array_get_size(v_decls_4761_);
v___x_4763_ = lean_unsigned_to_nat(0u);
v___x_4764_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__0));
v___x_4765_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg(v___x_4762_, v_decls_4761_, v___x_4763_, v___x_4764_, v_a_4754_, v_a_4755_, v_a_4756_, v_a_4757_, v_a_4758_, v_a_4759_);
if (lean_obj_tag(v___x_4765_) == 0)
{
lean_object* v_a_4766_; lean_object* v___x_4768_; uint8_t v_isShared_4769_; uint8_t v_isSharedCheck_4780_; 
v_a_4766_ = lean_ctor_get(v___x_4765_, 0);
v_isSharedCheck_4780_ = !lean_is_exclusive(v___x_4765_);
if (v_isSharedCheck_4780_ == 0)
{
v___x_4768_ = v___x_4765_;
v_isShared_4769_ = v_isSharedCheck_4780_;
goto v_resetjp_4767_;
}
else
{
lean_inc(v_a_4766_);
lean_dec(v___x_4765_);
v___x_4768_ = lean_box(0);
v_isShared_4769_ = v_isSharedCheck_4780_;
goto v_resetjp_4767_;
}
v_resetjp_4767_:
{
lean_object* v_fst_4770_; 
v_fst_4770_ = lean_ctor_get(v_a_4766_, 0);
lean_inc(v_fst_4770_);
lean_dec(v_a_4766_);
if (lean_obj_tag(v_fst_4770_) == 0)
{
uint8_t v___x_4771_; lean_object* v___x_4772_; lean_object* v___x_4774_; 
v___x_4771_ = 0;
v___x_4772_ = lean_box(v___x_4771_);
if (v_isShared_4769_ == 0)
{
lean_ctor_set(v___x_4768_, 0, v___x_4772_);
v___x_4774_ = v___x_4768_;
goto v_reusejp_4773_;
}
else
{
lean_object* v_reuseFailAlloc_4775_; 
v_reuseFailAlloc_4775_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4775_, 0, v___x_4772_);
v___x_4774_ = v_reuseFailAlloc_4775_;
goto v_reusejp_4773_;
}
v_reusejp_4773_:
{
return v___x_4774_;
}
}
else
{
lean_object* v_val_4776_; lean_object* v___x_4778_; 
v_val_4776_ = lean_ctor_get(v_fst_4770_, 0);
lean_inc(v_val_4776_);
lean_dec_ref_known(v_fst_4770_, 1);
if (v_isShared_4769_ == 0)
{
lean_ctor_set(v___x_4768_, 0, v_val_4776_);
v___x_4778_ = v___x_4768_;
goto v_reusejp_4777_;
}
else
{
lean_object* v_reuseFailAlloc_4779_; 
v_reuseFailAlloc_4779_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4779_, 0, v_val_4776_);
v___x_4778_ = v_reuseFailAlloc_4779_;
goto v_reusejp_4777_;
}
v_reusejp_4777_:
{
return v___x_4778_;
}
}
}
}
else
{
lean_object* v_a_4781_; lean_object* v___x_4783_; uint8_t v_isShared_4784_; uint8_t v_isSharedCheck_4788_; 
v_a_4781_ = lean_ctor_get(v___x_4765_, 0);
v_isSharedCheck_4788_ = !lean_is_exclusive(v___x_4765_);
if (v_isSharedCheck_4788_ == 0)
{
v___x_4783_ = v___x_4765_;
v_isShared_4784_ = v_isSharedCheck_4788_;
goto v_resetjp_4782_;
}
else
{
lean_inc(v_a_4781_);
lean_dec(v___x_4765_);
v___x_4783_ = lean_box(0);
v_isShared_4784_ = v_isSharedCheck_4788_;
goto v_resetjp_4782_;
}
v_resetjp_4782_:
{
lean_object* v___x_4786_; 
if (v_isShared_4784_ == 0)
{
v___x_4786_ = v___x_4783_;
goto v_reusejp_4785_;
}
else
{
lean_object* v_reuseFailAlloc_4787_; 
v_reuseFailAlloc_4787_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4787_, 0, v_a_4781_);
v___x_4786_ = v_reuseFailAlloc_4787_;
goto v_reusejp_4785_;
}
v_reusejp_4785_:
{
return v___x_4786_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_inferStep___boxed(lean_object* v_a_4789_, lean_object* v_a_4790_, lean_object* v_a_4791_, lean_object* v_a_4792_, lean_object* v_a_4793_, lean_object* v_a_4794_, lean_object* v_a_4795_){
_start:
{
lean_object* v_res_4796_; 
v_res_4796_ = l_Lean_Compiler_LCNF_UnreachableBranches_inferStep(v_a_4789_, v_a_4790_, v_a_4791_, v_a_4792_, v_a_4793_, v_a_4794_);
lean_dec(v_a_4794_);
lean_dec_ref(v_a_4793_);
lean_dec(v_a_4792_);
lean_dec_ref(v_a_4791_);
lean_dec(v_a_4790_);
lean_dec_ref(v_a_4789_);
return v_res_4796_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__3(lean_object* v_00_u03b1_4797_, lean_object* v_x_4798_, lean_object* v___y_4799_, lean_object* v___y_4800_, lean_object* v___y_4801_, lean_object* v___y_4802_, lean_object* v___y_4803_, lean_object* v___y_4804_){
_start:
{
lean_object* v___x_4806_; 
v___x_4806_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__3___redArg(v_x_4798_);
return v___x_4806_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__3___boxed(lean_object* v_00_u03b1_4807_, lean_object* v_x_4808_, lean_object* v___y_4809_, lean_object* v___y_4810_, lean_object* v___y_4811_, lean_object* v___y_4812_, lean_object* v___y_4813_, lean_object* v___y_4814_, lean_object* v___y_4815_){
_start:
{
lean_object* v_res_4816_; 
v_res_4816_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__3(v_00_u03b1_4807_, v_x_4808_, v___y_4809_, v___y_4810_, v___y_4811_, v___y_4812_, v___y_4813_, v___y_4814_);
lean_dec(v___y_4814_);
lean_dec_ref(v___y_4813_);
lean_dec(v___y_4812_);
lean_dec_ref(v___y_4811_);
lean_dec(v___y_4810_);
lean_dec_ref(v___y_4809_);
return v_res_4816_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3(lean_object* v_upperBound_4817_, lean_object* v___x_4818_, lean_object* v_inst_4819_, lean_object* v_R_4820_, lean_object* v_a_4821_, lean_object* v_b_4822_, lean_object* v_c_4823_, lean_object* v___y_4824_, lean_object* v___y_4825_, lean_object* v___y_4826_, lean_object* v___y_4827_, lean_object* v___y_4828_, lean_object* v___y_4829_){
_start:
{
lean_object* v___x_4831_; 
v___x_4831_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg(v_upperBound_4817_, v___x_4818_, v_a_4821_, v_b_4822_, v___y_4824_, v___y_4825_, v___y_4826_, v___y_4827_, v___y_4828_, v___y_4829_);
return v___x_4831_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___boxed(lean_object* v_upperBound_4832_, lean_object* v___x_4833_, lean_object* v_inst_4834_, lean_object* v_R_4835_, lean_object* v_a_4836_, lean_object* v_b_4837_, lean_object* v_c_4838_, lean_object* v___y_4839_, lean_object* v___y_4840_, lean_object* v___y_4841_, lean_object* v___y_4842_, lean_object* v___y_4843_, lean_object* v___y_4844_, lean_object* v___y_4845_){
_start:
{
lean_object* v_res_4846_; 
v_res_4846_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3(v_upperBound_4832_, v___x_4833_, v_inst_4834_, v_R_4835_, v_a_4836_, v_b_4837_, v_c_4838_, v___y_4839_, v___y_4840_, v___y_4841_, v___y_4842_, v___y_4843_, v___y_4844_);
lean_dec(v___y_4844_);
lean_dec_ref(v___y_4843_);
lean_dec(v___y_4842_);
lean_dec_ref(v___y_4841_);
lean_dec(v___y_4840_);
lean_dec_ref(v___y_4839_);
lean_dec_ref(v___x_4833_);
lean_dec(v_upperBound_4832_);
return v_res_4846_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2(lean_object* v_oldTraces_4847_, lean_object* v_data_4848_, lean_object* v_ref_4849_, lean_object* v_msg_4850_, lean_object* v___y_4851_, lean_object* v___y_4852_, lean_object* v___y_4853_, lean_object* v___y_4854_, lean_object* v___y_4855_, lean_object* v___y_4856_){
_start:
{
lean_object* v___x_4858_; 
v___x_4858_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg(v_oldTraces_4847_, v_data_4848_, v_ref_4849_, v_msg_4850_, v___y_4853_, v___y_4854_, v___y_4855_, v___y_4856_);
return v___x_4858_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___boxed(lean_object* v_oldTraces_4859_, lean_object* v_data_4860_, lean_object* v_ref_4861_, lean_object* v_msg_4862_, lean_object* v___y_4863_, lean_object* v___y_4864_, lean_object* v___y_4865_, lean_object* v___y_4866_, lean_object* v___y_4867_, lean_object* v___y_4868_, lean_object* v___y_4869_){
_start:
{
lean_object* v_res_4870_; 
v_res_4870_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2(v_oldTraces_4859_, v_data_4860_, v_ref_4861_, v_msg_4862_, v___y_4863_, v___y_4864_, v___y_4865_, v___y_4866_, v___y_4867_, v___y_4868_);
lean_dec(v___y_4868_);
lean_dec_ref(v___y_4867_);
lean_dec(v___y_4866_);
lean_dec_ref(v___y_4865_);
lean_dec(v___y_4864_);
lean_dec_ref(v___y_4863_);
return v_res_4870_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__1___redArg(lean_object* v_cls_4873_, lean_object* v_msg_4874_, lean_object* v___y_4875_, lean_object* v___y_4876_, lean_object* v___y_4877_, lean_object* v___y_4878_){
_start:
{
lean_object* v_ref_4880_; lean_object* v___x_4881_; lean_object* v_env_4882_; lean_object* v___x_4883_; lean_object* v___x_4884_; 
v_ref_4880_ = lean_ctor_get(v___y_4877_, 2);
v___x_4881_ = lean_st_ref_get(v___y_4878_);
v_env_4882_ = lean_ctor_get(v___x_4881_, 0);
lean_inc_ref(v_env_4882_);
lean_dec(v___x_4881_);
v___x_4883_ = lean_st_ref_get(v___y_4876_);
v___x_4884_ = l_Lean_Compiler_LCNF_getPurity___redArg(v___y_4875_);
if (lean_obj_tag(v___x_4884_) == 0)
{
lean_object* v_a_4885_; lean_object* v___x_4887_; uint8_t v_isShared_4888_; uint8_t v_isSharedCheck_4944_; 
v_a_4885_ = lean_ctor_get(v___x_4884_, 0);
v_isSharedCheck_4944_ = !lean_is_exclusive(v___x_4884_);
if (v_isSharedCheck_4944_ == 0)
{
v___x_4887_ = v___x_4884_;
v_isShared_4888_ = v_isSharedCheck_4944_;
goto v_resetjp_4886_;
}
else
{
lean_inc(v_a_4885_);
lean_dec(v___x_4884_);
v___x_4887_ = lean_box(0);
v_isShared_4888_ = v_isSharedCheck_4944_;
goto v_resetjp_4886_;
}
v_resetjp_4886_:
{
lean_object* v_lctx_4889_; lean_object* v___x_4891_; uint8_t v_isShared_4892_; uint8_t v_isSharedCheck_4942_; 
v_lctx_4889_ = lean_ctor_get(v___x_4883_, 0);
v_isSharedCheck_4942_ = !lean_is_exclusive(v___x_4883_);
if (v_isSharedCheck_4942_ == 0)
{
lean_object* v_unused_4943_; 
v_unused_4943_ = lean_ctor_get(v___x_4883_, 1);
lean_dec(v_unused_4943_);
v___x_4891_ = v___x_4883_;
v_isShared_4892_ = v_isSharedCheck_4942_;
goto v_resetjp_4890_;
}
else
{
lean_inc(v_lctx_4889_);
lean_dec(v___x_4883_);
v___x_4891_ = lean_box(0);
v_isShared_4892_ = v_isSharedCheck_4942_;
goto v_resetjp_4890_;
}
v_resetjp_4890_:
{
uint8_t v___x_4893_; lean_object* v___x_4894_; lean_object* v___x_4895_; lean_object* v___x_4896_; lean_object* v___x_4897_; lean_object* v___x_4899_; 
v___x_4893_ = lean_unbox(v_a_4885_);
lean_dec(v_a_4885_);
v___x_4894_ = l_Lean_Compiler_LCNF_LCtx_toLocalContext(v_lctx_4889_, v___x_4893_);
lean_dec_ref(v_lctx_4889_);
v___x_4895_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_4877_);
v___x_4896_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg___closed__1);
v___x_4897_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_4897_, 0, v_env_4882_);
lean_ctor_set(v___x_4897_, 1, v___x_4896_);
lean_ctor_set(v___x_4897_, 2, v___x_4894_);
lean_ctor_set(v___x_4897_, 3, v___x_4895_);
if (v_isShared_4892_ == 0)
{
lean_ctor_set_tag(v___x_4891_, 3);
lean_ctor_set(v___x_4891_, 1, v_msg_4874_);
lean_ctor_set(v___x_4891_, 0, v___x_4897_);
v___x_4899_ = v___x_4891_;
goto v_reusejp_4898_;
}
else
{
lean_object* v_reuseFailAlloc_4941_; 
v_reuseFailAlloc_4941_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4941_, 0, v___x_4897_);
lean_ctor_set(v_reuseFailAlloc_4941_, 1, v_msg_4874_);
v___x_4899_ = v_reuseFailAlloc_4941_;
goto v_reusejp_4898_;
}
v_reusejp_4898_:
{
lean_object* v___x_4900_; lean_object* v_traceState_4901_; lean_object* v_env_4902_; lean_object* v_nextMacroScope_4903_; lean_object* v_ngen_4904_; lean_object* v_auxDeclNGen_4905_; lean_object* v_cache_4906_; lean_object* v_recordedDeps_4907_; lean_object* v_messages_4908_; lean_object* v_infoState_4909_; lean_object* v_snapshotTasks_4910_; lean_object* v___x_4912_; uint8_t v_isShared_4913_; uint8_t v_isSharedCheck_4940_; 
v___x_4900_ = lean_st_ref_take(v___y_4878_);
v_traceState_4901_ = lean_ctor_get(v___x_4900_, 4);
v_env_4902_ = lean_ctor_get(v___x_4900_, 0);
v_nextMacroScope_4903_ = lean_ctor_get(v___x_4900_, 1);
v_ngen_4904_ = lean_ctor_get(v___x_4900_, 2);
v_auxDeclNGen_4905_ = lean_ctor_get(v___x_4900_, 3);
v_cache_4906_ = lean_ctor_get(v___x_4900_, 5);
v_recordedDeps_4907_ = lean_ctor_get(v___x_4900_, 6);
v_messages_4908_ = lean_ctor_get(v___x_4900_, 7);
v_infoState_4909_ = lean_ctor_get(v___x_4900_, 8);
v_snapshotTasks_4910_ = lean_ctor_get(v___x_4900_, 9);
v_isSharedCheck_4940_ = !lean_is_exclusive(v___x_4900_);
if (v_isSharedCheck_4940_ == 0)
{
v___x_4912_ = v___x_4900_;
v_isShared_4913_ = v_isSharedCheck_4940_;
goto v_resetjp_4911_;
}
else
{
lean_inc(v_snapshotTasks_4910_);
lean_inc(v_infoState_4909_);
lean_inc(v_messages_4908_);
lean_inc(v_recordedDeps_4907_);
lean_inc(v_cache_4906_);
lean_inc(v_traceState_4901_);
lean_inc(v_auxDeclNGen_4905_);
lean_inc(v_ngen_4904_);
lean_inc(v_nextMacroScope_4903_);
lean_inc(v_env_4902_);
lean_dec(v___x_4900_);
v___x_4912_ = lean_box(0);
v_isShared_4913_ = v_isSharedCheck_4940_;
goto v_resetjp_4911_;
}
v_resetjp_4911_:
{
uint64_t v_tid_4914_; lean_object* v_traces_4915_; lean_object* v___x_4917_; uint8_t v_isShared_4918_; uint8_t v_isSharedCheck_4939_; 
v_tid_4914_ = lean_ctor_get_uint64(v_traceState_4901_, sizeof(void*)*1);
v_traces_4915_ = lean_ctor_get(v_traceState_4901_, 0);
v_isSharedCheck_4939_ = !lean_is_exclusive(v_traceState_4901_);
if (v_isSharedCheck_4939_ == 0)
{
v___x_4917_ = v_traceState_4901_;
v_isShared_4918_ = v_isSharedCheck_4939_;
goto v_resetjp_4916_;
}
else
{
lean_inc(v_traces_4915_);
lean_dec(v_traceState_4901_);
v___x_4917_ = lean_box(0);
v_isShared_4918_ = v_isSharedCheck_4939_;
goto v_resetjp_4916_;
}
v_resetjp_4916_:
{
lean_object* v___x_4919_; lean_object* v___x_4920_; double v___x_4921_; uint8_t v___x_4922_; lean_object* v___x_4923_; lean_object* v___x_4924_; lean_object* v___x_4925_; lean_object* v___x_4926_; lean_object* v___x_4927_; lean_object* v___x_4928_; lean_object* v___x_4930_; 
v___x_4919_ = lean_box(0);
v___x_4920_ = lean_box(0);
v___x_4921_ = lean_float_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2___closed__0, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2___closed__0);
v___x_4922_ = 0;
v___x_4923_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__4));
v___x_4924_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_4924_, 0, v_cls_4873_);
lean_ctor_set(v___x_4924_, 1, v___x_4920_);
lean_ctor_set(v___x_4924_, 2, v___x_4923_);
lean_ctor_set_float(v___x_4924_, sizeof(void*)*3, v___x_4921_);
lean_ctor_set_float(v___x_4924_, sizeof(void*)*3 + 8, v___x_4921_);
lean_ctor_set_uint8(v___x_4924_, sizeof(void*)*3 + 16, v___x_4922_);
v___x_4925_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__1___redArg___closed__0));
v___x_4926_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v___x_4926_, 0, v___x_4924_);
lean_ctor_set(v___x_4926_, 1, v___x_4899_);
lean_ctor_set(v___x_4926_, 2, v___x_4925_);
lean_inc(v_ref_4880_);
v___x_4927_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4927_, 0, v_ref_4880_);
lean_ctor_set(v___x_4927_, 1, v___x_4926_);
v___x_4928_ = l_Lean_PersistentArray_push___redArg(v_traces_4915_, v___x_4927_);
if (v_isShared_4918_ == 0)
{
lean_ctor_set(v___x_4917_, 0, v___x_4928_);
v___x_4930_ = v___x_4917_;
goto v_reusejp_4929_;
}
else
{
lean_object* v_reuseFailAlloc_4938_; 
v_reuseFailAlloc_4938_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_4938_, 0, v___x_4928_);
lean_ctor_set_uint64(v_reuseFailAlloc_4938_, sizeof(void*)*1, v_tid_4914_);
v___x_4930_ = v_reuseFailAlloc_4938_;
goto v_reusejp_4929_;
}
v_reusejp_4929_:
{
lean_object* v___x_4932_; 
if (v_isShared_4913_ == 0)
{
lean_ctor_set(v___x_4912_, 4, v___x_4930_);
v___x_4932_ = v___x_4912_;
goto v_reusejp_4931_;
}
else
{
lean_object* v_reuseFailAlloc_4937_; 
v_reuseFailAlloc_4937_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4937_, 0, v_env_4902_);
lean_ctor_set(v_reuseFailAlloc_4937_, 1, v_nextMacroScope_4903_);
lean_ctor_set(v_reuseFailAlloc_4937_, 2, v_ngen_4904_);
lean_ctor_set(v_reuseFailAlloc_4937_, 3, v_auxDeclNGen_4905_);
lean_ctor_set(v_reuseFailAlloc_4937_, 4, v___x_4930_);
lean_ctor_set(v_reuseFailAlloc_4937_, 5, v_cache_4906_);
lean_ctor_set(v_reuseFailAlloc_4937_, 6, v_recordedDeps_4907_);
lean_ctor_set(v_reuseFailAlloc_4937_, 7, v_messages_4908_);
lean_ctor_set(v_reuseFailAlloc_4937_, 8, v_infoState_4909_);
lean_ctor_set(v_reuseFailAlloc_4937_, 9, v_snapshotTasks_4910_);
v___x_4932_ = v_reuseFailAlloc_4937_;
goto v_reusejp_4931_;
}
v_reusejp_4931_:
{
lean_object* v___x_4933_; lean_object* v___x_4935_; 
v___x_4933_ = lean_st_ref_put(v___y_4878_, v___x_4932_);
if (v_isShared_4888_ == 0)
{
lean_ctor_set(v___x_4887_, 0, v___x_4919_);
v___x_4935_ = v___x_4887_;
goto v_reusejp_4934_;
}
else
{
lean_object* v_reuseFailAlloc_4936_; 
v_reuseFailAlloc_4936_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4936_, 0, v___x_4919_);
v___x_4935_ = v_reuseFailAlloc_4936_;
goto v_reusejp_4934_;
}
v_reusejp_4934_:
{
return v___x_4935_;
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
lean_object* v_a_4945_; lean_object* v___x_4947_; uint8_t v_isShared_4948_; uint8_t v_isSharedCheck_4952_; 
lean_dec(v___x_4883_);
lean_dec_ref(v_env_4882_);
lean_dec_ref(v_msg_4874_);
lean_dec(v_cls_4873_);
v_a_4945_ = lean_ctor_get(v___x_4884_, 0);
v_isSharedCheck_4952_ = !lean_is_exclusive(v___x_4884_);
if (v_isSharedCheck_4952_ == 0)
{
v___x_4947_ = v___x_4884_;
v_isShared_4948_ = v_isSharedCheck_4952_;
goto v_resetjp_4946_;
}
else
{
lean_inc(v_a_4945_);
lean_dec(v___x_4884_);
v___x_4947_ = lean_box(0);
v_isShared_4948_ = v_isSharedCheck_4952_;
goto v_resetjp_4946_;
}
v_resetjp_4946_:
{
lean_object* v___x_4950_; 
if (v_isShared_4948_ == 0)
{
v___x_4950_ = v___x_4947_;
goto v_reusejp_4949_;
}
else
{
lean_object* v_reuseFailAlloc_4951_; 
v_reuseFailAlloc_4951_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4951_, 0, v_a_4945_);
v___x_4950_ = v_reuseFailAlloc_4951_;
goto v_reusejp_4949_;
}
v_reusejp_4949_:
{
return v___x_4950_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__1___redArg___boxed(lean_object* v_cls_4953_, lean_object* v_msg_4954_, lean_object* v___y_4955_, lean_object* v___y_4956_, lean_object* v___y_4957_, lean_object* v___y_4958_, lean_object* v___y_4959_){
_start:
{
lean_object* v_res_4960_; 
v_res_4960_ = l_Lean_addTrace___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__1___redArg(v_cls_4953_, v_msg_4954_, v___y_4955_, v___y_4956_, v___y_4957_, v___y_4958_);
lean_dec(v___y_4958_);
lean_dec_ref(v___y_4957_);
lean_dec(v___y_4956_);
lean_dec_ref(v___y_4955_);
return v_res_4960_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__1(lean_object* v_cls_4961_, lean_object* v_msg_4962_, lean_object* v___y_4963_, lean_object* v___y_4964_, lean_object* v___y_4965_, lean_object* v___y_4966_, lean_object* v___y_4967_, lean_object* v___y_4968_){
_start:
{
lean_object* v___x_4970_; 
v___x_4970_ = l_Lean_addTrace___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__1___redArg(v_cls_4961_, v_msg_4962_, v___y_4965_, v___y_4966_, v___y_4967_, v___y_4968_);
return v___x_4970_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__1___boxed(lean_object* v_cls_4971_, lean_object* v_msg_4972_, lean_object* v___y_4973_, lean_object* v___y_4974_, lean_object* v___y_4975_, lean_object* v___y_4976_, lean_object* v___y_4977_, lean_object* v___y_4978_, lean_object* v___y_4979_){
_start:
{
lean_object* v_res_4980_; 
v_res_4980_ = l_Lean_addTrace___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__1(v_cls_4971_, v_msg_4972_, v___y_4973_, v___y_4974_, v___y_4975_, v___y_4976_, v___y_4977_, v___y_4978_);
lean_dec(v___y_4978_);
lean_dec_ref(v___y_4977_);
lean_dec(v___y_4976_);
lean_dec_ref(v___y_4975_);
lean_dec(v___y_4974_);
lean_dec_ref(v___y_4973_);
return v_res_4980_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__0___closed__0(void){
_start:
{
lean_object* v___x_4981_; lean_object* v___x_4982_; lean_object* v___x_4983_; 
v___x_4981_ = lean_box(0);
v___x_4982_ = lean_unsigned_to_nat(16u);
v___x_4983_ = lean_mk_array(v___x_4982_, v___x_4981_);
return v___x_4983_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__0___closed__1(void){
_start:
{
lean_object* v___x_4984_; lean_object* v___x_4985_; lean_object* v___x_4986_; 
v___x_4984_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__0___closed__0, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__0___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__0___closed__0);
v___x_4985_ = lean_unsigned_to_nat(0u);
v___x_4986_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4986_, 0, v___x_4985_);
lean_ctor_set(v___x_4986_, 1, v___x_4984_);
return v___x_4986_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__0(size_t v_sz_4987_, size_t v_i_4988_, lean_object* v_bs_4989_){
_start:
{
uint8_t v___x_4990_; 
v___x_4990_ = lean_usize_dec_lt(v_i_4988_, v_sz_4987_);
if (v___x_4990_ == 0)
{
return v_bs_4989_;
}
else
{
lean_object* v___x_4991_; lean_object* v_bs_x27_4992_; lean_object* v___x_4993_; size_t v___x_4994_; size_t v___x_4995_; lean_object* v___x_4996_; 
v___x_4991_ = lean_unsigned_to_nat(0u);
v_bs_x27_4992_ = lean_array_uset(v_bs_4989_, v_i_4988_, v___x_4991_);
v___x_4993_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__0___closed__1, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__0___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__0___closed__1);
v___x_4994_ = ((size_t)1ULL);
v___x_4995_ = lean_usize_add(v_i_4988_, v___x_4994_);
v___x_4996_ = lean_array_uset(v_bs_x27_4992_, v_i_4988_, v___x_4993_);
v_i_4988_ = v___x_4995_;
v_bs_4989_ = v___x_4996_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__0___boxed(lean_object* v_sz_4998_, lean_object* v_i_4999_, lean_object* v_bs_5000_){
_start:
{
size_t v_sz_boxed_5001_; size_t v_i_boxed_5002_; lean_object* v_res_5003_; 
v_sz_boxed_5001_ = lean_unbox_usize(v_sz_4998_);
lean_dec(v_sz_4998_);
v_i_boxed_5002_ = lean_unbox_usize(v_i_4999_);
lean_dec(v_i_4999_);
v_res_5003_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__0(v_sz_boxed_5001_, v_i_boxed_5002_, v_bs_5000_);
return v_res_5003_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_UnreachableBranches_inferMain___closed__1(void){
_start:
{
lean_object* v___x_5005_; lean_object* v___x_5006_; 
v___x_5005_ = ((lean_object*)(l_Lean_Compiler_LCNF_UnreachableBranches_inferMain___closed__0));
v___x_5006_ = l_Lean_stringToMessageData(v___x_5005_);
return v___x_5006_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_UnreachableBranches_inferMain___closed__3(void){
_start:
{
lean_object* v___x_5008_; lean_object* v___x_5009_; 
v___x_5008_ = ((lean_object*)(l_Lean_Compiler_LCNF_UnreachableBranches_inferMain___closed__2));
v___x_5009_ = l_Lean_stringToMessageData(v___x_5008_);
return v___x_5009_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_inferMain(lean_object* v_n_5010_, lean_object* v_a_5011_, lean_object* v_a_5012_, lean_object* v_a_5013_, lean_object* v_a_5014_, lean_object* v_a_5015_, lean_object* v_a_5016_){
_start:
{
lean_object* v___x_5021_; lean_object* v_decls_5022_; lean_object* v_funVals_5023_; lean_object* v___x_5025_; uint8_t v_isShared_5026_; uint8_t v_isSharedCheck_5063_; 
v___x_5021_ = lean_st_ref_take(v_a_5012_);
v_decls_5022_ = lean_ctor_get(v_a_5011_, 0);
v_funVals_5023_ = lean_ctor_get(v___x_5021_, 1);
v_isSharedCheck_5063_ = !lean_is_exclusive(v___x_5021_);
if (v_isSharedCheck_5063_ == 0)
{
lean_object* v_unused_5064_; 
v_unused_5064_ = lean_ctor_get(v___x_5021_, 0);
lean_dec(v_unused_5064_);
v___x_5025_ = v___x_5021_;
v_isShared_5026_ = v_isSharedCheck_5063_;
goto v_resetjp_5024_;
}
else
{
lean_inc(v_funVals_5023_);
lean_dec(v___x_5021_);
v___x_5025_ = lean_box(0);
v_isShared_5026_ = v_isSharedCheck_5063_;
goto v_resetjp_5024_;
}
v___jp_5018_:
{
lean_object* v___x_5019_; lean_object* v___x_5020_; 
v___x_5019_ = lean_box(0);
v___x_5020_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5020_, 0, v___x_5019_);
return v___x_5020_;
}
v_resetjp_5024_:
{
size_t v_sz_5027_; size_t v___x_5028_; lean_object* v___x_5029_; lean_object* v___x_5031_; 
v_sz_5027_ = lean_array_size(v_decls_5022_);
v___x_5028_ = ((size_t)0ULL);
lean_inc_ref(v_decls_5022_);
v___x_5029_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__0(v_sz_5027_, v___x_5028_, v_decls_5022_);
if (v_isShared_5026_ == 0)
{
lean_ctor_set(v___x_5025_, 0, v___x_5029_);
v___x_5031_ = v___x_5025_;
goto v_reusejp_5030_;
}
else
{
lean_object* v_reuseFailAlloc_5062_; 
v_reuseFailAlloc_5062_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5062_, 0, v___x_5029_);
lean_ctor_set(v_reuseFailAlloc_5062_, 1, v_funVals_5023_);
v___x_5031_ = v_reuseFailAlloc_5062_;
goto v_reusejp_5030_;
}
v_reusejp_5030_:
{
lean_object* v___x_5032_; lean_object* v___x_5033_; 
v___x_5032_ = lean_st_ref_put(v_a_5012_, v___x_5031_);
v___x_5033_ = l_Lean_Compiler_LCNF_UnreachableBranches_inferStep(v_a_5011_, v_a_5012_, v_a_5013_, v_a_5014_, v_a_5015_, v_a_5016_);
if (lean_obj_tag(v___x_5033_) == 0)
{
lean_object* v_a_5034_; uint8_t v___x_5035_; 
v_a_5034_ = lean_ctor_get(v___x_5033_, 0);
lean_inc(v_a_5034_);
lean_dec_ref_known(v___x_5033_, 1);
v___x_5035_ = lean_unbox(v_a_5034_);
lean_dec(v_a_5034_);
if (v___x_5035_ == 0)
{
lean_object* v_toCold_5036_; lean_object* v_options_5037_; uint8_t v_hasTrace_5038_; 
v_toCold_5036_ = lean_ctor_get(v_a_5015_, 0);
v_options_5037_ = lean_ctor_get(v_toCold_5036_, 2);
v_hasTrace_5038_ = lean_ctor_get_uint8(v_options_5037_, sizeof(void*)*1);
if (v_hasTrace_5038_ == 0)
{
lean_dec(v_n_5010_);
goto v___jp_5018_;
}
else
{
lean_object* v_inheritedTraceOptions_5039_; lean_object* v___x_5040_; lean_object* v___x_5041_; uint8_t v___x_5042_; 
v_inheritedTraceOptions_5039_ = lean_ctor_get(v_toCold_5036_, 11);
v___x_5040_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__3));
v___x_5041_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__7, &l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__7_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__7);
v___x_5042_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_5039_, v_options_5037_, v___x_5041_);
if (v___x_5042_ == 0)
{
lean_dec(v_n_5010_);
goto v___jp_5018_;
}
else
{
lean_object* v___x_5043_; lean_object* v___x_5044_; lean_object* v___x_5045_; lean_object* v___x_5046_; lean_object* v___x_5047_; lean_object* v___x_5048_; lean_object* v___x_5049_; lean_object* v___x_5050_; 
v___x_5043_ = lean_obj_once(&l_Lean_Compiler_LCNF_UnreachableBranches_inferMain___closed__1, &l_Lean_Compiler_LCNF_UnreachableBranches_inferMain___closed__1_once, _init_l_Lean_Compiler_LCNF_UnreachableBranches_inferMain___closed__1);
v___x_5044_ = l_Nat_reprFast(v_n_5010_);
lean_dec(v_n_5010_);
v___x_5045_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_5045_, 0, v___x_5044_);
v___x_5046_ = l_Lean_MessageData_ofFormat(v___x_5045_);
v___x_5047_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5047_, 0, v___x_5043_);
lean_ctor_set(v___x_5047_, 1, v___x_5046_);
v___x_5048_ = lean_obj_once(&l_Lean_Compiler_LCNF_UnreachableBranches_inferMain___closed__3, &l_Lean_Compiler_LCNF_UnreachableBranches_inferMain___closed__3_once, _init_l_Lean_Compiler_LCNF_UnreachableBranches_inferMain___closed__3);
v___x_5049_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5049_, 0, v___x_5047_);
lean_ctor_set(v___x_5049_, 1, v___x_5048_);
v___x_5050_ = l_Lean_addTrace___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__1___redArg(v___x_5040_, v___x_5049_, v_a_5013_, v_a_5014_, v_a_5015_, v_a_5016_);
if (lean_obj_tag(v___x_5050_) == 0)
{
lean_dec_ref_known(v___x_5050_, 1);
goto v___jp_5018_;
}
else
{
return v___x_5050_;
}
}
}
}
else
{
lean_object* v___x_5051_; lean_object* v___x_5052_; 
v___x_5051_ = lean_unsigned_to_nat(1u);
v___x_5052_ = lean_nat_add(v_n_5010_, v___x_5051_);
lean_dec(v_n_5010_);
v_n_5010_ = v___x_5052_;
goto _start;
}
}
else
{
lean_object* v_a_5054_; lean_object* v___x_5056_; uint8_t v_isShared_5057_; uint8_t v_isSharedCheck_5061_; 
lean_dec(v_n_5010_);
v_a_5054_ = lean_ctor_get(v___x_5033_, 0);
v_isSharedCheck_5061_ = !lean_is_exclusive(v___x_5033_);
if (v_isSharedCheck_5061_ == 0)
{
v___x_5056_ = v___x_5033_;
v_isShared_5057_ = v_isSharedCheck_5061_;
goto v_resetjp_5055_;
}
else
{
lean_inc(v_a_5054_);
lean_dec(v___x_5033_);
v___x_5056_ = lean_box(0);
v_isShared_5057_ = v_isSharedCheck_5061_;
goto v_resetjp_5055_;
}
v_resetjp_5055_:
{
lean_object* v___x_5059_; 
if (v_isShared_5057_ == 0)
{
v___x_5059_ = v___x_5056_;
goto v_reusejp_5058_;
}
else
{
lean_object* v_reuseFailAlloc_5060_; 
v_reuseFailAlloc_5060_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5060_, 0, v_a_5054_);
v___x_5059_ = v_reuseFailAlloc_5060_;
goto v_reusejp_5058_;
}
v_reusejp_5058_:
{
return v___x_5059_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_inferMain___boxed(lean_object* v_n_5065_, lean_object* v_a_5066_, lean_object* v_a_5067_, lean_object* v_a_5068_, lean_object* v_a_5069_, lean_object* v_a_5070_, lean_object* v_a_5071_, lean_object* v_a_5072_){
_start:
{
lean_object* v_res_5073_; 
v_res_5073_ = l_Lean_Compiler_LCNF_UnreachableBranches_inferMain(v_n_5065_, v_a_5066_, v_a_5067_, v_a_5068_, v_a_5069_, v_a_5070_, v_a_5071_);
lean_dec(v_a_5071_);
lean_dec_ref(v_a_5070_);
lean_dec(v_a_5069_);
lean_dec_ref(v_a_5068_);
lean_dec(v_a_5067_);
lean_dec_ref(v_a_5066_);
return v_res_5073_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__0___closed__0(void){
_start:
{
lean_object* v___x_5074_; 
v___x_5074_ = l_Lean_Compiler_LCNF_instInhabitedCode_default__1___redArg();
return v___x_5074_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__0(lean_object* v_msg_5075_){
_start:
{
lean_object* v___x_5076_; lean_object* v___x_5077_; 
v___x_5076_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__0___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__0___closed__0);
v___x_5077_ = lean_panic_fn_borrowed(v___x_5076_, v_msg_5075_);
return v___x_5077_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__2(lean_object* v_cls_5078_, lean_object* v_msg_5079_, lean_object* v___y_5080_, lean_object* v___y_5081_, lean_object* v___y_5082_, lean_object* v___y_5083_){
_start:
{
lean_object* v_ref_5085_; lean_object* v___x_5086_; lean_object* v_env_5087_; lean_object* v___x_5088_; lean_object* v___x_5089_; 
v_ref_5085_ = lean_ctor_get(v___y_5082_, 2);
v___x_5086_ = lean_st_ref_get(v___y_5083_);
v_env_5087_ = lean_ctor_get(v___x_5086_, 0);
lean_inc_ref(v_env_5087_);
lean_dec(v___x_5086_);
v___x_5088_ = lean_st_ref_get(v___y_5081_);
v___x_5089_ = l_Lean_Compiler_LCNF_getPurity___redArg(v___y_5080_);
if (lean_obj_tag(v___x_5089_) == 0)
{
lean_object* v_a_5090_; lean_object* v___x_5092_; uint8_t v_isShared_5093_; uint8_t v_isSharedCheck_5149_; 
v_a_5090_ = lean_ctor_get(v___x_5089_, 0);
v_isSharedCheck_5149_ = !lean_is_exclusive(v___x_5089_);
if (v_isSharedCheck_5149_ == 0)
{
v___x_5092_ = v___x_5089_;
v_isShared_5093_ = v_isSharedCheck_5149_;
goto v_resetjp_5091_;
}
else
{
lean_inc(v_a_5090_);
lean_dec(v___x_5089_);
v___x_5092_ = lean_box(0);
v_isShared_5093_ = v_isSharedCheck_5149_;
goto v_resetjp_5091_;
}
v_resetjp_5091_:
{
lean_object* v_lctx_5094_; lean_object* v___x_5096_; uint8_t v_isShared_5097_; uint8_t v_isSharedCheck_5147_; 
v_lctx_5094_ = lean_ctor_get(v___x_5088_, 0);
v_isSharedCheck_5147_ = !lean_is_exclusive(v___x_5088_);
if (v_isSharedCheck_5147_ == 0)
{
lean_object* v_unused_5148_; 
v_unused_5148_ = lean_ctor_get(v___x_5088_, 1);
lean_dec(v_unused_5148_);
v___x_5096_ = v___x_5088_;
v_isShared_5097_ = v_isSharedCheck_5147_;
goto v_resetjp_5095_;
}
else
{
lean_inc(v_lctx_5094_);
lean_dec(v___x_5088_);
v___x_5096_ = lean_box(0);
v_isShared_5097_ = v_isSharedCheck_5147_;
goto v_resetjp_5095_;
}
v_resetjp_5095_:
{
uint8_t v___x_5098_; lean_object* v___x_5099_; lean_object* v___x_5100_; lean_object* v___x_5101_; lean_object* v___x_5102_; lean_object* v___x_5104_; 
v___x_5098_ = lean_unbox(v_a_5090_);
lean_dec(v_a_5090_);
v___x_5099_ = l_Lean_Compiler_LCNF_LCtx_toLocalContext(v_lctx_5094_, v___x_5098_);
lean_dec_ref(v_lctx_5094_);
v___x_5100_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_5082_);
v___x_5101_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg___closed__1);
v___x_5102_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_5102_, 0, v_env_5087_);
lean_ctor_set(v___x_5102_, 1, v___x_5101_);
lean_ctor_set(v___x_5102_, 2, v___x_5099_);
lean_ctor_set(v___x_5102_, 3, v___x_5100_);
if (v_isShared_5097_ == 0)
{
lean_ctor_set_tag(v___x_5096_, 3);
lean_ctor_set(v___x_5096_, 1, v_msg_5079_);
lean_ctor_set(v___x_5096_, 0, v___x_5102_);
v___x_5104_ = v___x_5096_;
goto v_reusejp_5103_;
}
else
{
lean_object* v_reuseFailAlloc_5146_; 
v_reuseFailAlloc_5146_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5146_, 0, v___x_5102_);
lean_ctor_set(v_reuseFailAlloc_5146_, 1, v_msg_5079_);
v___x_5104_ = v_reuseFailAlloc_5146_;
goto v_reusejp_5103_;
}
v_reusejp_5103_:
{
lean_object* v___x_5105_; lean_object* v_traceState_5106_; lean_object* v_env_5107_; lean_object* v_nextMacroScope_5108_; lean_object* v_ngen_5109_; lean_object* v_auxDeclNGen_5110_; lean_object* v_cache_5111_; lean_object* v_recordedDeps_5112_; lean_object* v_messages_5113_; lean_object* v_infoState_5114_; lean_object* v_snapshotTasks_5115_; lean_object* v___x_5117_; uint8_t v_isShared_5118_; uint8_t v_isSharedCheck_5145_; 
v___x_5105_ = lean_st_ref_take(v___y_5083_);
v_traceState_5106_ = lean_ctor_get(v___x_5105_, 4);
v_env_5107_ = lean_ctor_get(v___x_5105_, 0);
v_nextMacroScope_5108_ = lean_ctor_get(v___x_5105_, 1);
v_ngen_5109_ = lean_ctor_get(v___x_5105_, 2);
v_auxDeclNGen_5110_ = lean_ctor_get(v___x_5105_, 3);
v_cache_5111_ = lean_ctor_get(v___x_5105_, 5);
v_recordedDeps_5112_ = lean_ctor_get(v___x_5105_, 6);
v_messages_5113_ = lean_ctor_get(v___x_5105_, 7);
v_infoState_5114_ = lean_ctor_get(v___x_5105_, 8);
v_snapshotTasks_5115_ = lean_ctor_get(v___x_5105_, 9);
v_isSharedCheck_5145_ = !lean_is_exclusive(v___x_5105_);
if (v_isSharedCheck_5145_ == 0)
{
v___x_5117_ = v___x_5105_;
v_isShared_5118_ = v_isSharedCheck_5145_;
goto v_resetjp_5116_;
}
else
{
lean_inc(v_snapshotTasks_5115_);
lean_inc(v_infoState_5114_);
lean_inc(v_messages_5113_);
lean_inc(v_recordedDeps_5112_);
lean_inc(v_cache_5111_);
lean_inc(v_traceState_5106_);
lean_inc(v_auxDeclNGen_5110_);
lean_inc(v_ngen_5109_);
lean_inc(v_nextMacroScope_5108_);
lean_inc(v_env_5107_);
lean_dec(v___x_5105_);
v___x_5117_ = lean_box(0);
v_isShared_5118_ = v_isSharedCheck_5145_;
goto v_resetjp_5116_;
}
v_resetjp_5116_:
{
uint64_t v_tid_5119_; lean_object* v_traces_5120_; lean_object* v___x_5122_; uint8_t v_isShared_5123_; uint8_t v_isSharedCheck_5144_; 
v_tid_5119_ = lean_ctor_get_uint64(v_traceState_5106_, sizeof(void*)*1);
v_traces_5120_ = lean_ctor_get(v_traceState_5106_, 0);
v_isSharedCheck_5144_ = !lean_is_exclusive(v_traceState_5106_);
if (v_isSharedCheck_5144_ == 0)
{
v___x_5122_ = v_traceState_5106_;
v_isShared_5123_ = v_isSharedCheck_5144_;
goto v_resetjp_5121_;
}
else
{
lean_inc(v_traces_5120_);
lean_dec(v_traceState_5106_);
v___x_5122_ = lean_box(0);
v_isShared_5123_ = v_isSharedCheck_5144_;
goto v_resetjp_5121_;
}
v_resetjp_5121_:
{
lean_object* v___x_5124_; lean_object* v___x_5125_; double v___x_5126_; uint8_t v___x_5127_; lean_object* v___x_5128_; lean_object* v___x_5129_; lean_object* v___x_5130_; lean_object* v___x_5131_; lean_object* v___x_5132_; lean_object* v___x_5133_; lean_object* v___x_5135_; 
v___x_5124_ = lean_box(0);
v___x_5125_ = lean_box(0);
v___x_5126_ = lean_float_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2___closed__0, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2___closed__0);
v___x_5127_ = 0;
v___x_5128_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__4));
v___x_5129_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_5129_, 0, v_cls_5078_);
lean_ctor_set(v___x_5129_, 1, v___x_5125_);
lean_ctor_set(v___x_5129_, 2, v___x_5128_);
lean_ctor_set_float(v___x_5129_, sizeof(void*)*3, v___x_5126_);
lean_ctor_set_float(v___x_5129_, sizeof(void*)*3 + 8, v___x_5126_);
lean_ctor_set_uint8(v___x_5129_, sizeof(void*)*3 + 16, v___x_5127_);
v___x_5130_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__1___redArg___closed__0));
v___x_5131_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v___x_5131_, 0, v___x_5129_);
lean_ctor_set(v___x_5131_, 1, v___x_5104_);
lean_ctor_set(v___x_5131_, 2, v___x_5130_);
lean_inc(v_ref_5085_);
v___x_5132_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5132_, 0, v_ref_5085_);
lean_ctor_set(v___x_5132_, 1, v___x_5131_);
v___x_5133_ = l_Lean_PersistentArray_push___redArg(v_traces_5120_, v___x_5132_);
if (v_isShared_5123_ == 0)
{
lean_ctor_set(v___x_5122_, 0, v___x_5133_);
v___x_5135_ = v___x_5122_;
goto v_reusejp_5134_;
}
else
{
lean_object* v_reuseFailAlloc_5143_; 
v_reuseFailAlloc_5143_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_5143_, 0, v___x_5133_);
lean_ctor_set_uint64(v_reuseFailAlloc_5143_, sizeof(void*)*1, v_tid_5119_);
v___x_5135_ = v_reuseFailAlloc_5143_;
goto v_reusejp_5134_;
}
v_reusejp_5134_:
{
lean_object* v___x_5137_; 
if (v_isShared_5118_ == 0)
{
lean_ctor_set(v___x_5117_, 4, v___x_5135_);
v___x_5137_ = v___x_5117_;
goto v_reusejp_5136_;
}
else
{
lean_object* v_reuseFailAlloc_5142_; 
v_reuseFailAlloc_5142_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_5142_, 0, v_env_5107_);
lean_ctor_set(v_reuseFailAlloc_5142_, 1, v_nextMacroScope_5108_);
lean_ctor_set(v_reuseFailAlloc_5142_, 2, v_ngen_5109_);
lean_ctor_set(v_reuseFailAlloc_5142_, 3, v_auxDeclNGen_5110_);
lean_ctor_set(v_reuseFailAlloc_5142_, 4, v___x_5135_);
lean_ctor_set(v_reuseFailAlloc_5142_, 5, v_cache_5111_);
lean_ctor_set(v_reuseFailAlloc_5142_, 6, v_recordedDeps_5112_);
lean_ctor_set(v_reuseFailAlloc_5142_, 7, v_messages_5113_);
lean_ctor_set(v_reuseFailAlloc_5142_, 8, v_infoState_5114_);
lean_ctor_set(v_reuseFailAlloc_5142_, 9, v_snapshotTasks_5115_);
v___x_5137_ = v_reuseFailAlloc_5142_;
goto v_reusejp_5136_;
}
v_reusejp_5136_:
{
lean_object* v___x_5138_; lean_object* v___x_5140_; 
v___x_5138_ = lean_st_ref_put(v___y_5083_, v___x_5137_);
if (v_isShared_5093_ == 0)
{
lean_ctor_set(v___x_5092_, 0, v___x_5124_);
v___x_5140_ = v___x_5092_;
goto v_reusejp_5139_;
}
else
{
lean_object* v_reuseFailAlloc_5141_; 
v_reuseFailAlloc_5141_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5141_, 0, v___x_5124_);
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
}
}
}
}
}
else
{
lean_object* v_a_5150_; lean_object* v___x_5152_; uint8_t v_isShared_5153_; uint8_t v_isSharedCheck_5157_; 
lean_dec(v___x_5088_);
lean_dec_ref(v_env_5087_);
lean_dec_ref(v_msg_5079_);
lean_dec(v_cls_5078_);
v_a_5150_ = lean_ctor_get(v___x_5089_, 0);
v_isSharedCheck_5157_ = !lean_is_exclusive(v___x_5089_);
if (v_isSharedCheck_5157_ == 0)
{
v___x_5152_ = v___x_5089_;
v_isShared_5153_ = v_isSharedCheck_5157_;
goto v_resetjp_5151_;
}
else
{
lean_inc(v_a_5150_);
lean_dec(v___x_5089_);
v___x_5152_ = lean_box(0);
v_isShared_5153_ = v_isSharedCheck_5157_;
goto v_resetjp_5151_;
}
v_resetjp_5151_:
{
lean_object* v___x_5155_; 
if (v_isShared_5153_ == 0)
{
v___x_5155_ = v___x_5152_;
goto v_reusejp_5154_;
}
else
{
lean_object* v_reuseFailAlloc_5156_; 
v_reuseFailAlloc_5156_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5156_, 0, v_a_5150_);
v___x_5155_ = v_reuseFailAlloc_5156_;
goto v_reusejp_5154_;
}
v_reusejp_5154_:
{
return v___x_5155_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__2___boxed(lean_object* v_cls_5158_, lean_object* v_msg_5159_, lean_object* v___y_5160_, lean_object* v___y_5161_, lean_object* v___y_5162_, lean_object* v___y_5163_, lean_object* v___y_5164_){
_start:
{
lean_object* v_res_5165_; 
v_res_5165_ = l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__2(v_cls_5158_, v_msg_5159_, v___y_5160_, v___y_5161_, v___y_5162_, v___y_5163_);
lean_dec(v___y_5163_);
lean_dec_ref(v___y_5162_);
lean_dec(v___y_5161_);
lean_dec_ref(v___y_5160_);
return v_res_5165_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__4___redArg(lean_object* v_as_5166_, size_t v_i_5167_, size_t v_stop_5168_, lean_object* v_b_5169_){
_start:
{
uint8_t v___x_5171_; 
v___x_5171_ = lean_usize_dec_eq(v_i_5167_, v_stop_5168_);
if (v___x_5171_ == 0)
{
lean_object* v_fst_5172_; lean_object* v_snd_5173_; lean_object* v___x_5174_; lean_object* v_snd_5175_; lean_object* v_fst_5176_; lean_object* v_fst_5177_; lean_object* v_snd_5178_; lean_object* v___x_5180_; uint8_t v_isShared_5181_; uint8_t v_isSharedCheck_5192_; 
v_fst_5172_ = lean_ctor_get(v_b_5169_, 0);
lean_inc(v_fst_5172_);
v_snd_5173_ = lean_ctor_get(v_b_5169_, 1);
lean_inc(v_snd_5173_);
lean_dec_ref(v_b_5169_);
v___x_5174_ = lean_array_uget_borrowed(v_as_5166_, v_i_5167_);
v_snd_5175_ = lean_ctor_get(v___x_5174_, 1);
lean_inc(v_snd_5175_);
v_fst_5176_ = lean_ctor_get(v___x_5174_, 0);
v_fst_5177_ = lean_ctor_get(v_snd_5175_, 0);
v_snd_5178_ = lean_ctor_get(v_snd_5175_, 1);
v_isSharedCheck_5192_ = !lean_is_exclusive(v_snd_5175_);
if (v_isSharedCheck_5192_ == 0)
{
v___x_5180_ = v_snd_5175_;
v_isShared_5181_ = v_isSharedCheck_5192_;
goto v_resetjp_5179_;
}
else
{
lean_inc(v_snd_5178_);
lean_inc(v_fst_5177_);
lean_dec(v_snd_5175_);
v___x_5180_ = lean_box(0);
v_isShared_5181_ = v_isSharedCheck_5192_;
goto v_resetjp_5179_;
}
v_resetjp_5179_:
{
lean_object* v_fvarId_5182_; lean_object* v___x_5183_; lean_object* v___x_5184_; lean_object* v___x_5185_; lean_object* v___x_5187_; 
v_fvarId_5182_ = lean_ctor_get(v_fst_5176_, 0);
v___x_5183_ = l_Lean_Compiler_LCNF_attachCodeDecls___redArg(v_fst_5177_, v_fst_5172_);
lean_dec(v_fst_5177_);
v___x_5184_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5184_, 0, v_snd_5178_);
lean_inc(v_fvarId_5182_);
v___x_5185_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0___redArg(v_snd_5173_, v_fvarId_5182_, v___x_5184_);
if (v_isShared_5181_ == 0)
{
lean_ctor_set(v___x_5180_, 1, v___x_5185_);
lean_ctor_set(v___x_5180_, 0, v___x_5183_);
v___x_5187_ = v___x_5180_;
goto v_reusejp_5186_;
}
else
{
lean_object* v_reuseFailAlloc_5191_; 
v_reuseFailAlloc_5191_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5191_, 0, v___x_5183_);
lean_ctor_set(v_reuseFailAlloc_5191_, 1, v___x_5185_);
v___x_5187_ = v_reuseFailAlloc_5191_;
goto v_reusejp_5186_;
}
v_reusejp_5186_:
{
size_t v___x_5188_; size_t v___x_5189_; 
v___x_5188_ = ((size_t)1ULL);
v___x_5189_ = lean_usize_add(v_i_5167_, v___x_5188_);
v_i_5167_ = v___x_5189_;
v_b_5169_ = v___x_5187_;
goto _start;
}
}
}
else
{
lean_object* v___x_5193_; 
v___x_5193_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5193_, 0, v_b_5169_);
return v___x_5193_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__4___redArg___boxed(lean_object* v_as_5194_, lean_object* v_i_5195_, lean_object* v_stop_5196_, lean_object* v_b_5197_, lean_object* v___y_5198_){
_start:
{
size_t v_i_boxed_5199_; size_t v_stop_boxed_5200_; lean_object* v_res_5201_; 
v_i_boxed_5199_ = lean_unbox_usize(v_i_5195_);
lean_dec(v_i_5195_);
v_stop_boxed_5200_ = lean_unbox_usize(v_stop_5196_);
lean_dec(v_stop_5196_);
v_res_5201_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__4___redArg(v_as_5194_, v_i_boxed_5199_, v_stop_boxed_5200_, v_b_5197_);
lean_dec_ref(v_as_5194_);
return v_res_5201_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1_spec__1___redArg(lean_object* v_a_5202_, lean_object* v_x_5203_){
_start:
{
if (lean_obj_tag(v_x_5203_) == 0)
{
lean_object* v___x_5204_; 
v___x_5204_ = lean_box(0);
return v___x_5204_;
}
else
{
lean_object* v_key_5205_; lean_object* v_value_5206_; lean_object* v_tail_5207_; uint8_t v___x_5208_; 
v_key_5205_ = lean_ctor_get(v_x_5203_, 0);
v_value_5206_ = lean_ctor_get(v_x_5203_, 1);
v_tail_5207_ = lean_ctor_get(v_x_5203_, 2);
v___x_5208_ = l_Lean_instBEqFVarId_beq(v_key_5205_, v_a_5202_);
if (v___x_5208_ == 0)
{
v_x_5203_ = v_tail_5207_;
goto _start;
}
else
{
lean_object* v___x_5210_; 
lean_inc(v_value_5206_);
v___x_5210_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5210_, 0, v_value_5206_);
return v___x_5210_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1_spec__1___redArg___boxed(lean_object* v_a_5211_, lean_object* v_x_5212_){
_start:
{
lean_object* v_res_5213_; 
v_res_5213_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1_spec__1___redArg(v_a_5211_, v_x_5212_);
lean_dec(v_x_5212_);
lean_dec(v_a_5211_);
return v_res_5213_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1___redArg(lean_object* v_m_5214_, lean_object* v_a_5215_){
_start:
{
lean_object* v_buckets_5216_; lean_object* v___x_5217_; uint64_t v___x_5218_; uint64_t v___x_5219_; uint64_t v___x_5220_; uint64_t v_fold_5221_; uint64_t v___x_5222_; uint64_t v___x_5223_; uint64_t v___x_5224_; size_t v___x_5225_; size_t v___x_5226_; size_t v___x_5227_; size_t v___x_5228_; size_t v___x_5229_; lean_object* v___x_5230_; lean_object* v___x_5231_; 
v_buckets_5216_ = lean_ctor_get(v_m_5214_, 1);
v___x_5217_ = lean_array_get_size(v_buckets_5216_);
v___x_5218_ = l_Lean_instHashableFVarId_hash(v_a_5215_);
v___x_5219_ = 32ULL;
v___x_5220_ = lean_uint64_shift_right(v___x_5218_, v___x_5219_);
v_fold_5221_ = lean_uint64_xor(v___x_5218_, v___x_5220_);
v___x_5222_ = 16ULL;
v___x_5223_ = lean_uint64_shift_right(v_fold_5221_, v___x_5222_);
v___x_5224_ = lean_uint64_xor(v_fold_5221_, v___x_5223_);
v___x_5225_ = lean_uint64_to_usize(v___x_5224_);
v___x_5226_ = lean_usize_of_nat(v___x_5217_);
v___x_5227_ = ((size_t)1ULL);
v___x_5228_ = lean_usize_sub(v___x_5226_, v___x_5227_);
v___x_5229_ = lean_usize_land(v___x_5225_, v___x_5228_);
v___x_5230_ = lean_array_uget_borrowed(v_buckets_5216_, v___x_5229_);
v___x_5231_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1_spec__1___redArg(v_a_5215_, v___x_5230_);
return v___x_5231_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1___redArg___boxed(lean_object* v_m_5232_, lean_object* v_a_5233_){
_start:
{
lean_object* v_res_5234_; 
v_res_5234_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1___redArg(v_m_5232_, v_a_5233_);
lean_dec(v_a_5233_);
lean_dec_ref(v_m_5232_);
return v_res_5234_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__3_spec__4(lean_object* v_assignment_5235_, lean_object* v_as_5236_, size_t v_i_5237_, size_t v_stop_5238_, lean_object* v_b_5239_, lean_object* v___y_5240_, lean_object* v___y_5241_, lean_object* v___y_5242_, lean_object* v___y_5243_){
_start:
{
lean_object* v_a_5246_; uint8_t v___x_5250_; 
v___x_5250_ = lean_usize_dec_eq(v_i_5237_, v_stop_5238_);
if (v___x_5250_ == 0)
{
lean_object* v___x_5251_; lean_object* v_fvarId_5252_; lean_object* v___x_5253_; 
v___x_5251_ = lean_array_uget_borrowed(v_as_5236_, v_i_5237_);
v_fvarId_5252_ = lean_ctor_get(v___x_5251_, 0);
v___x_5253_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1___redArg(v_assignment_5235_, v_fvarId_5252_);
if (lean_obj_tag(v___x_5253_) == 1)
{
lean_object* v_val_5254_; lean_object* v___x_5255_; 
v_val_5254_ = lean_ctor_get(v___x_5253_, 0);
lean_inc(v_val_5254_);
lean_dec_ref_known(v___x_5253_, 1);
v___x_5255_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral(v_val_5254_, v___y_5240_, v___y_5241_, v___y_5242_, v___y_5243_);
if (lean_obj_tag(v___x_5255_) == 0)
{
lean_object* v_a_5256_; 
v_a_5256_ = lean_ctor_get(v___x_5255_, 0);
lean_inc(v_a_5256_);
lean_dec_ref_known(v___x_5255_, 1);
if (lean_obj_tag(v_a_5256_) == 1)
{
lean_object* v_val_5257_; lean_object* v___x_5258_; lean_object* v___x_5259_; 
v_val_5257_ = lean_ctor_get(v_a_5256_, 0);
lean_inc(v_val_5257_);
lean_dec_ref_known(v_a_5256_, 1);
lean_inc(v___x_5251_);
v___x_5258_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5258_, 0, v___x_5251_);
lean_ctor_set(v___x_5258_, 1, v_val_5257_);
v___x_5259_ = lean_array_push(v_b_5239_, v___x_5258_);
v_a_5246_ = v___x_5259_;
goto v___jp_5245_;
}
else
{
lean_dec(v_a_5256_);
v_a_5246_ = v_b_5239_;
goto v___jp_5245_;
}
}
else
{
lean_object* v_a_5260_; lean_object* v___x_5262_; uint8_t v_isShared_5263_; uint8_t v_isSharedCheck_5267_; 
lean_dec_ref(v_b_5239_);
v_a_5260_ = lean_ctor_get(v___x_5255_, 0);
v_isSharedCheck_5267_ = !lean_is_exclusive(v___x_5255_);
if (v_isSharedCheck_5267_ == 0)
{
v___x_5262_ = v___x_5255_;
v_isShared_5263_ = v_isSharedCheck_5267_;
goto v_resetjp_5261_;
}
else
{
lean_inc(v_a_5260_);
lean_dec(v___x_5255_);
v___x_5262_ = lean_box(0);
v_isShared_5263_ = v_isSharedCheck_5267_;
goto v_resetjp_5261_;
}
v_resetjp_5261_:
{
lean_object* v___x_5265_; 
if (v_isShared_5263_ == 0)
{
v___x_5265_ = v___x_5262_;
goto v_reusejp_5264_;
}
else
{
lean_object* v_reuseFailAlloc_5266_; 
v_reuseFailAlloc_5266_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5266_, 0, v_a_5260_);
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
lean_dec(v___x_5253_);
v_a_5246_ = v_b_5239_;
goto v___jp_5245_;
}
}
else
{
lean_object* v___x_5268_; 
v___x_5268_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5268_, 0, v_b_5239_);
return v___x_5268_;
}
v___jp_5245_:
{
size_t v___x_5247_; size_t v___x_5248_; 
v___x_5247_ = ((size_t)1ULL);
v___x_5248_ = lean_usize_add(v_i_5237_, v___x_5247_);
v_i_5237_ = v___x_5248_;
v_b_5239_ = v_a_5246_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__3_spec__4___boxed(lean_object* v_assignment_5269_, lean_object* v_as_5270_, lean_object* v_i_5271_, lean_object* v_stop_5272_, lean_object* v_b_5273_, lean_object* v___y_5274_, lean_object* v___y_5275_, lean_object* v___y_5276_, lean_object* v___y_5277_, lean_object* v___y_5278_){
_start:
{
size_t v_i_boxed_5279_; size_t v_stop_boxed_5280_; lean_object* v_res_5281_; 
v_i_boxed_5279_ = lean_unbox_usize(v_i_5271_);
lean_dec(v_i_5271_);
v_stop_boxed_5280_ = lean_unbox_usize(v_stop_5272_);
lean_dec(v_stop_5272_);
v_res_5281_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__3_spec__4(v_assignment_5269_, v_as_5270_, v_i_boxed_5279_, v_stop_boxed_5280_, v_b_5273_, v___y_5274_, v___y_5275_, v___y_5276_, v___y_5277_);
lean_dec(v___y_5277_);
lean_dec_ref(v___y_5276_);
lean_dec(v___y_5275_);
lean_dec_ref(v___y_5274_);
lean_dec_ref(v_as_5270_);
lean_dec_ref(v_assignment_5269_);
return v_res_5281_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__3(lean_object* v_assignment_5284_, lean_object* v_as_5285_, lean_object* v_start_5286_, lean_object* v_stop_5287_, lean_object* v___y_5288_, lean_object* v___y_5289_, lean_object* v___y_5290_, lean_object* v___y_5291_){
_start:
{
lean_object* v___x_5293_; uint8_t v___x_5294_; 
v___x_5293_ = ((lean_object*)(l_Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__3___closed__0));
v___x_5294_ = lean_nat_dec_lt(v_start_5286_, v_stop_5287_);
if (v___x_5294_ == 0)
{
lean_object* v___x_5295_; 
v___x_5295_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5295_, 0, v___x_5293_);
return v___x_5295_;
}
else
{
lean_object* v___x_5296_; uint8_t v___x_5297_; 
v___x_5296_ = lean_array_get_size(v_as_5285_);
v___x_5297_ = lean_nat_dec_le(v_stop_5287_, v___x_5296_);
if (v___x_5297_ == 0)
{
uint8_t v___x_5298_; 
v___x_5298_ = lean_nat_dec_lt(v_start_5286_, v___x_5296_);
if (v___x_5298_ == 0)
{
lean_object* v___x_5299_; 
v___x_5299_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5299_, 0, v___x_5293_);
return v___x_5299_;
}
else
{
size_t v___x_5300_; size_t v___x_5301_; lean_object* v___x_5302_; 
v___x_5300_ = lean_usize_of_nat(v_start_5286_);
v___x_5301_ = lean_usize_of_nat(v___x_5296_);
v___x_5302_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__3_spec__4(v_assignment_5284_, v_as_5285_, v___x_5300_, v___x_5301_, v___x_5293_, v___y_5288_, v___y_5289_, v___y_5290_, v___y_5291_);
return v___x_5302_;
}
}
else
{
size_t v___x_5303_; size_t v___x_5304_; lean_object* v___x_5305_; 
v___x_5303_ = lean_usize_of_nat(v_start_5286_);
v___x_5304_ = lean_usize_of_nat(v_stop_5287_);
v___x_5305_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__3_spec__4(v_assignment_5284_, v_as_5285_, v___x_5303_, v___x_5304_, v___x_5293_, v___y_5288_, v___y_5289_, v___y_5290_, v___y_5291_);
return v___x_5305_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__3___boxed(lean_object* v_assignment_5306_, lean_object* v_as_5307_, lean_object* v_start_5308_, lean_object* v_stop_5309_, lean_object* v___y_5310_, lean_object* v___y_5311_, lean_object* v___y_5312_, lean_object* v___y_5313_, lean_object* v___y_5314_){
_start:
{
lean_object* v_res_5315_; 
v_res_5315_ = l_Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__3(v_assignment_5306_, v_as_5307_, v_start_5308_, v_stop_5309_, v___y_5310_, v___y_5311_, v___y_5312_, v___y_5313_);
lean_dec(v___y_5313_);
lean_dec_ref(v___y_5312_);
lean_dec(v___y_5311_);
lean_dec_ref(v___y_5310_);
lean_dec(v_stop_5309_);
lean_dec(v_start_5308_);
lean_dec_ref(v_as_5307_);
lean_dec_ref(v_assignment_5306_);
return v_res_5315_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go___closed__2(void){
_start:
{
lean_object* v___x_5318_; lean_object* v___x_5319_; lean_object* v___x_5320_; lean_object* v___x_5321_; lean_object* v___x_5322_; lean_object* v___x_5323_; 
v___x_5318_ = ((lean_object*)(l_Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor___closed__2));
v___x_5319_ = lean_unsigned_to_nat(9u);
v___x_5320_ = lean_unsigned_to_nat(664u);
v___x_5321_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go___closed__1));
v___x_5322_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go___closed__0));
v___x_5323_ = l_mkPanicMessageWithDecl(v___x_5322_, v___x_5321_, v___x_5320_, v___x_5319_, v___x_5318_);
return v___x_5323_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__5(lean_object* v_resultType_5326_, lean_object* v_discrVal_5327_, lean_object* v_discr_5328_, lean_object* v_assignment_5329_, lean_object* v_i_5330_, lean_object* v_as_5331_, lean_object* v___y_5332_, lean_object* v___y_5333_, lean_object* v___y_5334_, lean_object* v___y_5335_){
_start:
{
lean_object* v___x_5337_; uint8_t v___x_5338_; 
v___x_5337_ = lean_array_get_size(v_as_5331_);
v___x_5338_ = lean_nat_dec_lt(v_i_5330_, v___x_5337_);
if (v___x_5338_ == 0)
{
lean_object* v___x_5339_; 
lean_dec(v_i_5330_);
lean_dec(v_discr_5328_);
lean_dec_ref(v_resultType_5326_);
v___x_5339_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5339_, 0, v_as_5331_);
return v___x_5339_;
}
else
{
lean_object* v_a_5340_; lean_object* v_a_5342_; 
v_a_5340_ = lean_array_fget_borrowed(v_as_5331_, v_i_5330_);
if (lean_obj_tag(v_a_5340_) == 0)
{
lean_object* v_ctorName_5353_; lean_object* v_params_5354_; lean_object* v_code_5355_; uint8_t v___x_5356_; lean_object* v___y_5358_; lean_object* v___y_5359_; uint8_t v___x_5371_; 
v_ctorName_5353_ = lean_ctor_get(v_a_5340_, 0);
v_params_5354_ = lean_ctor_get(v_a_5340_, 1);
v_code_5355_ = lean_ctor_get(v_a_5340_, 2);
v___x_5356_ = 0;
v___x_5371_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_containsCtor(v_discrVal_5327_, v_ctorName_5353_);
if (v___x_5371_ == 0)
{
lean_object* v_toCold_5372_; lean_object* v_options_5373_; uint8_t v_hasTrace_5374_; 
v_toCold_5372_ = lean_ctor_get(v___y_5334_, 0);
v_options_5373_ = lean_ctor_get(v_toCold_5372_, 2);
v_hasTrace_5374_ = lean_ctor_get_uint8(v_options_5373_, sizeof(void*)*1);
if (v_hasTrace_5374_ == 0)
{
lean_inc_ref(v_code_5355_);
v___y_5358_ = v___y_5333_;
v___y_5359_ = v_code_5355_;
goto v___jp_5357_;
}
else
{
lean_object* v_inheritedTraceOptions_5375_; lean_object* v_cls_5376_; lean_object* v___x_5377_; uint8_t v___x_5378_; 
v_inheritedTraceOptions_5375_ = lean_ctor_get(v_toCold_5372_, 11);
v_cls_5376_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__3));
v___x_5377_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__7, &l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__7_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__7);
v___x_5378_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_5375_, v_options_5373_, v___x_5377_);
if (v___x_5378_ == 0)
{
lean_inc_ref(v_code_5355_);
v___y_5358_ = v___y_5333_;
v___y_5359_ = v_code_5355_;
goto v___jp_5357_;
}
else
{
lean_object* v___x_5379_; 
lean_inc(v_discr_5328_);
v___x_5379_ = l_Lean_Compiler_LCNF_getBinderName(v_discr_5328_, v___y_5332_, v___y_5333_, v___y_5334_, v___y_5335_);
if (lean_obj_tag(v___x_5379_) == 0)
{
lean_object* v_a_5380_; lean_object* v___x_5381_; lean_object* v___x_5382_; lean_object* v___x_5383_; lean_object* v___x_5384_; lean_object* v___x_5385_; lean_object* v___x_5386_; lean_object* v___x_5387_; lean_object* v___x_5388_; lean_object* v___x_5389_; lean_object* v___x_5390_; 
v_a_5380_ = lean_ctor_get(v___x_5379_, 0);
lean_inc(v_a_5380_);
lean_dec_ref_known(v___x_5379_, 1);
v___x_5381_ = ((lean_object*)(l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__5___closed__0));
v___x_5382_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_a_5380_, v___x_5378_);
v___x_5383_ = lean_string_append(v___x_5381_, v___x_5382_);
lean_dec_ref(v___x_5382_);
v___x_5384_ = ((lean_object*)(l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__5___closed__1));
v___x_5385_ = lean_string_append(v___x_5383_, v___x_5384_);
lean_inc(v_ctorName_5353_);
v___x_5386_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_ctorName_5353_, v___x_5378_);
v___x_5387_ = lean_string_append(v___x_5385_, v___x_5386_);
lean_dec_ref(v___x_5386_);
v___x_5388_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_5388_, 0, v___x_5387_);
v___x_5389_ = l_Lean_MessageData_ofFormat(v___x_5388_);
v___x_5390_ = l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__2(v_cls_5376_, v___x_5389_, v___y_5332_, v___y_5333_, v___y_5334_, v___y_5335_);
if (lean_obj_tag(v___x_5390_) == 0)
{
lean_dec_ref_known(v___x_5390_, 1);
lean_inc_ref(v_code_5355_);
v___y_5358_ = v___y_5333_;
v___y_5359_ = v_code_5355_;
goto v___jp_5357_;
}
else
{
lean_object* v_a_5391_; lean_object* v___x_5393_; uint8_t v_isShared_5394_; uint8_t v_isSharedCheck_5398_; 
lean_dec_ref(v_as_5331_);
lean_dec(v_i_5330_);
lean_dec(v_discr_5328_);
lean_dec_ref(v_resultType_5326_);
v_a_5391_ = lean_ctor_get(v___x_5390_, 0);
v_isSharedCheck_5398_ = !lean_is_exclusive(v___x_5390_);
if (v_isSharedCheck_5398_ == 0)
{
v___x_5393_ = v___x_5390_;
v_isShared_5394_ = v_isSharedCheck_5398_;
goto v_resetjp_5392_;
}
else
{
lean_inc(v_a_5391_);
lean_dec(v___x_5390_);
v___x_5393_ = lean_box(0);
v_isShared_5394_ = v_isSharedCheck_5398_;
goto v_resetjp_5392_;
}
v_resetjp_5392_:
{
lean_object* v___x_5396_; 
if (v_isShared_5394_ == 0)
{
v___x_5396_ = v___x_5393_;
goto v_reusejp_5395_;
}
else
{
lean_object* v_reuseFailAlloc_5397_; 
v_reuseFailAlloc_5397_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5397_, 0, v_a_5391_);
v___x_5396_ = v_reuseFailAlloc_5397_;
goto v_reusejp_5395_;
}
v_reusejp_5395_:
{
return v___x_5396_;
}
}
}
}
else
{
lean_object* v_a_5399_; lean_object* v___x_5401_; uint8_t v_isShared_5402_; uint8_t v_isSharedCheck_5406_; 
lean_dec_ref(v_as_5331_);
lean_dec(v_i_5330_);
lean_dec(v_discr_5328_);
lean_dec_ref(v_resultType_5326_);
v_a_5399_ = lean_ctor_get(v___x_5379_, 0);
v_isSharedCheck_5406_ = !lean_is_exclusive(v___x_5379_);
if (v_isSharedCheck_5406_ == 0)
{
v___x_5401_ = v___x_5379_;
v_isShared_5402_ = v_isSharedCheck_5406_;
goto v_resetjp_5400_;
}
else
{
lean_inc(v_a_5399_);
lean_dec(v___x_5379_);
v___x_5401_ = lean_box(0);
v_isShared_5402_ = v_isSharedCheck_5406_;
goto v_resetjp_5400_;
}
v_resetjp_5400_:
{
lean_object* v___x_5404_; 
if (v_isShared_5402_ == 0)
{
v___x_5404_ = v___x_5401_;
goto v_reusejp_5403_;
}
else
{
lean_object* v_reuseFailAlloc_5405_; 
v_reuseFailAlloc_5405_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5405_, 0, v_a_5399_);
v___x_5404_ = v_reuseFailAlloc_5405_;
goto v_reusejp_5403_;
}
v_reusejp_5403_:
{
return v___x_5404_;
}
}
}
}
}
}
else
{
lean_object* v___x_5407_; lean_object* v___x_5408_; lean_object* v___x_5409_; 
v___x_5407_ = lean_unsigned_to_nat(0u);
v___x_5408_ = lean_array_get_size(v_params_5354_);
v___x_5409_ = l_Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__3(v_assignment_5329_, v_params_5354_, v___x_5407_, v___x_5408_, v___y_5332_, v___y_5333_, v___y_5334_, v___y_5335_);
if (lean_obj_tag(v___x_5409_) == 0)
{
lean_object* v_a_5410_; lean_object* v___x_5411_; uint8_t v___x_5412_; lean_object* v_fst_5414_; lean_object* v_snd_5415_; 
v_a_5410_ = lean_ctor_get(v___x_5409_, 0);
lean_inc(v_a_5410_);
lean_dec_ref_known(v___x_5409_, 1);
v___x_5411_ = lean_array_get_size(v_a_5410_);
v___x_5412_ = lean_nat_dec_eq(v___x_5411_, v___x_5407_);
if (v___x_5412_ == 0)
{
lean_object* v___x_5427_; 
lean_inc_ref(v_code_5355_);
v___x_5427_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go(v_assignment_5329_, v_code_5355_, v___y_5332_, v___y_5333_, v___y_5334_, v___y_5335_);
if (lean_obj_tag(v___x_5427_) == 0)
{
lean_object* v_a_5428_; lean_object* v___x_5429_; uint8_t v___x_5430_; 
v_a_5428_ = lean_ctor_get(v___x_5427_, 0);
lean_inc(v_a_5428_);
lean_dec_ref_known(v___x_5427_, 1);
v___x_5429_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__0___closed__1, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__0___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__0___closed__1);
v___x_5430_ = lean_nat_dec_lt(v___x_5407_, v___x_5411_);
if (v___x_5430_ == 0)
{
lean_dec(v_a_5410_);
v_fst_5414_ = v_a_5428_;
v_snd_5415_ = v___x_5429_;
goto v___jp_5413_;
}
else
{
lean_object* v___x_5431_; size_t v___x_5432_; size_t v___x_5433_; lean_object* v___x_5434_; 
v___x_5431_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5431_, 0, v_a_5428_);
lean_ctor_set(v___x_5431_, 1, v___x_5429_);
v___x_5432_ = ((size_t)0ULL);
v___x_5433_ = lean_usize_of_nat(v___x_5411_);
v___x_5434_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__4___redArg(v_a_5410_, v___x_5432_, v___x_5433_, v___x_5431_);
lean_dec(v_a_5410_);
if (lean_obj_tag(v___x_5434_) == 0)
{
lean_object* v_a_5435_; lean_object* v_fst_5436_; lean_object* v_snd_5437_; 
v_a_5435_ = lean_ctor_get(v___x_5434_, 0);
lean_inc(v_a_5435_);
lean_dec_ref_known(v___x_5434_, 1);
v_fst_5436_ = lean_ctor_get(v_a_5435_, 0);
lean_inc(v_fst_5436_);
v_snd_5437_ = lean_ctor_get(v_a_5435_, 1);
lean_inc(v_snd_5437_);
lean_dec(v_a_5435_);
v_fst_5414_ = v_fst_5436_;
v_snd_5415_ = v_snd_5437_;
goto v___jp_5413_;
}
else
{
lean_object* v_a_5438_; lean_object* v___x_5440_; uint8_t v_isShared_5441_; uint8_t v_isSharedCheck_5445_; 
lean_dec_ref(v_as_5331_);
lean_dec(v_i_5330_);
lean_dec(v_discr_5328_);
lean_dec_ref(v_resultType_5326_);
v_a_5438_ = lean_ctor_get(v___x_5434_, 0);
v_isSharedCheck_5445_ = !lean_is_exclusive(v___x_5434_);
if (v_isSharedCheck_5445_ == 0)
{
v___x_5440_ = v___x_5434_;
v_isShared_5441_ = v_isSharedCheck_5445_;
goto v_resetjp_5439_;
}
else
{
lean_inc(v_a_5438_);
lean_dec(v___x_5434_);
v___x_5440_ = lean_box(0);
v_isShared_5441_ = v_isSharedCheck_5445_;
goto v_resetjp_5439_;
}
v_resetjp_5439_:
{
lean_object* v___x_5443_; 
if (v_isShared_5441_ == 0)
{
v___x_5443_ = v___x_5440_;
goto v_reusejp_5442_;
}
else
{
lean_object* v_reuseFailAlloc_5444_; 
v_reuseFailAlloc_5444_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5444_, 0, v_a_5438_);
v___x_5443_ = v_reuseFailAlloc_5444_;
goto v_reusejp_5442_;
}
v_reusejp_5442_:
{
return v___x_5443_;
}
}
}
}
}
else
{
lean_object* v_a_5446_; lean_object* v___x_5448_; uint8_t v_isShared_5449_; uint8_t v_isSharedCheck_5453_; 
lean_dec(v_a_5410_);
lean_dec_ref(v_as_5331_);
lean_dec(v_i_5330_);
lean_dec(v_discr_5328_);
lean_dec_ref(v_resultType_5326_);
v_a_5446_ = lean_ctor_get(v___x_5427_, 0);
v_isSharedCheck_5453_ = !lean_is_exclusive(v___x_5427_);
if (v_isSharedCheck_5453_ == 0)
{
v___x_5448_ = v___x_5427_;
v_isShared_5449_ = v_isSharedCheck_5453_;
goto v_resetjp_5447_;
}
else
{
lean_inc(v_a_5446_);
lean_dec(v___x_5427_);
v___x_5448_ = lean_box(0);
v_isShared_5449_ = v_isSharedCheck_5453_;
goto v_resetjp_5447_;
}
v_resetjp_5447_:
{
lean_object* v___x_5451_; 
if (v_isShared_5449_ == 0)
{
v___x_5451_ = v___x_5448_;
goto v_reusejp_5450_;
}
else
{
lean_object* v_reuseFailAlloc_5452_; 
v_reuseFailAlloc_5452_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5452_, 0, v_a_5446_);
v___x_5451_ = v_reuseFailAlloc_5452_;
goto v_reusejp_5450_;
}
v_reusejp_5450_:
{
return v___x_5451_;
}
}
}
}
else
{
lean_object* v___x_5454_; 
lean_dec(v_a_5410_);
lean_inc_ref(v_code_5355_);
v___x_5454_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go(v_assignment_5329_, v_code_5355_, v___y_5332_, v___y_5333_, v___y_5334_, v___y_5335_);
if (lean_obj_tag(v___x_5454_) == 0)
{
lean_object* v_a_5455_; lean_object* v___x_5456_; 
v_a_5455_ = lean_ctor_get(v___x_5454_, 0);
lean_inc(v_a_5455_);
lean_dec_ref_known(v___x_5454_, 1);
lean_inc_ref(v_a_5340_);
v___x_5456_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_a_5340_, v_a_5455_);
v_a_5342_ = v___x_5456_;
goto v___jp_5341_;
}
else
{
lean_object* v_a_5457_; lean_object* v___x_5459_; uint8_t v_isShared_5460_; uint8_t v_isSharedCheck_5464_; 
lean_dec_ref(v_as_5331_);
lean_dec(v_i_5330_);
lean_dec(v_discr_5328_);
lean_dec_ref(v_resultType_5326_);
v_a_5457_ = lean_ctor_get(v___x_5454_, 0);
v_isSharedCheck_5464_ = !lean_is_exclusive(v___x_5454_);
if (v_isSharedCheck_5464_ == 0)
{
v___x_5459_ = v___x_5454_;
v_isShared_5460_ = v_isSharedCheck_5464_;
goto v_resetjp_5458_;
}
else
{
lean_inc(v_a_5457_);
lean_dec(v___x_5454_);
v___x_5459_ = lean_box(0);
v_isShared_5460_ = v_isSharedCheck_5464_;
goto v_resetjp_5458_;
}
v_resetjp_5458_:
{
lean_object* v___x_5462_; 
if (v_isShared_5460_ == 0)
{
v___x_5462_ = v___x_5459_;
goto v_reusejp_5461_;
}
else
{
lean_object* v_reuseFailAlloc_5463_; 
v_reuseFailAlloc_5463_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5463_, 0, v_a_5457_);
v___x_5462_ = v_reuseFailAlloc_5463_;
goto v_reusejp_5461_;
}
v_reusejp_5461_:
{
return v___x_5462_;
}
}
}
}
v___jp_5413_:
{
lean_object* v___x_5416_; 
v___x_5416_ = l_Lean_Compiler_LCNF_replaceFVars(v___x_5356_, v_fst_5414_, v_snd_5415_, v___x_5412_, v___y_5332_, v___y_5333_, v___y_5334_, v___y_5335_);
lean_dec_ref(v_snd_5415_);
if (lean_obj_tag(v___x_5416_) == 0)
{
lean_object* v_a_5417_; lean_object* v___x_5418_; 
v_a_5417_ = lean_ctor_get(v___x_5416_, 0);
lean_inc(v_a_5417_);
lean_dec_ref_known(v___x_5416_, 1);
lean_inc_ref(v_a_5340_);
v___x_5418_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_a_5340_, v_a_5417_);
v_a_5342_ = v___x_5418_;
goto v___jp_5341_;
}
else
{
lean_object* v_a_5419_; lean_object* v___x_5421_; uint8_t v_isShared_5422_; uint8_t v_isSharedCheck_5426_; 
lean_dec_ref(v_as_5331_);
lean_dec(v_i_5330_);
lean_dec(v_discr_5328_);
lean_dec_ref(v_resultType_5326_);
v_a_5419_ = lean_ctor_get(v___x_5416_, 0);
v_isSharedCheck_5426_ = !lean_is_exclusive(v___x_5416_);
if (v_isSharedCheck_5426_ == 0)
{
v___x_5421_ = v___x_5416_;
v_isShared_5422_ = v_isSharedCheck_5426_;
goto v_resetjp_5420_;
}
else
{
lean_inc(v_a_5419_);
lean_dec(v___x_5416_);
v___x_5421_ = lean_box(0);
v_isShared_5422_ = v_isSharedCheck_5426_;
goto v_resetjp_5420_;
}
v_resetjp_5420_:
{
lean_object* v___x_5424_; 
if (v_isShared_5422_ == 0)
{
v___x_5424_ = v___x_5421_;
goto v_reusejp_5423_;
}
else
{
lean_object* v_reuseFailAlloc_5425_; 
v_reuseFailAlloc_5425_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5425_, 0, v_a_5419_);
v___x_5424_ = v_reuseFailAlloc_5425_;
goto v_reusejp_5423_;
}
v_reusejp_5423_:
{
return v___x_5424_;
}
}
}
}
}
else
{
lean_object* v_a_5465_; lean_object* v___x_5467_; uint8_t v_isShared_5468_; uint8_t v_isSharedCheck_5472_; 
lean_dec_ref(v_as_5331_);
lean_dec(v_i_5330_);
lean_dec(v_discr_5328_);
lean_dec_ref(v_resultType_5326_);
v_a_5465_ = lean_ctor_get(v___x_5409_, 0);
v_isSharedCheck_5472_ = !lean_is_exclusive(v___x_5409_);
if (v_isSharedCheck_5472_ == 0)
{
v___x_5467_ = v___x_5409_;
v_isShared_5468_ = v_isSharedCheck_5472_;
goto v_resetjp_5466_;
}
else
{
lean_inc(v_a_5465_);
lean_dec(v___x_5409_);
v___x_5467_ = lean_box(0);
v_isShared_5468_ = v_isSharedCheck_5472_;
goto v_resetjp_5466_;
}
v_resetjp_5466_:
{
lean_object* v___x_5470_; 
if (v_isShared_5468_ == 0)
{
v___x_5470_ = v___x_5467_;
goto v_reusejp_5469_;
}
else
{
lean_object* v_reuseFailAlloc_5471_; 
v_reuseFailAlloc_5471_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5471_, 0, v_a_5465_);
v___x_5470_ = v_reuseFailAlloc_5471_;
goto v_reusejp_5469_;
}
v_reusejp_5469_:
{
return v___x_5470_;
}
}
}
}
v___jp_5357_:
{
lean_object* v___x_5360_; 
v___x_5360_ = l_Lean_Compiler_LCNF_eraseCode___redArg(v___x_5356_, v___y_5359_, v___y_5358_);
lean_dec_ref(v___y_5359_);
if (lean_obj_tag(v___x_5360_) == 0)
{
lean_object* v___x_5361_; lean_object* v___x_5362_; 
lean_dec_ref_known(v___x_5360_, 1);
lean_inc_ref(v_resultType_5326_);
v___x_5361_ = lean_alloc_ctor(6, 1, 0);
lean_ctor_set(v___x_5361_, 0, v_resultType_5326_);
lean_inc_ref(v_a_5340_);
v___x_5362_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_a_5340_, v___x_5361_);
v_a_5342_ = v___x_5362_;
goto v___jp_5341_;
}
else
{
lean_object* v_a_5363_; lean_object* v___x_5365_; uint8_t v_isShared_5366_; uint8_t v_isSharedCheck_5370_; 
lean_dec_ref(v_as_5331_);
lean_dec(v_i_5330_);
lean_dec(v_discr_5328_);
lean_dec_ref(v_resultType_5326_);
v_a_5363_ = lean_ctor_get(v___x_5360_, 0);
v_isSharedCheck_5370_ = !lean_is_exclusive(v___x_5360_);
if (v_isSharedCheck_5370_ == 0)
{
v___x_5365_ = v___x_5360_;
v_isShared_5366_ = v_isSharedCheck_5370_;
goto v_resetjp_5364_;
}
else
{
lean_inc(v_a_5363_);
lean_dec(v___x_5360_);
v___x_5365_ = lean_box(0);
v_isShared_5366_ = v_isSharedCheck_5370_;
goto v_resetjp_5364_;
}
v_resetjp_5364_:
{
lean_object* v___x_5368_; 
if (v_isShared_5366_ == 0)
{
v___x_5368_ = v___x_5365_;
goto v_reusejp_5367_;
}
else
{
lean_object* v_reuseFailAlloc_5369_; 
v_reuseFailAlloc_5369_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5369_, 0, v_a_5363_);
v___x_5368_ = v_reuseFailAlloc_5369_;
goto v_reusejp_5367_;
}
v_reusejp_5367_:
{
return v___x_5368_;
}
}
}
}
}
else
{
lean_object* v_code_5473_; lean_object* v___x_5474_; 
v_code_5473_ = lean_ctor_get(v_a_5340_, 0);
lean_inc_ref(v_code_5473_);
v___x_5474_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go(v_assignment_5329_, v_code_5473_, v___y_5332_, v___y_5333_, v___y_5334_, v___y_5335_);
if (lean_obj_tag(v___x_5474_) == 0)
{
lean_object* v_a_5475_; lean_object* v___x_5476_; 
v_a_5475_ = lean_ctor_get(v___x_5474_, 0);
lean_inc(v_a_5475_);
lean_dec_ref_known(v___x_5474_, 1);
lean_inc_ref(v_a_5340_);
v___x_5476_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_a_5340_, v_a_5475_);
v_a_5342_ = v___x_5476_;
goto v___jp_5341_;
}
else
{
lean_object* v_a_5477_; lean_object* v___x_5479_; uint8_t v_isShared_5480_; uint8_t v_isSharedCheck_5484_; 
lean_dec_ref(v_as_5331_);
lean_dec(v_i_5330_);
lean_dec(v_discr_5328_);
lean_dec_ref(v_resultType_5326_);
v_a_5477_ = lean_ctor_get(v___x_5474_, 0);
v_isSharedCheck_5484_ = !lean_is_exclusive(v___x_5474_);
if (v_isSharedCheck_5484_ == 0)
{
v___x_5479_ = v___x_5474_;
v_isShared_5480_ = v_isSharedCheck_5484_;
goto v_resetjp_5478_;
}
else
{
lean_inc(v_a_5477_);
lean_dec(v___x_5474_);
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
v___jp_5341_:
{
size_t v___x_5343_; size_t v___x_5344_; uint8_t v___x_5345_; 
v___x_5343_ = lean_ptr_addr(v_a_5340_);
v___x_5344_ = lean_ptr_addr(v_a_5342_);
v___x_5345_ = lean_usize_dec_eq(v___x_5343_, v___x_5344_);
if (v___x_5345_ == 0)
{
lean_object* v___x_5346_; lean_object* v___x_5347_; lean_object* v___x_5348_; 
v___x_5346_ = lean_unsigned_to_nat(1u);
v___x_5347_ = lean_nat_add(v_i_5330_, v___x_5346_);
v___x_5348_ = lean_array_fset(v_as_5331_, v_i_5330_, v_a_5342_);
lean_dec(v_i_5330_);
v_i_5330_ = v___x_5347_;
v_as_5331_ = v___x_5348_;
goto _start;
}
else
{
lean_object* v___x_5350_; lean_object* v___x_5351_; 
lean_dec_ref(v_a_5342_);
v___x_5350_ = lean_unsigned_to_nat(1u);
v___x_5351_ = lean_nat_add(v_i_5330_, v___x_5350_);
lean_dec(v_i_5330_);
v_i_5330_ = v___x_5351_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go(lean_object* v_assignment_5485_, lean_object* v_code_5486_, lean_object* v_a_5487_, lean_object* v_a_5488_, lean_object* v_a_5489_, lean_object* v_a_5490_){
_start:
{
lean_object* v_decl_5493_; lean_object* v_k_5494_; lean_object* v___y_5495_; lean_object* v___y_5496_; lean_object* v___y_5497_; lean_object* v___y_5498_; 
switch(lean_obj_tag(v_code_5486_))
{
case 0:
{
lean_object* v_decl_5606_; lean_object* v_k_5607_; lean_object* v___x_5608_; 
v_decl_5606_ = lean_ctor_get(v_code_5486_, 0);
v_k_5607_ = lean_ctor_get(v_code_5486_, 1);
lean_inc_ref(v_k_5607_);
v___x_5608_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go(v_assignment_5485_, v_k_5607_, v_a_5487_, v_a_5488_, v_a_5489_, v_a_5490_);
if (lean_obj_tag(v___x_5608_) == 0)
{
lean_object* v_a_5609_; lean_object* v___x_5611_; uint8_t v_isShared_5612_; uint8_t v_isSharedCheck_5646_; 
v_a_5609_ = lean_ctor_get(v___x_5608_, 0);
v_isSharedCheck_5646_ = !lean_is_exclusive(v___x_5608_);
if (v_isSharedCheck_5646_ == 0)
{
v___x_5611_ = v___x_5608_;
v_isShared_5612_ = v_isSharedCheck_5646_;
goto v_resetjp_5610_;
}
else
{
lean_inc(v_a_5609_);
lean_dec(v___x_5608_);
v___x_5611_ = lean_box(0);
v_isShared_5612_ = v_isSharedCheck_5646_;
goto v_resetjp_5610_;
}
v_resetjp_5610_:
{
size_t v___x_5613_; size_t v___x_5614_; uint8_t v___x_5615_; 
v___x_5613_ = lean_ptr_addr(v_k_5607_);
v___x_5614_ = lean_ptr_addr(v_a_5609_);
v___x_5615_ = lean_usize_dec_eq(v___x_5613_, v___x_5614_);
if (v___x_5615_ == 0)
{
lean_object* v___x_5617_; uint8_t v_isShared_5618_; uint8_t v_isSharedCheck_5625_; 
lean_inc_ref(v_decl_5606_);
v_isSharedCheck_5625_ = !lean_is_exclusive(v_code_5486_);
if (v_isSharedCheck_5625_ == 0)
{
lean_object* v_unused_5626_; lean_object* v_unused_5627_; 
v_unused_5626_ = lean_ctor_get(v_code_5486_, 1);
lean_dec(v_unused_5626_);
v_unused_5627_ = lean_ctor_get(v_code_5486_, 0);
lean_dec(v_unused_5627_);
v___x_5617_ = v_code_5486_;
v_isShared_5618_ = v_isSharedCheck_5625_;
goto v_resetjp_5616_;
}
else
{
lean_dec(v_code_5486_);
v___x_5617_ = lean_box(0);
v_isShared_5618_ = v_isSharedCheck_5625_;
goto v_resetjp_5616_;
}
v_resetjp_5616_:
{
lean_object* v___x_5620_; 
if (v_isShared_5618_ == 0)
{
lean_ctor_set(v___x_5617_, 1, v_a_5609_);
v___x_5620_ = v___x_5617_;
goto v_reusejp_5619_;
}
else
{
lean_object* v_reuseFailAlloc_5624_; 
v_reuseFailAlloc_5624_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5624_, 0, v_decl_5606_);
lean_ctor_set(v_reuseFailAlloc_5624_, 1, v_a_5609_);
v___x_5620_ = v_reuseFailAlloc_5624_;
goto v_reusejp_5619_;
}
v_reusejp_5619_:
{
lean_object* v___x_5622_; 
if (v_isShared_5612_ == 0)
{
lean_ctor_set(v___x_5611_, 0, v___x_5620_);
v___x_5622_ = v___x_5611_;
goto v_reusejp_5621_;
}
else
{
lean_object* v_reuseFailAlloc_5623_; 
v_reuseFailAlloc_5623_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5623_, 0, v___x_5620_);
v___x_5622_ = v_reuseFailAlloc_5623_;
goto v_reusejp_5621_;
}
v_reusejp_5621_:
{
return v___x_5622_;
}
}
}
}
else
{
size_t v___x_5628_; size_t v___x_5629_; uint8_t v___x_5630_; 
v___x_5628_ = lean_ptr_addr(v_decl_5606_);
v___x_5629_ = lean_ptr_addr(v_decl_5606_);
v___x_5630_ = lean_usize_dec_eq(v___x_5628_, v___x_5629_);
if (v___x_5630_ == 0)
{
lean_object* v___x_5632_; uint8_t v_isShared_5633_; uint8_t v_isSharedCheck_5640_; 
lean_inc_ref(v_decl_5606_);
v_isSharedCheck_5640_ = !lean_is_exclusive(v_code_5486_);
if (v_isSharedCheck_5640_ == 0)
{
lean_object* v_unused_5641_; lean_object* v_unused_5642_; 
v_unused_5641_ = lean_ctor_get(v_code_5486_, 1);
lean_dec(v_unused_5641_);
v_unused_5642_ = lean_ctor_get(v_code_5486_, 0);
lean_dec(v_unused_5642_);
v___x_5632_ = v_code_5486_;
v_isShared_5633_ = v_isSharedCheck_5640_;
goto v_resetjp_5631_;
}
else
{
lean_dec(v_code_5486_);
v___x_5632_ = lean_box(0);
v_isShared_5633_ = v_isSharedCheck_5640_;
goto v_resetjp_5631_;
}
v_resetjp_5631_:
{
lean_object* v___x_5635_; 
if (v_isShared_5633_ == 0)
{
lean_ctor_set(v___x_5632_, 1, v_a_5609_);
v___x_5635_ = v___x_5632_;
goto v_reusejp_5634_;
}
else
{
lean_object* v_reuseFailAlloc_5639_; 
v_reuseFailAlloc_5639_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5639_, 0, v_decl_5606_);
lean_ctor_set(v_reuseFailAlloc_5639_, 1, v_a_5609_);
v___x_5635_ = v_reuseFailAlloc_5639_;
goto v_reusejp_5634_;
}
v_reusejp_5634_:
{
lean_object* v___x_5637_; 
if (v_isShared_5612_ == 0)
{
lean_ctor_set(v___x_5611_, 0, v___x_5635_);
v___x_5637_ = v___x_5611_;
goto v_reusejp_5636_;
}
else
{
lean_object* v_reuseFailAlloc_5638_; 
v_reuseFailAlloc_5638_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5638_, 0, v___x_5635_);
v___x_5637_ = v_reuseFailAlloc_5638_;
goto v_reusejp_5636_;
}
v_reusejp_5636_:
{
return v___x_5637_;
}
}
}
}
else
{
lean_object* v___x_5644_; 
lean_dec(v_a_5609_);
if (v_isShared_5612_ == 0)
{
lean_ctor_set(v___x_5611_, 0, v_code_5486_);
v___x_5644_ = v___x_5611_;
goto v_reusejp_5643_;
}
else
{
lean_object* v_reuseFailAlloc_5645_; 
v_reuseFailAlloc_5645_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5645_, 0, v_code_5486_);
v___x_5644_ = v_reuseFailAlloc_5645_;
goto v_reusejp_5643_;
}
v_reusejp_5643_:
{
return v___x_5644_;
}
}
}
}
}
else
{
lean_dec_ref_known(v_code_5486_, 2);
return v___x_5608_;
}
}
case 1:
{
lean_object* v_decl_5647_; lean_object* v_k_5648_; 
v_decl_5647_ = lean_ctor_get(v_code_5486_, 0);
v_k_5648_ = lean_ctor_get(v_code_5486_, 1);
lean_inc_ref(v_k_5648_);
lean_inc_ref(v_decl_5647_);
v_decl_5493_ = v_decl_5647_;
v_k_5494_ = v_k_5648_;
v___y_5495_ = v_a_5487_;
v___y_5496_ = v_a_5488_;
v___y_5497_ = v_a_5489_;
v___y_5498_ = v_a_5490_;
goto v___jp_5492_;
}
case 2:
{
lean_object* v_decl_5649_; lean_object* v_k_5650_; 
v_decl_5649_ = lean_ctor_get(v_code_5486_, 0);
v_k_5650_ = lean_ctor_get(v_code_5486_, 1);
lean_inc_ref(v_k_5650_);
lean_inc_ref(v_decl_5649_);
v_decl_5493_ = v_decl_5649_;
v_k_5494_ = v_k_5650_;
v___y_5495_ = v_a_5487_;
v___y_5496_ = v_a_5488_;
v___y_5497_ = v_a_5489_;
v___y_5498_ = v_a_5490_;
goto v___jp_5492_;
}
case 4:
{
lean_object* v_cases_5651_; lean_object* v_typeName_5652_; lean_object* v_resultType_5653_; lean_object* v_discr_5654_; lean_object* v_alts_5655_; lean_object* v___x_5657_; uint8_t v_isShared_5658_; uint8_t v_isSharedCheck_5696_; 
v_cases_5651_ = lean_ctor_get(v_code_5486_, 0);
lean_inc_ref(v_cases_5651_);
v_typeName_5652_ = lean_ctor_get(v_cases_5651_, 0);
v_resultType_5653_ = lean_ctor_get(v_cases_5651_, 1);
v_discr_5654_ = lean_ctor_get(v_cases_5651_, 2);
v_alts_5655_ = lean_ctor_get(v_cases_5651_, 3);
v_isSharedCheck_5696_ = !lean_is_exclusive(v_cases_5651_);
if (v_isSharedCheck_5696_ == 0)
{
v___x_5657_ = v_cases_5651_;
v_isShared_5658_ = v_isSharedCheck_5696_;
goto v_resetjp_5656_;
}
else
{
lean_inc(v_alts_5655_);
lean_inc(v_discr_5654_);
lean_inc(v_resultType_5653_);
lean_inc(v_typeName_5652_);
lean_dec(v_cases_5651_);
v___x_5657_ = lean_box(0);
v_isShared_5658_ = v_isSharedCheck_5696_;
goto v_resetjp_5656_;
}
v_resetjp_5656_:
{
lean_object* v___x_5659_; lean_object* v_discrVal_5660_; lean_object* v___x_5661_; lean_object* v___x_5662_; 
v___x_5659_ = lean_box(0);
v_discrVal_5660_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0___redArg(v_assignment_5485_, v_discr_5654_, v___x_5659_);
v___x_5661_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_alts_5655_);
lean_inc(v_discr_5654_);
lean_inc_ref(v_resultType_5653_);
v___x_5662_ = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__5(v_resultType_5653_, v_discrVal_5660_, v_discr_5654_, v_assignment_5485_, v___x_5661_, v_alts_5655_, v_a_5487_, v_a_5488_, v_a_5489_, v_a_5490_);
lean_dec(v_discrVal_5660_);
if (lean_obj_tag(v___x_5662_) == 0)
{
lean_object* v_a_5663_; lean_object* v___x_5665_; uint8_t v_isShared_5666_; uint8_t v_isSharedCheck_5687_; 
v_a_5663_ = lean_ctor_get(v___x_5662_, 0);
v_isSharedCheck_5687_ = !lean_is_exclusive(v___x_5662_);
if (v_isSharedCheck_5687_ == 0)
{
v___x_5665_ = v___x_5662_;
v_isShared_5666_ = v_isSharedCheck_5687_;
goto v_resetjp_5664_;
}
else
{
lean_inc(v_a_5663_);
lean_dec(v___x_5662_);
v___x_5665_ = lean_box(0);
v_isShared_5666_ = v_isSharedCheck_5687_;
goto v_resetjp_5664_;
}
v_resetjp_5664_:
{
size_t v___x_5667_; size_t v___x_5668_; uint8_t v___x_5669_; 
v___x_5667_ = lean_ptr_addr(v_alts_5655_);
lean_dec_ref(v_alts_5655_);
v___x_5668_ = lean_ptr_addr(v_a_5663_);
v___x_5669_ = lean_usize_dec_eq(v___x_5667_, v___x_5668_);
if (v___x_5669_ == 0)
{
lean_object* v___x_5671_; uint8_t v_isShared_5672_; uint8_t v_isSharedCheck_5682_; 
v_isSharedCheck_5682_ = !lean_is_exclusive(v_code_5486_);
if (v_isSharedCheck_5682_ == 0)
{
lean_object* v_unused_5683_; 
v_unused_5683_ = lean_ctor_get(v_code_5486_, 0);
lean_dec(v_unused_5683_);
v___x_5671_ = v_code_5486_;
v_isShared_5672_ = v_isSharedCheck_5682_;
goto v_resetjp_5670_;
}
else
{
lean_dec(v_code_5486_);
v___x_5671_ = lean_box(0);
v_isShared_5672_ = v_isSharedCheck_5682_;
goto v_resetjp_5670_;
}
v_resetjp_5670_:
{
lean_object* v___x_5674_; 
if (v_isShared_5658_ == 0)
{
lean_ctor_set(v___x_5657_, 3, v_a_5663_);
v___x_5674_ = v___x_5657_;
goto v_reusejp_5673_;
}
else
{
lean_object* v_reuseFailAlloc_5681_; 
v_reuseFailAlloc_5681_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_5681_, 0, v_typeName_5652_);
lean_ctor_set(v_reuseFailAlloc_5681_, 1, v_resultType_5653_);
lean_ctor_set(v_reuseFailAlloc_5681_, 2, v_discr_5654_);
lean_ctor_set(v_reuseFailAlloc_5681_, 3, v_a_5663_);
v___x_5674_ = v_reuseFailAlloc_5681_;
goto v_reusejp_5673_;
}
v_reusejp_5673_:
{
lean_object* v___x_5676_; 
if (v_isShared_5672_ == 0)
{
lean_ctor_set(v___x_5671_, 0, v___x_5674_);
v___x_5676_ = v___x_5671_;
goto v_reusejp_5675_;
}
else
{
lean_object* v_reuseFailAlloc_5680_; 
v_reuseFailAlloc_5680_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5680_, 0, v___x_5674_);
v___x_5676_ = v_reuseFailAlloc_5680_;
goto v_reusejp_5675_;
}
v_reusejp_5675_:
{
lean_object* v___x_5678_; 
if (v_isShared_5666_ == 0)
{
lean_ctor_set(v___x_5665_, 0, v___x_5676_);
v___x_5678_ = v___x_5665_;
goto v_reusejp_5677_;
}
else
{
lean_object* v_reuseFailAlloc_5679_; 
v_reuseFailAlloc_5679_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5679_, 0, v___x_5676_);
v___x_5678_ = v_reuseFailAlloc_5679_;
goto v_reusejp_5677_;
}
v_reusejp_5677_:
{
return v___x_5678_;
}
}
}
}
}
else
{
lean_object* v___x_5685_; 
lean_dec(v_a_5663_);
lean_del_object(v___x_5657_);
lean_dec(v_discr_5654_);
lean_dec_ref(v_resultType_5653_);
lean_dec(v_typeName_5652_);
if (v_isShared_5666_ == 0)
{
lean_ctor_set(v___x_5665_, 0, v_code_5486_);
v___x_5685_ = v___x_5665_;
goto v_reusejp_5684_;
}
else
{
lean_object* v_reuseFailAlloc_5686_; 
v_reuseFailAlloc_5686_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5686_, 0, v_code_5486_);
v___x_5685_ = v_reuseFailAlloc_5686_;
goto v_reusejp_5684_;
}
v_reusejp_5684_:
{
return v___x_5685_;
}
}
}
}
else
{
lean_object* v_a_5688_; lean_object* v___x_5690_; uint8_t v_isShared_5691_; uint8_t v_isSharedCheck_5695_; 
lean_del_object(v___x_5657_);
lean_dec_ref(v_alts_5655_);
lean_dec(v_discr_5654_);
lean_dec_ref(v_resultType_5653_);
lean_dec(v_typeName_5652_);
lean_dec_ref_known(v_code_5486_, 1);
v_a_5688_ = lean_ctor_get(v___x_5662_, 0);
v_isSharedCheck_5695_ = !lean_is_exclusive(v___x_5662_);
if (v_isSharedCheck_5695_ == 0)
{
v___x_5690_ = v___x_5662_;
v_isShared_5691_ = v_isSharedCheck_5695_;
goto v_resetjp_5689_;
}
else
{
lean_inc(v_a_5688_);
lean_dec(v___x_5662_);
v___x_5690_ = lean_box(0);
v_isShared_5691_ = v_isSharedCheck_5695_;
goto v_resetjp_5689_;
}
v_resetjp_5689_:
{
lean_object* v___x_5693_; 
if (v_isShared_5691_ == 0)
{
v___x_5693_ = v___x_5690_;
goto v_reusejp_5692_;
}
else
{
lean_object* v_reuseFailAlloc_5694_; 
v_reuseFailAlloc_5694_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5694_, 0, v_a_5688_);
v___x_5693_ = v_reuseFailAlloc_5694_;
goto v_reusejp_5692_;
}
v_reusejp_5692_:
{
return v___x_5693_;
}
}
}
}
}
default: 
{
lean_object* v___x_5697_; 
v___x_5697_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5697_, 0, v_code_5486_);
return v___x_5697_;
}
}
v___jp_5492_:
{
lean_object* v_params_5499_; lean_object* v_type_5500_; lean_object* v_value_5501_; uint8_t v___x_5502_; lean_object* v___x_5503_; 
v_params_5499_ = lean_ctor_get(v_decl_5493_, 2);
lean_inc_ref(v_params_5499_);
v_type_5500_ = lean_ctor_get(v_decl_5493_, 3);
lean_inc_ref(v_type_5500_);
v_value_5501_ = lean_ctor_get(v_decl_5493_, 4);
v___x_5502_ = 0;
lean_inc_ref(v_value_5501_);
v___x_5503_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go(v_assignment_5485_, v_value_5501_, v___y_5495_, v___y_5496_, v___y_5497_, v___y_5498_);
if (lean_obj_tag(v___x_5503_) == 0)
{
lean_object* v_a_5504_; lean_object* v___x_5505_; 
v_a_5504_ = lean_ctor_get(v___x_5503_, 0);
lean_inc(v_a_5504_);
lean_dec_ref_known(v___x_5503_, 1);
v___x_5505_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v___x_5502_, v_decl_5493_, v_type_5500_, v_params_5499_, v_a_5504_, v___y_5496_);
if (lean_obj_tag(v___x_5505_) == 0)
{
lean_object* v_a_5506_; lean_object* v___x_5507_; 
v_a_5506_ = lean_ctor_get(v___x_5505_, 0);
lean_inc(v_a_5506_);
lean_dec_ref_known(v___x_5505_, 1);
v___x_5507_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go(v_assignment_5485_, v_k_5494_, v___y_5495_, v___y_5496_, v___y_5497_, v___y_5498_);
if (lean_obj_tag(v___x_5507_) == 0)
{
switch(lean_obj_tag(v_code_5486_))
{
case 1:
{
lean_object* v_a_5508_; lean_object* v___x_5510_; uint8_t v_isShared_5511_; uint8_t v_isSharedCheck_5547_; 
v_a_5508_ = lean_ctor_get(v___x_5507_, 0);
v_isSharedCheck_5547_ = !lean_is_exclusive(v___x_5507_);
if (v_isSharedCheck_5547_ == 0)
{
v___x_5510_ = v___x_5507_;
v_isShared_5511_ = v_isSharedCheck_5547_;
goto v_resetjp_5509_;
}
else
{
lean_inc(v_a_5508_);
lean_dec(v___x_5507_);
v___x_5510_ = lean_box(0);
v_isShared_5511_ = v_isSharedCheck_5547_;
goto v_resetjp_5509_;
}
v_resetjp_5509_:
{
lean_object* v_decl_5512_; lean_object* v_k_5513_; size_t v___x_5514_; size_t v___x_5515_; uint8_t v___x_5516_; 
v_decl_5512_ = lean_ctor_get(v_code_5486_, 0);
v_k_5513_ = lean_ctor_get(v_code_5486_, 1);
v___x_5514_ = lean_ptr_addr(v_k_5513_);
v___x_5515_ = lean_ptr_addr(v_a_5508_);
v___x_5516_ = lean_usize_dec_eq(v___x_5514_, v___x_5515_);
if (v___x_5516_ == 0)
{
lean_object* v___x_5518_; uint8_t v_isShared_5519_; uint8_t v_isSharedCheck_5526_; 
v_isSharedCheck_5526_ = !lean_is_exclusive(v_code_5486_);
if (v_isSharedCheck_5526_ == 0)
{
lean_object* v_unused_5527_; lean_object* v_unused_5528_; 
v_unused_5527_ = lean_ctor_get(v_code_5486_, 1);
lean_dec(v_unused_5527_);
v_unused_5528_ = lean_ctor_get(v_code_5486_, 0);
lean_dec(v_unused_5528_);
v___x_5518_ = v_code_5486_;
v_isShared_5519_ = v_isSharedCheck_5526_;
goto v_resetjp_5517_;
}
else
{
lean_dec(v_code_5486_);
v___x_5518_ = lean_box(0);
v_isShared_5519_ = v_isSharedCheck_5526_;
goto v_resetjp_5517_;
}
v_resetjp_5517_:
{
lean_object* v___x_5521_; 
if (v_isShared_5519_ == 0)
{
lean_ctor_set(v___x_5518_, 1, v_a_5508_);
lean_ctor_set(v___x_5518_, 0, v_a_5506_);
v___x_5521_ = v___x_5518_;
goto v_reusejp_5520_;
}
else
{
lean_object* v_reuseFailAlloc_5525_; 
v_reuseFailAlloc_5525_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5525_, 0, v_a_5506_);
lean_ctor_set(v_reuseFailAlloc_5525_, 1, v_a_5508_);
v___x_5521_ = v_reuseFailAlloc_5525_;
goto v_reusejp_5520_;
}
v_reusejp_5520_:
{
lean_object* v___x_5523_; 
if (v_isShared_5511_ == 0)
{
lean_ctor_set(v___x_5510_, 0, v___x_5521_);
v___x_5523_ = v___x_5510_;
goto v_reusejp_5522_;
}
else
{
lean_object* v_reuseFailAlloc_5524_; 
v_reuseFailAlloc_5524_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5524_, 0, v___x_5521_);
v___x_5523_ = v_reuseFailAlloc_5524_;
goto v_reusejp_5522_;
}
v_reusejp_5522_:
{
return v___x_5523_;
}
}
}
}
else
{
size_t v___x_5529_; size_t v___x_5530_; uint8_t v___x_5531_; 
v___x_5529_ = lean_ptr_addr(v_decl_5512_);
v___x_5530_ = lean_ptr_addr(v_a_5506_);
v___x_5531_ = lean_usize_dec_eq(v___x_5529_, v___x_5530_);
if (v___x_5531_ == 0)
{
lean_object* v___x_5533_; uint8_t v_isShared_5534_; uint8_t v_isSharedCheck_5541_; 
v_isSharedCheck_5541_ = !lean_is_exclusive(v_code_5486_);
if (v_isSharedCheck_5541_ == 0)
{
lean_object* v_unused_5542_; lean_object* v_unused_5543_; 
v_unused_5542_ = lean_ctor_get(v_code_5486_, 1);
lean_dec(v_unused_5542_);
v_unused_5543_ = lean_ctor_get(v_code_5486_, 0);
lean_dec(v_unused_5543_);
v___x_5533_ = v_code_5486_;
v_isShared_5534_ = v_isSharedCheck_5541_;
goto v_resetjp_5532_;
}
else
{
lean_dec(v_code_5486_);
v___x_5533_ = lean_box(0);
v_isShared_5534_ = v_isSharedCheck_5541_;
goto v_resetjp_5532_;
}
v_resetjp_5532_:
{
lean_object* v___x_5536_; 
if (v_isShared_5534_ == 0)
{
lean_ctor_set(v___x_5533_, 1, v_a_5508_);
lean_ctor_set(v___x_5533_, 0, v_a_5506_);
v___x_5536_ = v___x_5533_;
goto v_reusejp_5535_;
}
else
{
lean_object* v_reuseFailAlloc_5540_; 
v_reuseFailAlloc_5540_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5540_, 0, v_a_5506_);
lean_ctor_set(v_reuseFailAlloc_5540_, 1, v_a_5508_);
v___x_5536_ = v_reuseFailAlloc_5540_;
goto v_reusejp_5535_;
}
v_reusejp_5535_:
{
lean_object* v___x_5538_; 
if (v_isShared_5511_ == 0)
{
lean_ctor_set(v___x_5510_, 0, v___x_5536_);
v___x_5538_ = v___x_5510_;
goto v_reusejp_5537_;
}
else
{
lean_object* v_reuseFailAlloc_5539_; 
v_reuseFailAlloc_5539_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5539_, 0, v___x_5536_);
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
else
{
lean_object* v___x_5545_; 
lean_dec(v_a_5508_);
lean_dec(v_a_5506_);
if (v_isShared_5511_ == 0)
{
lean_ctor_set(v___x_5510_, 0, v_code_5486_);
v___x_5545_ = v___x_5510_;
goto v_reusejp_5544_;
}
else
{
lean_object* v_reuseFailAlloc_5546_; 
v_reuseFailAlloc_5546_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5546_, 0, v_code_5486_);
v___x_5545_ = v_reuseFailAlloc_5546_;
goto v_reusejp_5544_;
}
v_reusejp_5544_:
{
return v___x_5545_;
}
}
}
}
}
case 2:
{
lean_object* v_a_5548_; lean_object* v___x_5550_; uint8_t v_isShared_5551_; uint8_t v_isSharedCheck_5587_; 
v_a_5548_ = lean_ctor_get(v___x_5507_, 0);
v_isSharedCheck_5587_ = !lean_is_exclusive(v___x_5507_);
if (v_isSharedCheck_5587_ == 0)
{
v___x_5550_ = v___x_5507_;
v_isShared_5551_ = v_isSharedCheck_5587_;
goto v_resetjp_5549_;
}
else
{
lean_inc(v_a_5548_);
lean_dec(v___x_5507_);
v___x_5550_ = lean_box(0);
v_isShared_5551_ = v_isSharedCheck_5587_;
goto v_resetjp_5549_;
}
v_resetjp_5549_:
{
lean_object* v_decl_5552_; lean_object* v_k_5553_; size_t v___x_5554_; size_t v___x_5555_; uint8_t v___x_5556_; 
v_decl_5552_ = lean_ctor_get(v_code_5486_, 0);
v_k_5553_ = lean_ctor_get(v_code_5486_, 1);
v___x_5554_ = lean_ptr_addr(v_k_5553_);
v___x_5555_ = lean_ptr_addr(v_a_5548_);
v___x_5556_ = lean_usize_dec_eq(v___x_5554_, v___x_5555_);
if (v___x_5556_ == 0)
{
lean_object* v___x_5558_; uint8_t v_isShared_5559_; uint8_t v_isSharedCheck_5566_; 
v_isSharedCheck_5566_ = !lean_is_exclusive(v_code_5486_);
if (v_isSharedCheck_5566_ == 0)
{
lean_object* v_unused_5567_; lean_object* v_unused_5568_; 
v_unused_5567_ = lean_ctor_get(v_code_5486_, 1);
lean_dec(v_unused_5567_);
v_unused_5568_ = lean_ctor_get(v_code_5486_, 0);
lean_dec(v_unused_5568_);
v___x_5558_ = v_code_5486_;
v_isShared_5559_ = v_isSharedCheck_5566_;
goto v_resetjp_5557_;
}
else
{
lean_dec(v_code_5486_);
v___x_5558_ = lean_box(0);
v_isShared_5559_ = v_isSharedCheck_5566_;
goto v_resetjp_5557_;
}
v_resetjp_5557_:
{
lean_object* v___x_5561_; 
if (v_isShared_5559_ == 0)
{
lean_ctor_set(v___x_5558_, 1, v_a_5548_);
lean_ctor_set(v___x_5558_, 0, v_a_5506_);
v___x_5561_ = v___x_5558_;
goto v_reusejp_5560_;
}
else
{
lean_object* v_reuseFailAlloc_5565_; 
v_reuseFailAlloc_5565_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5565_, 0, v_a_5506_);
lean_ctor_set(v_reuseFailAlloc_5565_, 1, v_a_5548_);
v___x_5561_ = v_reuseFailAlloc_5565_;
goto v_reusejp_5560_;
}
v_reusejp_5560_:
{
lean_object* v___x_5563_; 
if (v_isShared_5551_ == 0)
{
lean_ctor_set(v___x_5550_, 0, v___x_5561_);
v___x_5563_ = v___x_5550_;
goto v_reusejp_5562_;
}
else
{
lean_object* v_reuseFailAlloc_5564_; 
v_reuseFailAlloc_5564_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5564_, 0, v___x_5561_);
v___x_5563_ = v_reuseFailAlloc_5564_;
goto v_reusejp_5562_;
}
v_reusejp_5562_:
{
return v___x_5563_;
}
}
}
}
else
{
size_t v___x_5569_; size_t v___x_5570_; uint8_t v___x_5571_; 
v___x_5569_ = lean_ptr_addr(v_decl_5552_);
v___x_5570_ = lean_ptr_addr(v_a_5506_);
v___x_5571_ = lean_usize_dec_eq(v___x_5569_, v___x_5570_);
if (v___x_5571_ == 0)
{
lean_object* v___x_5573_; uint8_t v_isShared_5574_; uint8_t v_isSharedCheck_5581_; 
v_isSharedCheck_5581_ = !lean_is_exclusive(v_code_5486_);
if (v_isSharedCheck_5581_ == 0)
{
lean_object* v_unused_5582_; lean_object* v_unused_5583_; 
v_unused_5582_ = lean_ctor_get(v_code_5486_, 1);
lean_dec(v_unused_5582_);
v_unused_5583_ = lean_ctor_get(v_code_5486_, 0);
lean_dec(v_unused_5583_);
v___x_5573_ = v_code_5486_;
v_isShared_5574_ = v_isSharedCheck_5581_;
goto v_resetjp_5572_;
}
else
{
lean_dec(v_code_5486_);
v___x_5573_ = lean_box(0);
v_isShared_5574_ = v_isSharedCheck_5581_;
goto v_resetjp_5572_;
}
v_resetjp_5572_:
{
lean_object* v___x_5576_; 
if (v_isShared_5574_ == 0)
{
lean_ctor_set(v___x_5573_, 1, v_a_5548_);
lean_ctor_set(v___x_5573_, 0, v_a_5506_);
v___x_5576_ = v___x_5573_;
goto v_reusejp_5575_;
}
else
{
lean_object* v_reuseFailAlloc_5580_; 
v_reuseFailAlloc_5580_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5580_, 0, v_a_5506_);
lean_ctor_set(v_reuseFailAlloc_5580_, 1, v_a_5548_);
v___x_5576_ = v_reuseFailAlloc_5580_;
goto v_reusejp_5575_;
}
v_reusejp_5575_:
{
lean_object* v___x_5578_; 
if (v_isShared_5551_ == 0)
{
lean_ctor_set(v___x_5550_, 0, v___x_5576_);
v___x_5578_ = v___x_5550_;
goto v_reusejp_5577_;
}
else
{
lean_object* v_reuseFailAlloc_5579_; 
v_reuseFailAlloc_5579_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5579_, 0, v___x_5576_);
v___x_5578_ = v_reuseFailAlloc_5579_;
goto v_reusejp_5577_;
}
v_reusejp_5577_:
{
return v___x_5578_;
}
}
}
}
else
{
lean_object* v___x_5585_; 
lean_dec(v_a_5548_);
lean_dec(v_a_5506_);
if (v_isShared_5551_ == 0)
{
lean_ctor_set(v___x_5550_, 0, v_code_5486_);
v___x_5585_ = v___x_5550_;
goto v_reusejp_5584_;
}
else
{
lean_object* v_reuseFailAlloc_5586_; 
v_reuseFailAlloc_5586_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5586_, 0, v_code_5486_);
v___x_5585_ = v_reuseFailAlloc_5586_;
goto v_reusejp_5584_;
}
v_reusejp_5584_:
{
return v___x_5585_;
}
}
}
}
}
default: 
{
lean_object* v___x_5589_; uint8_t v_isShared_5590_; uint8_t v_isSharedCheck_5596_; 
lean_dec(v_a_5506_);
lean_dec_ref(v_code_5486_);
v_isSharedCheck_5596_ = !lean_is_exclusive(v___x_5507_);
if (v_isSharedCheck_5596_ == 0)
{
lean_object* v_unused_5597_; 
v_unused_5597_ = lean_ctor_get(v___x_5507_, 0);
lean_dec(v_unused_5597_);
v___x_5589_ = v___x_5507_;
v_isShared_5590_ = v_isSharedCheck_5596_;
goto v_resetjp_5588_;
}
else
{
lean_dec(v___x_5507_);
v___x_5589_ = lean_box(0);
v_isShared_5590_ = v_isSharedCheck_5596_;
goto v_resetjp_5588_;
}
v_resetjp_5588_:
{
lean_object* v___x_5591_; lean_object* v___x_5592_; lean_object* v___x_5594_; 
v___x_5591_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go___closed__2, &l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go___closed__2);
v___x_5592_ = l_panic___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__0(v___x_5591_);
if (v_isShared_5590_ == 0)
{
lean_ctor_set(v___x_5589_, 0, v___x_5592_);
v___x_5594_ = v___x_5589_;
goto v_reusejp_5593_;
}
else
{
lean_object* v_reuseFailAlloc_5595_; 
v_reuseFailAlloc_5595_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5595_, 0, v___x_5592_);
v___x_5594_ = v_reuseFailAlloc_5595_;
goto v_reusejp_5593_;
}
v_reusejp_5593_:
{
return v___x_5594_;
}
}
}
}
}
else
{
lean_dec(v_a_5506_);
lean_dec_ref(v_code_5486_);
return v___x_5507_;
}
}
else
{
lean_object* v_a_5598_; lean_object* v___x_5600_; uint8_t v_isShared_5601_; uint8_t v_isSharedCheck_5605_; 
lean_dec_ref(v_k_5494_);
lean_dec_ref(v_code_5486_);
v_a_5598_ = lean_ctor_get(v___x_5505_, 0);
v_isSharedCheck_5605_ = !lean_is_exclusive(v___x_5505_);
if (v_isSharedCheck_5605_ == 0)
{
v___x_5600_ = v___x_5505_;
v_isShared_5601_ = v_isSharedCheck_5605_;
goto v_resetjp_5599_;
}
else
{
lean_inc(v_a_5598_);
lean_dec(v___x_5505_);
v___x_5600_ = lean_box(0);
v_isShared_5601_ = v_isSharedCheck_5605_;
goto v_resetjp_5599_;
}
v_resetjp_5599_:
{
lean_object* v___x_5603_; 
if (v_isShared_5601_ == 0)
{
v___x_5603_ = v___x_5600_;
goto v_reusejp_5602_;
}
else
{
lean_object* v_reuseFailAlloc_5604_; 
v_reuseFailAlloc_5604_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5604_, 0, v_a_5598_);
v___x_5603_ = v_reuseFailAlloc_5604_;
goto v_reusejp_5602_;
}
v_reusejp_5602_:
{
return v___x_5603_;
}
}
}
}
else
{
lean_dec_ref(v_type_5500_);
lean_dec_ref(v_params_5499_);
lean_dec_ref(v_k_5494_);
lean_dec_ref(v_decl_5493_);
lean_dec_ref(v_code_5486_);
return v___x_5503_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go___boxed(lean_object* v_assignment_5698_, lean_object* v_code_5699_, lean_object* v_a_5700_, lean_object* v_a_5701_, lean_object* v_a_5702_, lean_object* v_a_5703_, lean_object* v_a_5704_){
_start:
{
lean_object* v_res_5705_; 
v_res_5705_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go(v_assignment_5698_, v_code_5699_, v_a_5700_, v_a_5701_, v_a_5702_, v_a_5703_);
lean_dec(v_a_5703_);
lean_dec_ref(v_a_5702_);
lean_dec(v_a_5701_);
lean_dec_ref(v_a_5700_);
lean_dec_ref(v_assignment_5698_);
return v_res_5705_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__5___boxed(lean_object* v_resultType_5706_, lean_object* v_discrVal_5707_, lean_object* v_discr_5708_, lean_object* v_assignment_5709_, lean_object* v_i_5710_, lean_object* v_as_5711_, lean_object* v___y_5712_, lean_object* v___y_5713_, lean_object* v___y_5714_, lean_object* v___y_5715_, lean_object* v___y_5716_){
_start:
{
lean_object* v_res_5717_; 
v_res_5717_ = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__5(v_resultType_5706_, v_discrVal_5707_, v_discr_5708_, v_assignment_5709_, v_i_5710_, v_as_5711_, v___y_5712_, v___y_5713_, v___y_5714_, v___y_5715_);
lean_dec(v___y_5715_);
lean_dec_ref(v___y_5714_);
lean_dec(v___y_5713_);
lean_dec_ref(v___y_5712_);
lean_dec_ref(v_assignment_5709_);
lean_dec(v_discrVal_5707_);
return v_res_5717_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1(lean_object* v_00_u03b2_5718_, lean_object* v_m_5719_, lean_object* v_a_5720_){
_start:
{
lean_object* v___x_5721_; 
v___x_5721_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1___redArg(v_m_5719_, v_a_5720_);
return v___x_5721_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1___boxed(lean_object* v_00_u03b2_5722_, lean_object* v_m_5723_, lean_object* v_a_5724_){
_start:
{
lean_object* v_res_5725_; 
v_res_5725_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1(v_00_u03b2_5722_, v_m_5723_, v_a_5724_);
lean_dec(v_a_5724_);
lean_dec_ref(v_m_5723_);
return v_res_5725_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__4(lean_object* v_as_5726_, size_t v_i_5727_, size_t v_stop_5728_, lean_object* v_b_5729_, lean_object* v___y_5730_, lean_object* v___y_5731_, lean_object* v___y_5732_, lean_object* v___y_5733_){
_start:
{
lean_object* v___x_5735_; 
v___x_5735_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__4___redArg(v_as_5726_, v_i_5727_, v_stop_5728_, v_b_5729_);
return v___x_5735_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__4___boxed(lean_object* v_as_5736_, lean_object* v_i_5737_, lean_object* v_stop_5738_, lean_object* v_b_5739_, lean_object* v___y_5740_, lean_object* v___y_5741_, lean_object* v___y_5742_, lean_object* v___y_5743_, lean_object* v___y_5744_){
_start:
{
size_t v_i_boxed_5745_; size_t v_stop_boxed_5746_; lean_object* v_res_5747_; 
v_i_boxed_5745_ = lean_unbox_usize(v_i_5737_);
lean_dec(v_i_5737_);
v_stop_boxed_5746_ = lean_unbox_usize(v_stop_5738_);
lean_dec(v_stop_5738_);
v_res_5747_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__4(v_as_5736_, v_i_boxed_5745_, v_stop_boxed_5746_, v_b_5739_, v___y_5740_, v___y_5741_, v___y_5742_, v___y_5743_);
lean_dec(v___y_5743_);
lean_dec_ref(v___y_5742_);
lean_dec(v___y_5741_);
lean_dec_ref(v___y_5740_);
lean_dec_ref(v_as_5736_);
return v_res_5747_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1_spec__1(lean_object* v_00_u03b2_5748_, lean_object* v_a_5749_, lean_object* v_x_5750_){
_start:
{
lean_object* v___x_5751_; 
v___x_5751_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1_spec__1___redArg(v_a_5749_, v_x_5750_);
return v___x_5751_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1_spec__1___boxed(lean_object* v_00_u03b2_5752_, lean_object* v_a_5753_, lean_object* v_x_5754_){
_start:
{
lean_object* v_res_5755_; 
v_res_5755_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1_spec__1(v_00_u03b2_5752_, v_a_5753_, v_x_5754_);
lean_dec(v_x_5754_);
lean_dec(v_a_5753_);
return v_res_5755_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__0___redArg(lean_object* v_f_5756_, lean_object* v_v_5757_, lean_object* v___y_5758_, lean_object* v___y_5759_, lean_object* v___y_5760_, lean_object* v___y_5761_){
_start:
{
if (lean_obj_tag(v_v_5757_) == 0)
{
lean_object* v_code_5763_; lean_object* v___x_5765_; uint8_t v_isShared_5766_; uint8_t v_isSharedCheck_5787_; 
v_code_5763_ = lean_ctor_get(v_v_5757_, 0);
v_isSharedCheck_5787_ = !lean_is_exclusive(v_v_5757_);
if (v_isSharedCheck_5787_ == 0)
{
v___x_5765_ = v_v_5757_;
v_isShared_5766_ = v_isSharedCheck_5787_;
goto v_resetjp_5764_;
}
else
{
lean_inc(v_code_5763_);
lean_dec(v_v_5757_);
v___x_5765_ = lean_box(0);
v_isShared_5766_ = v_isSharedCheck_5787_;
goto v_resetjp_5764_;
}
v_resetjp_5764_:
{
lean_object* v___x_5767_; 
lean_inc(v___y_5761_);
lean_inc_ref(v___y_5760_);
lean_inc(v___y_5759_);
lean_inc_ref(v___y_5758_);
v___x_5767_ = lean_apply_6(v_f_5756_, v_code_5763_, v___y_5758_, v___y_5759_, v___y_5760_, v___y_5761_, lean_box(0));
if (lean_obj_tag(v___x_5767_) == 0)
{
lean_object* v_a_5768_; lean_object* v___x_5770_; uint8_t v_isShared_5771_; uint8_t v_isSharedCheck_5778_; 
v_a_5768_ = lean_ctor_get(v___x_5767_, 0);
v_isSharedCheck_5778_ = !lean_is_exclusive(v___x_5767_);
if (v_isSharedCheck_5778_ == 0)
{
v___x_5770_ = v___x_5767_;
v_isShared_5771_ = v_isSharedCheck_5778_;
goto v_resetjp_5769_;
}
else
{
lean_inc(v_a_5768_);
lean_dec(v___x_5767_);
v___x_5770_ = lean_box(0);
v_isShared_5771_ = v_isSharedCheck_5778_;
goto v_resetjp_5769_;
}
v_resetjp_5769_:
{
lean_object* v___x_5773_; 
if (v_isShared_5766_ == 0)
{
lean_ctor_set(v___x_5765_, 0, v_a_5768_);
v___x_5773_ = v___x_5765_;
goto v_reusejp_5772_;
}
else
{
lean_object* v_reuseFailAlloc_5777_; 
v_reuseFailAlloc_5777_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5777_, 0, v_a_5768_);
v___x_5773_ = v_reuseFailAlloc_5777_;
goto v_reusejp_5772_;
}
v_reusejp_5772_:
{
lean_object* v___x_5775_; 
if (v_isShared_5771_ == 0)
{
lean_ctor_set(v___x_5770_, 0, v___x_5773_);
v___x_5775_ = v___x_5770_;
goto v_reusejp_5774_;
}
else
{
lean_object* v_reuseFailAlloc_5776_; 
v_reuseFailAlloc_5776_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5776_, 0, v___x_5773_);
v___x_5775_ = v_reuseFailAlloc_5776_;
goto v_reusejp_5774_;
}
v_reusejp_5774_:
{
return v___x_5775_;
}
}
}
}
else
{
lean_object* v_a_5779_; lean_object* v___x_5781_; uint8_t v_isShared_5782_; uint8_t v_isSharedCheck_5786_; 
lean_del_object(v___x_5765_);
v_a_5779_ = lean_ctor_get(v___x_5767_, 0);
v_isSharedCheck_5786_ = !lean_is_exclusive(v___x_5767_);
if (v_isSharedCheck_5786_ == 0)
{
v___x_5781_ = v___x_5767_;
v_isShared_5782_ = v_isSharedCheck_5786_;
goto v_resetjp_5780_;
}
else
{
lean_inc(v_a_5779_);
lean_dec(v___x_5767_);
v___x_5781_ = lean_box(0);
v_isShared_5782_ = v_isSharedCheck_5786_;
goto v_resetjp_5780_;
}
v_resetjp_5780_:
{
lean_object* v___x_5784_; 
if (v_isShared_5782_ == 0)
{
v___x_5784_ = v___x_5781_;
goto v_reusejp_5783_;
}
else
{
lean_object* v_reuseFailAlloc_5785_; 
v_reuseFailAlloc_5785_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5785_, 0, v_a_5779_);
v___x_5784_ = v_reuseFailAlloc_5785_;
goto v_reusejp_5783_;
}
v_reusejp_5783_:
{
return v___x_5784_;
}
}
}
}
}
else
{
lean_object* v___x_5788_; 
lean_dec_ref(v_f_5756_);
v___x_5788_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5788_, 0, v_v_5757_);
return v___x_5788_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__0___redArg___boxed(lean_object* v_f_5789_, lean_object* v_v_5790_, lean_object* v___y_5791_, lean_object* v___y_5792_, lean_object* v___y_5793_, lean_object* v___y_5794_, lean_object* v___y_5795_){
_start:
{
lean_object* v_res_5796_; 
v_res_5796_ = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__0___redArg(v_f_5789_, v_v_5790_, v___y_5791_, v___y_5792_, v___y_5793_, v___y_5794_);
lean_dec(v___y_5794_);
lean_dec_ref(v___y_5793_);
lean_dec(v___y_5792_);
lean_dec_ref(v___y_5791_);
return v_res_5796_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__0(uint8_t v_pu_5797_, lean_object* v_f_5798_, lean_object* v_v_5799_, lean_object* v___y_5800_, lean_object* v___y_5801_, lean_object* v___y_5802_, lean_object* v___y_5803_){
_start:
{
lean_object* v___x_5805_; 
v___x_5805_ = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__0___redArg(v_f_5798_, v_v_5799_, v___y_5800_, v___y_5801_, v___y_5802_, v___y_5803_);
return v___x_5805_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__0___boxed(lean_object* v_pu_5806_, lean_object* v_f_5807_, lean_object* v_v_5808_, lean_object* v___y_5809_, lean_object* v___y_5810_, lean_object* v___y_5811_, lean_object* v___y_5812_, lean_object* v___y_5813_){
_start:
{
uint8_t v_pu_boxed_5814_; lean_object* v_res_5815_; 
v_pu_boxed_5814_ = lean_unbox(v_pu_5806_);
v_res_5815_ = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__0(v_pu_boxed_5814_, v_f_5807_, v_v_5808_, v___y_5809_, v___y_5810_, v___y_5811_, v___y_5812_);
lean_dec(v___y_5812_);
lean_dec_ref(v___y_5811_);
lean_dec(v___y_5810_);
lean_dec_ref(v___y_5809_);
return v_res_5815_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__3(lean_object* v_x_5816_, lean_object* v_x_5817_){
_start:
{
if (lean_obj_tag(v_x_5817_) == 0)
{
return v_x_5816_;
}
else
{
lean_object* v_key_5818_; lean_object* v_value_5819_; lean_object* v_tail_5820_; lean_object* v___x_5821_; lean_object* v___x_5822_; 
v_key_5818_ = lean_ctor_get(v_x_5817_, 0);
v_value_5819_ = lean_ctor_get(v_x_5817_, 1);
v_tail_5820_ = lean_ctor_get(v_x_5817_, 2);
lean_inc(v_value_5819_);
lean_inc(v_key_5818_);
v___x_5821_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5821_, 0, v_key_5818_);
lean_ctor_set(v___x_5821_, 1, v_value_5819_);
v___x_5822_ = lean_array_push(v_x_5816_, v___x_5821_);
v_x_5816_ = v___x_5822_;
v_x_5817_ = v_tail_5820_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__3___boxed(lean_object* v_x_5824_, lean_object* v_x_5825_){
_start:
{
lean_object* v_res_5826_; 
v_res_5826_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__3(v_x_5824_, v_x_5825_);
lean_dec(v_x_5825_);
return v_res_5826_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__4(lean_object* v_as_5827_, size_t v_i_5828_, size_t v_stop_5829_, lean_object* v_b_5830_){
_start:
{
uint8_t v___x_5831_; 
v___x_5831_ = lean_usize_dec_eq(v_i_5828_, v_stop_5829_);
if (v___x_5831_ == 0)
{
lean_object* v___x_5832_; lean_object* v___x_5833_; size_t v___x_5834_; size_t v___x_5835_; 
v___x_5832_ = lean_array_uget_borrowed(v_as_5827_, v_i_5828_);
v___x_5833_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__3(v_b_5830_, v___x_5832_);
v___x_5834_ = ((size_t)1ULL);
v___x_5835_ = lean_usize_add(v_i_5828_, v___x_5834_);
v_i_5828_ = v___x_5835_;
v_b_5830_ = v___x_5833_;
goto _start;
}
else
{
return v_b_5830_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__4___boxed(lean_object* v_as_5837_, lean_object* v_i_5838_, lean_object* v_stop_5839_, lean_object* v_b_5840_){
_start:
{
size_t v_i_boxed_5841_; size_t v_stop_boxed_5842_; lean_object* v_res_5843_; 
v_i_boxed_5841_ = lean_unbox_usize(v_i_5838_);
lean_dec(v_i_5838_);
v_stop_boxed_5842_ = lean_unbox_usize(v_stop_5839_);
lean_dec(v_stop_5839_);
v_res_5843_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__4(v_as_5837_, v_i_boxed_5841_, v_stop_boxed_5842_, v_b_5840_);
lean_dec_ref(v_as_5837_);
return v_res_5843_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__1(uint8_t v_a_5844_, size_t v_sz_5845_, size_t v_i_5846_, lean_object* v_bs_5847_, lean_object* v___y_5848_, lean_object* v___y_5849_, lean_object* v___y_5850_, lean_object* v___y_5851_){
_start:
{
uint8_t v___x_5853_; 
v___x_5853_ = lean_usize_dec_lt(v_i_5846_, v_sz_5845_);
if (v___x_5853_ == 0)
{
lean_object* v___x_5854_; 
v___x_5854_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5854_, 0, v_bs_5847_);
return v___x_5854_;
}
else
{
lean_object* v_v_5855_; lean_object* v_fst_5856_; lean_object* v_snd_5857_; lean_object* v___x_5859_; uint8_t v_isShared_5860_; uint8_t v_isSharedCheck_5881_; 
v_v_5855_ = lean_array_uget(v_bs_5847_, v_i_5846_);
v_fst_5856_ = lean_ctor_get(v_v_5855_, 0);
v_snd_5857_ = lean_ctor_get(v_v_5855_, 1);
v_isSharedCheck_5881_ = !lean_is_exclusive(v_v_5855_);
if (v_isSharedCheck_5881_ == 0)
{
v___x_5859_ = v_v_5855_;
v_isShared_5860_ = v_isSharedCheck_5881_;
goto v_resetjp_5858_;
}
else
{
lean_inc(v_snd_5857_);
lean_inc(v_fst_5856_);
lean_dec(v_v_5855_);
v___x_5859_ = lean_box(0);
v_isShared_5860_ = v_isSharedCheck_5881_;
goto v_resetjp_5858_;
}
v_resetjp_5858_:
{
lean_object* v___x_5861_; lean_object* v_bs_x27_5862_; lean_object* v___x_5863_; 
v___x_5861_ = lean_unsigned_to_nat(0u);
v_bs_x27_5862_ = lean_array_uset(v_bs_5847_, v_i_5846_, v___x_5861_);
v___x_5863_ = l_Lean_Compiler_LCNF_getBinderName(v_fst_5856_, v___y_5848_, v___y_5849_, v___y_5850_, v___y_5851_);
if (lean_obj_tag(v___x_5863_) == 0)
{
lean_object* v_a_5864_; lean_object* v___x_5865_; lean_object* v___x_5867_; 
v_a_5864_ = lean_ctor_get(v___x_5863_, 0);
lean_inc(v_a_5864_);
lean_dec_ref_known(v___x_5863_, 1);
v___x_5865_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_a_5864_, v_a_5844_);
if (v_isShared_5860_ == 0)
{
lean_ctor_set(v___x_5859_, 0, v___x_5865_);
v___x_5867_ = v___x_5859_;
goto v_reusejp_5866_;
}
else
{
lean_object* v_reuseFailAlloc_5872_; 
v_reuseFailAlloc_5872_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5872_, 0, v___x_5865_);
lean_ctor_set(v_reuseFailAlloc_5872_, 1, v_snd_5857_);
v___x_5867_ = v_reuseFailAlloc_5872_;
goto v_reusejp_5866_;
}
v_reusejp_5866_:
{
size_t v___x_5868_; size_t v___x_5869_; lean_object* v___x_5870_; 
v___x_5868_ = ((size_t)1ULL);
v___x_5869_ = lean_usize_add(v_i_5846_, v___x_5868_);
v___x_5870_ = lean_array_uset(v_bs_x27_5862_, v_i_5846_, v___x_5867_);
v_i_5846_ = v___x_5869_;
v_bs_5847_ = v___x_5870_;
goto _start;
}
}
else
{
lean_object* v_a_5873_; lean_object* v___x_5875_; uint8_t v_isShared_5876_; uint8_t v_isSharedCheck_5880_; 
lean_dec_ref(v_bs_x27_5862_);
lean_del_object(v___x_5859_);
lean_dec(v_snd_5857_);
v_a_5873_ = lean_ctor_get(v___x_5863_, 0);
v_isSharedCheck_5880_ = !lean_is_exclusive(v___x_5863_);
if (v_isSharedCheck_5880_ == 0)
{
v___x_5875_ = v___x_5863_;
v_isShared_5876_ = v_isSharedCheck_5880_;
goto v_resetjp_5874_;
}
else
{
lean_inc(v_a_5873_);
lean_dec(v___x_5863_);
v___x_5875_ = lean_box(0);
v_isShared_5876_ = v_isSharedCheck_5880_;
goto v_resetjp_5874_;
}
v_resetjp_5874_:
{
lean_object* v___x_5878_; 
if (v_isShared_5876_ == 0)
{
v___x_5878_ = v___x_5875_;
goto v_reusejp_5877_;
}
else
{
lean_object* v_reuseFailAlloc_5879_; 
v_reuseFailAlloc_5879_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5879_, 0, v_a_5873_);
v___x_5878_ = v_reuseFailAlloc_5879_;
goto v_reusejp_5877_;
}
v_reusejp_5877_:
{
return v___x_5878_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__1___boxed(lean_object* v_a_5882_, lean_object* v_sz_5883_, lean_object* v_i_5884_, lean_object* v_bs_5885_, lean_object* v___y_5886_, lean_object* v___y_5887_, lean_object* v___y_5888_, lean_object* v___y_5889_, lean_object* v___y_5890_){
_start:
{
uint8_t v_a_2422__boxed_5891_; size_t v_sz_boxed_5892_; size_t v_i_boxed_5893_; lean_object* v_res_5894_; 
v_a_2422__boxed_5891_ = lean_unbox(v_a_5882_);
v_sz_boxed_5892_ = lean_unbox_usize(v_sz_5883_);
lean_dec(v_sz_5883_);
v_i_boxed_5893_ = lean_unbox_usize(v_i_5884_);
lean_dec(v_i_5884_);
v_res_5894_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__1(v_a_2422__boxed_5891_, v_sz_boxed_5892_, v_i_boxed_5893_, v_bs_5885_, v___y_5886_, v___y_5887_, v___y_5888_, v___y_5889_);
lean_dec(v___y_5889_);
lean_dec_ref(v___y_5888_);
lean_dec(v___y_5887_);
lean_dec_ref(v___y_5886_);
return v_res_5894_;
}
}
LEAN_EXPORT lean_object* l_Prod_repr___at___00Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2_spec__2___redArg(lean_object* v_x_5895_){
_start:
{
lean_object* v_fst_5896_; lean_object* v_snd_5897_; lean_object* v___x_5899_; uint8_t v_isShared_5900_; uint8_t v_isSharedCheck_5920_; 
v_fst_5896_ = lean_ctor_get(v_x_5895_, 0);
v_snd_5897_ = lean_ctor_get(v_x_5895_, 1);
v_isSharedCheck_5920_ = !lean_is_exclusive(v_x_5895_);
if (v_isSharedCheck_5920_ == 0)
{
v___x_5899_ = v_x_5895_;
v_isShared_5900_ = v_isSharedCheck_5920_;
goto v_resetjp_5898_;
}
else
{
lean_inc(v_snd_5897_);
lean_inc(v_fst_5896_);
lean_dec(v_x_5895_);
v___x_5899_ = lean_box(0);
v_isShared_5900_ = v_isSharedCheck_5920_;
goto v_resetjp_5898_;
}
v_resetjp_5898_:
{
lean_object* v___x_5901_; lean_object* v___x_5902_; lean_object* v___x_5903_; lean_object* v___x_5905_; 
v___x_5901_ = l_String_quote(v_fst_5896_);
v___x_5902_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_5902_, 0, v___x_5901_);
v___x_5903_ = lean_box(0);
if (v_isShared_5900_ == 0)
{
lean_ctor_set_tag(v___x_5899_, 1);
lean_ctor_set(v___x_5899_, 1, v___x_5903_);
lean_ctor_set(v___x_5899_, 0, v___x_5902_);
v___x_5905_ = v___x_5899_;
goto v_reusejp_5904_;
}
else
{
lean_object* v_reuseFailAlloc_5919_; 
v_reuseFailAlloc_5919_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5919_, 0, v___x_5902_);
lean_ctor_set(v_reuseFailAlloc_5919_, 1, v___x_5903_);
v___x_5905_ = v_reuseFailAlloc_5919_;
goto v_reusejp_5904_;
}
v_reusejp_5904_:
{
lean_object* v___x_5906_; lean_object* v___x_5907_; lean_object* v___x_5908_; lean_object* v___x_5909_; lean_object* v___x_5910_; lean_object* v___x_5911_; lean_object* v___x_5912_; lean_object* v___x_5913_; lean_object* v___x_5914_; lean_object* v___x_5915_; lean_object* v___x_5916_; uint8_t v___x_5917_; lean_object* v___x_5918_; 
v___x_5906_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat(v_snd_5897_);
v___x_5907_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5907_, 0, v___x_5906_);
lean_ctor_set(v___x_5907_, 1, v___x_5905_);
v___x_5908_ = l_List_reverse___redArg(v___x_5907_);
v___x_5909_ = ((lean_object*)(l_List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0___redArg___closed__5));
v___x_5910_ = l_Std_Format_joinSep___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat_spec__3(v___x_5908_, v___x_5909_);
v___x_5911_ = lean_obj_once(&l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__7, &l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__7_once, _init_l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__7);
v___x_5912_ = ((lean_object*)(l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__8));
v___x_5913_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5913_, 0, v___x_5912_);
lean_ctor_set(v___x_5913_, 1, v___x_5910_);
v___x_5914_ = ((lean_object*)(l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__9));
v___x_5915_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5915_, 0, v___x_5913_);
lean_ctor_set(v___x_5915_, 1, v___x_5914_);
v___x_5916_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5916_, 0, v___x_5911_);
lean_ctor_set(v___x_5916_, 1, v___x_5915_);
v___x_5917_ = 0;
v___x_5918_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5918_, 0, v___x_5916_);
lean_ctor_set_uint8(v___x_5918_, sizeof(void*)*1, v___x_5917_);
return v___x_5918_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2_spec__3_spec__4_spec__7(lean_object* v_x_5921_, lean_object* v_x_5922_, lean_object* v_x_5923_){
_start:
{
if (lean_obj_tag(v_x_5923_) == 0)
{
lean_dec(v_x_5921_);
return v_x_5922_;
}
else
{
lean_object* v_head_5924_; lean_object* v_tail_5925_; lean_object* v___x_5927_; uint8_t v_isShared_5928_; uint8_t v_isSharedCheck_5935_; 
v_head_5924_ = lean_ctor_get(v_x_5923_, 0);
v_tail_5925_ = lean_ctor_get(v_x_5923_, 1);
v_isSharedCheck_5935_ = !lean_is_exclusive(v_x_5923_);
if (v_isSharedCheck_5935_ == 0)
{
v___x_5927_ = v_x_5923_;
v_isShared_5928_ = v_isSharedCheck_5935_;
goto v_resetjp_5926_;
}
else
{
lean_inc(v_tail_5925_);
lean_inc(v_head_5924_);
lean_dec(v_x_5923_);
v___x_5927_ = lean_box(0);
v_isShared_5928_ = v_isSharedCheck_5935_;
goto v_resetjp_5926_;
}
v_resetjp_5926_:
{
lean_object* v___x_5930_; 
lean_inc(v_x_5921_);
if (v_isShared_5928_ == 0)
{
lean_ctor_set_tag(v___x_5927_, 5);
lean_ctor_set(v___x_5927_, 1, v_x_5921_);
lean_ctor_set(v___x_5927_, 0, v_x_5922_);
v___x_5930_ = v___x_5927_;
goto v_reusejp_5929_;
}
else
{
lean_object* v_reuseFailAlloc_5934_; 
v_reuseFailAlloc_5934_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5934_, 0, v_x_5922_);
lean_ctor_set(v_reuseFailAlloc_5934_, 1, v_x_5921_);
v___x_5930_ = v_reuseFailAlloc_5934_;
goto v_reusejp_5929_;
}
v_reusejp_5929_:
{
lean_object* v___x_5931_; lean_object* v___x_5932_; 
v___x_5931_ = l_Prod_repr___at___00Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2_spec__2___redArg(v_head_5924_);
v___x_5932_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5932_, 0, v___x_5930_);
lean_ctor_set(v___x_5932_, 1, v___x_5931_);
v_x_5922_ = v___x_5932_;
v_x_5923_ = v_tail_5925_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2_spec__3_spec__4(lean_object* v_x_5936_, lean_object* v_x_5937_, lean_object* v_x_5938_){
_start:
{
if (lean_obj_tag(v_x_5938_) == 0)
{
lean_dec(v_x_5936_);
return v_x_5937_;
}
else
{
lean_object* v_head_5939_; lean_object* v_tail_5940_; lean_object* v___x_5942_; uint8_t v_isShared_5943_; uint8_t v_isSharedCheck_5950_; 
v_head_5939_ = lean_ctor_get(v_x_5938_, 0);
v_tail_5940_ = lean_ctor_get(v_x_5938_, 1);
v_isSharedCheck_5950_ = !lean_is_exclusive(v_x_5938_);
if (v_isSharedCheck_5950_ == 0)
{
v___x_5942_ = v_x_5938_;
v_isShared_5943_ = v_isSharedCheck_5950_;
goto v_resetjp_5941_;
}
else
{
lean_inc(v_tail_5940_);
lean_inc(v_head_5939_);
lean_dec(v_x_5938_);
v___x_5942_ = lean_box(0);
v_isShared_5943_ = v_isSharedCheck_5950_;
goto v_resetjp_5941_;
}
v_resetjp_5941_:
{
lean_object* v___x_5945_; 
lean_inc(v_x_5936_);
if (v_isShared_5943_ == 0)
{
lean_ctor_set_tag(v___x_5942_, 5);
lean_ctor_set(v___x_5942_, 1, v_x_5936_);
lean_ctor_set(v___x_5942_, 0, v_x_5937_);
v___x_5945_ = v___x_5942_;
goto v_reusejp_5944_;
}
else
{
lean_object* v_reuseFailAlloc_5949_; 
v_reuseFailAlloc_5949_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5949_, 0, v_x_5937_);
lean_ctor_set(v_reuseFailAlloc_5949_, 1, v_x_5936_);
v___x_5945_ = v_reuseFailAlloc_5949_;
goto v_reusejp_5944_;
}
v_reusejp_5944_:
{
lean_object* v___x_5946_; lean_object* v___x_5947_; lean_object* v___x_5948_; 
v___x_5946_ = l_Prod_repr___at___00Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2_spec__2___redArg(v_head_5939_);
v___x_5947_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5947_, 0, v___x_5945_);
lean_ctor_set(v___x_5947_, 1, v___x_5946_);
v___x_5948_ = l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2_spec__3_spec__4_spec__7(v_x_5936_, v___x_5947_, v_tail_5940_);
return v___x_5948_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2_spec__3(lean_object* v_x_5951_, lean_object* v_x_5952_){
_start:
{
if (lean_obj_tag(v_x_5951_) == 0)
{
lean_object* v___x_5953_; 
lean_dec(v_x_5952_);
v___x_5953_ = lean_box(0);
return v___x_5953_;
}
else
{
lean_object* v_tail_5954_; 
v_tail_5954_ = lean_ctor_get(v_x_5951_, 1);
if (lean_obj_tag(v_tail_5954_) == 0)
{
lean_object* v_head_5955_; lean_object* v___x_5956_; 
lean_dec(v_x_5952_);
v_head_5955_ = lean_ctor_get(v_x_5951_, 0);
lean_inc(v_head_5955_);
lean_dec_ref_known(v_x_5951_, 2);
v___x_5956_ = l_Prod_repr___at___00Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2_spec__2___redArg(v_head_5955_);
return v___x_5956_;
}
else
{
lean_object* v_head_5957_; lean_object* v___x_5958_; lean_object* v___x_5959_; 
lean_inc_ref(v_tail_5954_);
v_head_5957_ = lean_ctor_get(v_x_5951_, 0);
lean_inc(v_head_5957_);
lean_dec_ref_known(v_x_5951_, 2);
v___x_5958_ = l_Prod_repr___at___00Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2_spec__2___redArg(v_head_5957_);
v___x_5959_ = l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2_spec__3_spec__4(v_x_5952_, v___x_5958_, v_tail_5954_);
return v___x_5959_;
}
}
}
}
static lean_object* _init_l_Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2___closed__1(void){
_start:
{
lean_object* v___x_5961_; lean_object* v___x_5962_; 
v___x_5961_ = ((lean_object*)(l_Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2___closed__0));
v___x_5962_ = lean_string_length(v___x_5961_);
return v___x_5962_;
}
}
static lean_object* _init_l_Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2___closed__2(void){
_start:
{
lean_object* v___x_5963_; lean_object* v___x_5964_; 
v___x_5963_ = lean_obj_once(&l_Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2___closed__1, &l_Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2___closed__1_once, _init_l_Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2___closed__1);
v___x_5964_ = lean_nat_to_int(v___x_5963_);
return v___x_5964_;
}
}
LEAN_EXPORT lean_object* l_Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2(lean_object* v_xs_5970_){
_start:
{
lean_object* v___x_5971_; lean_object* v___x_5972_; uint8_t v___x_5973_; 
v___x_5971_ = lean_array_get_size(v_xs_5970_);
v___x_5972_ = lean_unsigned_to_nat(0u);
v___x_5973_ = lean_nat_dec_eq(v___x_5971_, v___x_5972_);
if (v___x_5973_ == 0)
{
lean_object* v___x_5974_; lean_object* v___x_5975_; lean_object* v___x_5976_; lean_object* v___x_5977_; lean_object* v___x_5978_; lean_object* v___x_5979_; lean_object* v___x_5980_; lean_object* v___x_5981_; lean_object* v___x_5982_; lean_object* v___x_5983_; 
v___x_5974_ = lean_array_to_list(v_xs_5970_);
v___x_5975_ = ((lean_object*)(l_List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0___redArg___closed__5));
v___x_5976_ = l_Std_Format_joinSep___at___00Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2_spec__3(v___x_5974_, v___x_5975_);
v___x_5977_ = lean_obj_once(&l_Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2___closed__2, &l_Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2___closed__2_once, _init_l_Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2___closed__2);
v___x_5978_ = ((lean_object*)(l_Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2___closed__3));
v___x_5979_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5979_, 0, v___x_5978_);
lean_ctor_set(v___x_5979_, 1, v___x_5976_);
v___x_5980_ = ((lean_object*)(l_List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0___redArg___closed__10));
v___x_5981_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5981_, 0, v___x_5979_);
lean_ctor_set(v___x_5981_, 1, v___x_5980_);
v___x_5982_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5982_, 0, v___x_5977_);
lean_ctor_set(v___x_5982_, 1, v___x_5981_);
v___x_5983_ = l_Std_Format_fill(v___x_5982_);
return v___x_5983_;
}
else
{
lean_object* v___x_5984_; 
lean_dec_ref(v_xs_5970_);
v___x_5984_ = ((lean_object*)(l_Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2___closed__5));
return v___x_5984_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_elimDead(lean_object* v_assignment_5987_, lean_object* v_decl_5988_, lean_object* v_a_5989_, lean_object* v_a_5990_, lean_object* v_a_5991_, lean_object* v_a_5992_){
_start:
{
lean_object* v___y_5995_; lean_object* v___y_5996_; lean_object* v___y_5997_; lean_object* v___y_5998_; lean_object* v_toCold_6028_; lean_object* v_options_6029_; uint8_t v_hasTrace_6030_; 
v_toCold_6028_ = lean_ctor_get(v_a_5991_, 0);
v_options_6029_ = lean_ctor_get(v_toCold_6028_, 2);
v_hasTrace_6030_ = lean_ctor_get_uint8(v_options_6029_, sizeof(void*)*1);
if (v_hasTrace_6030_ == 0)
{
v___y_5995_ = v_a_5989_;
v___y_5996_ = v_a_5990_;
v___y_5997_ = v_a_5991_;
v___y_5998_ = v_a_5992_;
goto v___jp_5994_;
}
else
{
lean_object* v_inheritedTraceOptions_6031_; lean_object* v_cls_6032_; uint8_t v___y_6034_; lean_object* v___y_6035_; lean_object* v___x_6071_; uint8_t v___x_6072_; 
v_inheritedTraceOptions_6031_ = lean_ctor_get(v_toCold_6028_, 11);
v_cls_6032_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__3));
v___x_6071_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__7, &l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__7_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__7);
v___x_6072_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_6031_, v_options_6029_, v___x_6071_);
if (v___x_6072_ == 0)
{
v___y_5995_ = v_a_5989_;
v___y_5996_ = v_a_5990_;
v___y_5997_ = v_a_5991_;
v___y_5998_ = v_a_5992_;
goto v___jp_5994_;
}
else
{
lean_object* v_size_6073_; lean_object* v_buckets_6074_; lean_object* v___x_6075_; lean_object* v___x_6076_; lean_object* v___x_6077_; uint8_t v___x_6078_; 
v_size_6073_ = lean_ctor_get(v_assignment_5987_, 0);
v_buckets_6074_ = lean_ctor_get(v_assignment_5987_, 1);
v___x_6075_ = lean_mk_empty_array_with_capacity(v_size_6073_);
v___x_6076_ = lean_unsigned_to_nat(0u);
v___x_6077_ = lean_array_get_size(v_buckets_6074_);
v___x_6078_ = lean_nat_dec_lt(v___x_6076_, v___x_6077_);
if (v___x_6078_ == 0)
{
v___y_6034_ = v___x_6072_;
v___y_6035_ = v___x_6075_;
goto v___jp_6033_;
}
else
{
size_t v___x_6079_; size_t v___x_6080_; lean_object* v___x_6081_; 
v___x_6079_ = ((size_t)0ULL);
v___x_6080_ = lean_usize_of_nat(v___x_6077_);
v___x_6081_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__4(v_buckets_6074_, v___x_6079_, v___x_6080_, v___x_6075_);
v___y_6034_ = v___x_6072_;
v___y_6035_ = v___x_6081_;
goto v___jp_6033_;
}
}
v___jp_6033_:
{
size_t v_sz_6036_; size_t v___x_6037_; lean_object* v___x_6038_; 
v_sz_6036_ = lean_array_size(v___y_6035_);
v___x_6037_ = ((size_t)0ULL);
v___x_6038_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__1(v___y_6034_, v_sz_6036_, v___x_6037_, v___y_6035_, v_a_5989_, v_a_5990_, v_a_5991_, v_a_5992_);
if (lean_obj_tag(v___x_6038_) == 0)
{
lean_object* v_toSignature_6039_; lean_object* v_a_6040_; lean_object* v_name_6041_; lean_object* v___x_6042_; lean_object* v___x_6043_; lean_object* v___x_6044_; lean_object* v___x_6045_; lean_object* v___x_6046_; lean_object* v___x_6047_; lean_object* v___x_6048_; lean_object* v___x_6049_; lean_object* v___x_6050_; lean_object* v___x_6051_; lean_object* v___x_6052_; lean_object* v___x_6053_; lean_object* v___x_6054_; 
v_toSignature_6039_ = lean_ctor_get(v_decl_5988_, 0);
v_a_6040_ = lean_ctor_get(v___x_6038_, 0);
lean_inc(v_a_6040_);
lean_dec_ref_known(v___x_6038_, 1);
v_name_6041_ = lean_ctor_get(v_toSignature_6039_, 0);
v___x_6042_ = ((lean_object*)(l_Lean_Compiler_LCNF_UnreachableBranches_elimDead___closed__0));
lean_inc(v_name_6041_);
v___x_6043_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_6041_, v___y_6034_);
v___x_6044_ = lean_string_append(v___x_6042_, v___x_6043_);
lean_dec_ref(v___x_6043_);
v___x_6045_ = ((lean_object*)(l_Lean_Compiler_LCNF_UnreachableBranches_elimDead___closed__1));
v___x_6046_ = lean_string_append(v___x_6044_, v___x_6045_);
v___x_6047_ = l_Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2(v_a_6040_);
v___x_6048_ = l_Std_Format_defWidth;
v___x_6049_ = lean_unsigned_to_nat(0u);
v___x_6050_ = l_Std_Format_pretty(v___x_6047_, v___x_6048_, v___x_6049_, v___x_6049_);
v___x_6051_ = lean_string_append(v___x_6046_, v___x_6050_);
lean_dec_ref(v___x_6050_);
v___x_6052_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_6052_, 0, v___x_6051_);
v___x_6053_ = l_Lean_MessageData_ofFormat(v___x_6052_);
v___x_6054_ = l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__2(v_cls_6032_, v___x_6053_, v_a_5989_, v_a_5990_, v_a_5991_, v_a_5992_);
if (lean_obj_tag(v___x_6054_) == 0)
{
lean_dec_ref_known(v___x_6054_, 1);
v___y_5995_ = v_a_5989_;
v___y_5996_ = v_a_5990_;
v___y_5997_ = v_a_5991_;
v___y_5998_ = v_a_5992_;
goto v___jp_5994_;
}
else
{
lean_object* v_a_6055_; lean_object* v___x_6057_; uint8_t v_isShared_6058_; uint8_t v_isSharedCheck_6062_; 
lean_dec_ref(v_decl_5988_);
lean_dec_ref(v_assignment_5987_);
v_a_6055_ = lean_ctor_get(v___x_6054_, 0);
v_isSharedCheck_6062_ = !lean_is_exclusive(v___x_6054_);
if (v_isSharedCheck_6062_ == 0)
{
v___x_6057_ = v___x_6054_;
v_isShared_6058_ = v_isSharedCheck_6062_;
goto v_resetjp_6056_;
}
else
{
lean_inc(v_a_6055_);
lean_dec(v___x_6054_);
v___x_6057_ = lean_box(0);
v_isShared_6058_ = v_isSharedCheck_6062_;
goto v_resetjp_6056_;
}
v_resetjp_6056_:
{
lean_object* v___x_6060_; 
if (v_isShared_6058_ == 0)
{
v___x_6060_ = v___x_6057_;
goto v_reusejp_6059_;
}
else
{
lean_object* v_reuseFailAlloc_6061_; 
v_reuseFailAlloc_6061_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6061_, 0, v_a_6055_);
v___x_6060_ = v_reuseFailAlloc_6061_;
goto v_reusejp_6059_;
}
v_reusejp_6059_:
{
return v___x_6060_;
}
}
}
}
else
{
lean_object* v_a_6063_; lean_object* v___x_6065_; uint8_t v_isShared_6066_; uint8_t v_isSharedCheck_6070_; 
lean_dec_ref(v_decl_5988_);
lean_dec_ref(v_assignment_5987_);
v_a_6063_ = lean_ctor_get(v___x_6038_, 0);
v_isSharedCheck_6070_ = !lean_is_exclusive(v___x_6038_);
if (v_isSharedCheck_6070_ == 0)
{
v___x_6065_ = v___x_6038_;
v_isShared_6066_ = v_isSharedCheck_6070_;
goto v_resetjp_6064_;
}
else
{
lean_inc(v_a_6063_);
lean_dec(v___x_6038_);
v___x_6065_ = lean_box(0);
v_isShared_6066_ = v_isSharedCheck_6070_;
goto v_resetjp_6064_;
}
v_resetjp_6064_:
{
lean_object* v___x_6068_; 
if (v_isShared_6066_ == 0)
{
v___x_6068_ = v___x_6065_;
goto v_reusejp_6067_;
}
else
{
lean_object* v_reuseFailAlloc_6069_; 
v_reuseFailAlloc_6069_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6069_, 0, v_a_6063_);
v___x_6068_ = v_reuseFailAlloc_6069_;
goto v_reusejp_6067_;
}
v_reusejp_6067_:
{
return v___x_6068_;
}
}
}
}
}
v___jp_5994_:
{
lean_object* v_toSignature_5999_; lean_object* v_value_6000_; uint8_t v_recursive_6001_; lean_object* v_inlineAttr_x3f_6002_; lean_object* v___x_6004_; uint8_t v_isShared_6005_; uint8_t v_isSharedCheck_6027_; 
v_toSignature_5999_ = lean_ctor_get(v_decl_5988_, 0);
v_value_6000_ = lean_ctor_get(v_decl_5988_, 1);
v_recursive_6001_ = lean_ctor_get_uint8(v_decl_5988_, sizeof(void*)*3);
v_inlineAttr_x3f_6002_ = lean_ctor_get(v_decl_5988_, 2);
v_isSharedCheck_6027_ = !lean_is_exclusive(v_decl_5988_);
if (v_isSharedCheck_6027_ == 0)
{
v___x_6004_ = v_decl_5988_;
v_isShared_6005_ = v_isSharedCheck_6027_;
goto v_resetjp_6003_;
}
else
{
lean_inc(v_inlineAttr_x3f_6002_);
lean_inc(v_value_6000_);
lean_inc(v_toSignature_5999_);
lean_dec(v_decl_5988_);
v___x_6004_ = lean_box(0);
v_isShared_6005_ = v_isSharedCheck_6027_;
goto v_resetjp_6003_;
}
v_resetjp_6003_:
{
lean_object* v___x_6006_; lean_object* v___x_6007_; 
v___x_6006_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go___boxed), 7, 1);
lean_closure_set(v___x_6006_, 0, v_assignment_5987_);
v___x_6007_ = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__0___redArg(v___x_6006_, v_value_6000_, v___y_5995_, v___y_5996_, v___y_5997_, v___y_5998_);
if (lean_obj_tag(v___x_6007_) == 0)
{
lean_object* v_a_6008_; lean_object* v___x_6010_; uint8_t v_isShared_6011_; uint8_t v_isSharedCheck_6018_; 
v_a_6008_ = lean_ctor_get(v___x_6007_, 0);
v_isSharedCheck_6018_ = !lean_is_exclusive(v___x_6007_);
if (v_isSharedCheck_6018_ == 0)
{
v___x_6010_ = v___x_6007_;
v_isShared_6011_ = v_isSharedCheck_6018_;
goto v_resetjp_6009_;
}
else
{
lean_inc(v_a_6008_);
lean_dec(v___x_6007_);
v___x_6010_ = lean_box(0);
v_isShared_6011_ = v_isSharedCheck_6018_;
goto v_resetjp_6009_;
}
v_resetjp_6009_:
{
lean_object* v___x_6013_; 
if (v_isShared_6005_ == 0)
{
lean_ctor_set(v___x_6004_, 1, v_a_6008_);
v___x_6013_ = v___x_6004_;
goto v_reusejp_6012_;
}
else
{
lean_object* v_reuseFailAlloc_6017_; 
v_reuseFailAlloc_6017_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_6017_, 0, v_toSignature_5999_);
lean_ctor_set(v_reuseFailAlloc_6017_, 1, v_a_6008_);
lean_ctor_set(v_reuseFailAlloc_6017_, 2, v_inlineAttr_x3f_6002_);
lean_ctor_set_uint8(v_reuseFailAlloc_6017_, sizeof(void*)*3, v_recursive_6001_);
v___x_6013_ = v_reuseFailAlloc_6017_;
goto v_reusejp_6012_;
}
v_reusejp_6012_:
{
lean_object* v___x_6015_; 
if (v_isShared_6011_ == 0)
{
lean_ctor_set(v___x_6010_, 0, v___x_6013_);
v___x_6015_ = v___x_6010_;
goto v_reusejp_6014_;
}
else
{
lean_object* v_reuseFailAlloc_6016_; 
v_reuseFailAlloc_6016_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6016_, 0, v___x_6013_);
v___x_6015_ = v_reuseFailAlloc_6016_;
goto v_reusejp_6014_;
}
v_reusejp_6014_:
{
return v___x_6015_;
}
}
}
}
else
{
lean_object* v_a_6019_; lean_object* v___x_6021_; uint8_t v_isShared_6022_; uint8_t v_isSharedCheck_6026_; 
lean_del_object(v___x_6004_);
lean_dec(v_inlineAttr_x3f_6002_);
lean_dec_ref(v_toSignature_5999_);
v_a_6019_ = lean_ctor_get(v___x_6007_, 0);
v_isSharedCheck_6026_ = !lean_is_exclusive(v___x_6007_);
if (v_isSharedCheck_6026_ == 0)
{
v___x_6021_ = v___x_6007_;
v_isShared_6022_ = v_isSharedCheck_6026_;
goto v_resetjp_6020_;
}
else
{
lean_inc(v_a_6019_);
lean_dec(v___x_6007_);
v___x_6021_ = lean_box(0);
v_isShared_6022_ = v_isSharedCheck_6026_;
goto v_resetjp_6020_;
}
v_resetjp_6020_:
{
lean_object* v___x_6024_; 
if (v_isShared_6022_ == 0)
{
v___x_6024_ = v___x_6021_;
goto v_reusejp_6023_;
}
else
{
lean_object* v_reuseFailAlloc_6025_; 
v_reuseFailAlloc_6025_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6025_, 0, v_a_6019_);
v___x_6024_ = v_reuseFailAlloc_6025_;
goto v_reusejp_6023_;
}
v_reusejp_6023_:
{
return v___x_6024_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_elimDead___boxed(lean_object* v_assignment_6082_, lean_object* v_decl_6083_, lean_object* v_a_6084_, lean_object* v_a_6085_, lean_object* v_a_6086_, lean_object* v_a_6087_, lean_object* v_a_6088_){
_start:
{
lean_object* v_res_6089_; 
v_res_6089_ = l_Lean_Compiler_LCNF_UnreachableBranches_elimDead(v_assignment_6082_, v_decl_6083_, v_a_6084_, v_a_6085_, v_a_6086_, v_a_6087_);
lean_dec(v_a_6087_);
lean_dec_ref(v_a_6086_);
lean_dec(v_a_6085_);
lean_dec_ref(v_a_6084_);
return v_res_6089_;
}
}
LEAN_EXPORT lean_object* l_Prod_repr___at___00Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2_spec__2(lean_object* v_x_6090_, lean_object* v_x_6091_){
_start:
{
lean_object* v___x_6092_; 
v___x_6092_ = l_Prod_repr___at___00Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2_spec__2___redArg(v_x_6090_);
return v___x_6092_;
}
}
LEAN_EXPORT lean_object* l_Prod_repr___at___00Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2_spec__2___boxed(lean_object* v_x_6093_, lean_object* v_x_6094_){
_start:
{
lean_object* v_res_6095_; 
v_res_6095_ = l_Prod_repr___at___00Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2_spec__2(v_x_6093_, v_x_6094_);
lean_dec(v_x_6094_);
return v_res_6095_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__0(size_t v_sz_6096_, size_t v_i_6097_, lean_object* v_bs_6098_){
_start:
{
uint8_t v___x_6099_; 
v___x_6099_ = lean_usize_dec_lt(v_i_6097_, v_sz_6096_);
if (v___x_6099_ == 0)
{
return v_bs_6098_;
}
else
{
lean_object* v_v_6100_; lean_object* v_toSignature_6101_; lean_object* v_name_6102_; lean_object* v___x_6103_; lean_object* v_bs_x27_6104_; size_t v___x_6105_; size_t v___x_6106_; lean_object* v___x_6107_; 
v_v_6100_ = lean_array_uget_borrowed(v_bs_6098_, v_i_6097_);
v_toSignature_6101_ = lean_ctor_get(v_v_6100_, 0);
v_name_6102_ = lean_ctor_get(v_toSignature_6101_, 0);
lean_inc(v_name_6102_);
v___x_6103_ = lean_unsigned_to_nat(0u);
v_bs_x27_6104_ = lean_array_uset(v_bs_6098_, v_i_6097_, v___x_6103_);
v___x_6105_ = ((size_t)1ULL);
v___x_6106_ = lean_usize_add(v_i_6097_, v___x_6105_);
v___x_6107_ = lean_array_uset(v_bs_x27_6104_, v_i_6097_, v_name_6102_);
v_i_6097_ = v___x_6106_;
v_bs_6098_ = v___x_6107_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__0___boxed(lean_object* v_sz_6109_, lean_object* v_i_6110_, lean_object* v_bs_6111_){
_start:
{
size_t v_sz_boxed_6112_; size_t v_i_boxed_6113_; lean_object* v_res_6114_; 
v_sz_boxed_6112_ = lean_unbox_usize(v_sz_6109_);
lean_dec(v_sz_6109_);
v_i_boxed_6113_ = lean_unbox_usize(v_i_6110_);
lean_dec(v_i_6110_);
v_res_6114_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__0(v_sz_boxed_6112_, v_i_boxed_6113_, v_bs_6111_);
return v_res_6114_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__1(lean_object* v_a_6115_, lean_object* v_a_6116_){
_start:
{
if (lean_obj_tag(v_a_6115_) == 0)
{
lean_object* v___x_6117_; 
v___x_6117_ = l_List_reverse___redArg(v_a_6116_);
return v___x_6117_;
}
else
{
lean_object* v_head_6118_; lean_object* v_tail_6119_; lean_object* v___x_6121_; uint8_t v_isShared_6122_; uint8_t v_isSharedCheck_6128_; 
v_head_6118_ = lean_ctor_get(v_a_6115_, 0);
v_tail_6119_ = lean_ctor_get(v_a_6115_, 1);
v_isSharedCheck_6128_ = !lean_is_exclusive(v_a_6115_);
if (v_isSharedCheck_6128_ == 0)
{
v___x_6121_ = v_a_6115_;
v_isShared_6122_ = v_isSharedCheck_6128_;
goto v_resetjp_6120_;
}
else
{
lean_inc(v_tail_6119_);
lean_inc(v_head_6118_);
lean_dec(v_a_6115_);
v___x_6121_ = lean_box(0);
v_isShared_6122_ = v_isSharedCheck_6128_;
goto v_resetjp_6120_;
}
v_resetjp_6120_:
{
lean_object* v___x_6123_; lean_object* v___x_6125_; 
v___x_6123_ = l_Lean_MessageData_ofName(v_head_6118_);
if (v_isShared_6122_ == 0)
{
lean_ctor_set(v___x_6121_, 1, v_a_6116_);
lean_ctor_set(v___x_6121_, 0, v___x_6123_);
v___x_6125_ = v___x_6121_;
goto v_reusejp_6124_;
}
else
{
lean_object* v_reuseFailAlloc_6127_; 
v_reuseFailAlloc_6127_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6127_, 0, v___x_6123_);
lean_ctor_set(v_reuseFailAlloc_6127_, 1, v_a_6116_);
v___x_6125_ = v_reuseFailAlloc_6127_;
goto v_reusejp_6124_;
}
v_reusejp_6124_:
{
v_a_6115_ = v_tail_6119_;
v_a_6116_ = v___x_6125_;
goto _start;
}
}
}
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Decl_elimDeadBranches___lam__0___closed__1(void){
_start:
{
lean_object* v___x_6130_; lean_object* v___x_6131_; 
v___x_6130_ = ((lean_object*)(l_Lean_Compiler_LCNF_Decl_elimDeadBranches___lam__0___closed__0));
v___x_6131_ = l_Lean_stringToMessageData(v___x_6130_);
return v___x_6131_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Decl_elimDeadBranches___lam__0(lean_object* v___y_6132_, lean_object* v_x_6133_, lean_object* v___y_6134_, lean_object* v___y_6135_, lean_object* v___y_6136_, lean_object* v___y_6137_, lean_object* v___y_6138_, lean_object* v___y_6139_){
_start:
{
lean_object* v___x_6141_; size_t v_sz_6142_; size_t v___x_6143_; lean_object* v___x_6144_; lean_object* v___x_6145_; lean_object* v___x_6146_; lean_object* v___x_6147_; lean_object* v___x_6148_; lean_object* v___x_6149_; lean_object* v___x_6150_; 
v___x_6141_ = lean_obj_once(&l_Lean_Compiler_LCNF_Decl_elimDeadBranches___lam__0___closed__1, &l_Lean_Compiler_LCNF_Decl_elimDeadBranches___lam__0___closed__1_once, _init_l_Lean_Compiler_LCNF_Decl_elimDeadBranches___lam__0___closed__1);
v_sz_6142_ = lean_array_size(v___y_6132_);
v___x_6143_ = ((size_t)0ULL);
v___x_6144_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__0(v_sz_6142_, v___x_6143_, v___y_6132_);
v___x_6145_ = lean_array_to_list(v___x_6144_);
v___x_6146_ = lean_box(0);
v___x_6147_ = l_List_mapTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__1(v___x_6145_, v___x_6146_);
v___x_6148_ = l_Lean_MessageData_ofList(v___x_6147_);
v___x_6149_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_6149_, 0, v___x_6141_);
lean_ctor_set(v___x_6149_, 1, v___x_6148_);
v___x_6150_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6150_, 0, v___x_6149_);
return v___x_6150_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Decl_elimDeadBranches___lam__0___boxed(lean_object* v___y_6151_, lean_object* v_x_6152_, lean_object* v___y_6153_, lean_object* v___y_6154_, lean_object* v___y_6155_, lean_object* v___y_6156_, lean_object* v___y_6157_, lean_object* v___y_6158_, lean_object* v___y_6159_){
_start:
{
lean_object* v_res_6160_; 
v_res_6160_ = l_Lean_Compiler_LCNF_Decl_elimDeadBranches___lam__0(v___y_6151_, v_x_6152_, v___y_6153_, v___y_6154_, v___y_6155_, v___y_6156_, v___y_6157_, v___y_6158_);
lean_dec(v___y_6158_);
lean_dec_ref(v___y_6157_);
lean_dec(v___y_6156_);
lean_dec_ref(v___y_6155_);
lean_dec(v___y_6154_);
lean_dec_ref(v___y_6153_);
lean_dec_ref(v_x_6152_);
return v_res_6160_;
}
}
static lean_object* _init_l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_6161_; 
v___x_6161_ = l_Lean_Compiler_LCNF_instInhabitedDecl_default___redArg();
return v___x_6161_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__2___redArg(lean_object* v___y_6162_, lean_object* v_n_6163_, lean_object* v_j_6164_, lean_object* v_a_6165_){
_start:
{
lean_object* v_zero_6166_; uint8_t v_isZero_6167_; 
v_zero_6166_ = lean_unsigned_to_nat(0u);
v_isZero_6167_ = lean_nat_dec_eq(v_j_6164_, v_zero_6166_);
if (v_isZero_6167_ == 1)
{
lean_dec(v_j_6164_);
return v_a_6165_;
}
else
{
lean_object* v___x_6168_; lean_object* v___x_6169_; lean_object* v___x_6170_; lean_object* v_toSignature_6171_; uint8_t v_safe_6172_; lean_object* v_one_6173_; lean_object* v_n_6174_; 
v___x_6168_ = lean_nat_sub(v_n_6163_, v_j_6164_);
v___x_6169_ = lean_obj_once(&l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__2___redArg___closed__0, &l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__2___redArg___closed__0_once, _init_l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__2___redArg___closed__0);
v___x_6170_ = lean_array_get_borrowed(v___x_6169_, v___y_6162_, v___x_6168_);
lean_dec(v___x_6168_);
v_toSignature_6171_ = lean_ctor_get(v___x_6170_, 0);
v_safe_6172_ = lean_ctor_get_uint8(v_toSignature_6171_, sizeof(void*)*4);
v_one_6173_ = lean_unsigned_to_nat(1u);
v_n_6174_ = lean_nat_sub(v_j_6164_, v_one_6173_);
lean_dec(v_j_6164_);
if (v_safe_6172_ == 0)
{
lean_object* v___x_6175_; lean_object* v___x_6176_; 
v___x_6175_ = lean_box(1);
v___x_6176_ = lean_array_push(v_a_6165_, v___x_6175_);
v_j_6164_ = v_n_6174_;
v_a_6165_ = v___x_6176_;
goto _start;
}
else
{
lean_object* v___x_6178_; lean_object* v___x_6179_; 
v___x_6178_ = lean_box(0);
v___x_6179_ = lean_array_push(v_a_6165_, v___x_6178_);
v_j_6164_ = v_n_6174_;
v_a_6165_ = v___x_6179_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__2___redArg___boxed(lean_object* v___y_6181_, lean_object* v_n_6182_, lean_object* v_j_6183_, lean_object* v_a_6184_){
_start:
{
lean_object* v_res_6185_; 
v_res_6185_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__2___redArg(v___y_6181_, v_n_6182_, v_j_6183_, v_a_6184_);
lean_dec(v_n_6182_);
lean_dec_ref(v___y_6181_);
return v_res_6185_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__4___redArg(lean_object* v___x_6186_, size_t v_sz_6187_, size_t v_i_6188_, lean_object* v_bs_6189_, lean_object* v___y_6190_, lean_object* v___y_6191_, lean_object* v___y_6192_, lean_object* v___y_6193_){
_start:
{
uint8_t v___x_6195_; 
v___x_6195_ = lean_usize_dec_lt(v_i_6188_, v_sz_6187_);
if (v___x_6195_ == 0)
{
lean_object* v___x_6196_; 
v___x_6196_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6196_, 0, v_bs_6189_);
return v___x_6196_;
}
else
{
lean_object* v_v_6197_; lean_object* v_toSignature_6198_; uint8_t v_safe_6199_; lean_object* v___x_6200_; lean_object* v_bs_x27_6201_; lean_object* v_a_6203_; 
v_v_6197_ = lean_array_uget(v_bs_6189_, v_i_6188_);
v_toSignature_6198_ = lean_ctor_get(v_v_6197_, 0);
v_safe_6199_ = lean_ctor_get_uint8(v_toSignature_6198_, sizeof(void*)*4);
v___x_6200_ = lean_unsigned_to_nat(0u);
v_bs_x27_6201_ = lean_array_uset(v_bs_6189_, v_i_6188_, v___x_6200_);
if (v_safe_6199_ == 0)
{
v_a_6203_ = v_v_6197_;
goto v___jp_6202_;
}
else
{
lean_object* v___x_6208_; lean_object* v___x_6209_; lean_object* v___x_6210_; lean_object* v___x_6211_; 
v___x_6208_ = lean_obj_once(&l_Lean_Compiler_LCNF_UnreachableBranches_getAssignment___redArg___closed__0, &l_Lean_Compiler_LCNF_UnreachableBranches_getAssignment___redArg___closed__0_once, _init_l_Lean_Compiler_LCNF_UnreachableBranches_getAssignment___redArg___closed__0);
v___x_6209_ = lean_usize_to_nat(v_i_6188_);
v___x_6210_ = lean_array_get_borrowed(v___x_6208_, v___x_6186_, v___x_6209_);
lean_dec(v___x_6209_);
lean_inc(v___x_6210_);
v___x_6211_ = l_Lean_Compiler_LCNF_UnreachableBranches_elimDead(v___x_6210_, v_v_6197_, v___y_6190_, v___y_6191_, v___y_6192_, v___y_6193_);
if (lean_obj_tag(v___x_6211_) == 0)
{
lean_object* v_a_6212_; 
v_a_6212_ = lean_ctor_get(v___x_6211_, 0);
lean_inc(v_a_6212_);
lean_dec_ref_known(v___x_6211_, 1);
v_a_6203_ = v_a_6212_;
goto v___jp_6202_;
}
else
{
lean_object* v_a_6213_; lean_object* v___x_6215_; uint8_t v_isShared_6216_; uint8_t v_isSharedCheck_6220_; 
lean_dec_ref(v_bs_x27_6201_);
v_a_6213_ = lean_ctor_get(v___x_6211_, 0);
v_isSharedCheck_6220_ = !lean_is_exclusive(v___x_6211_);
if (v_isSharedCheck_6220_ == 0)
{
v___x_6215_ = v___x_6211_;
v_isShared_6216_ = v_isSharedCheck_6220_;
goto v_resetjp_6214_;
}
else
{
lean_inc(v_a_6213_);
lean_dec(v___x_6211_);
v___x_6215_ = lean_box(0);
v_isShared_6216_ = v_isSharedCheck_6220_;
goto v_resetjp_6214_;
}
v_resetjp_6214_:
{
lean_object* v___x_6218_; 
if (v_isShared_6216_ == 0)
{
v___x_6218_ = v___x_6215_;
goto v_reusejp_6217_;
}
else
{
lean_object* v_reuseFailAlloc_6219_; 
v_reuseFailAlloc_6219_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6219_, 0, v_a_6213_);
v___x_6218_ = v_reuseFailAlloc_6219_;
goto v_reusejp_6217_;
}
v_reusejp_6217_:
{
return v___x_6218_;
}
}
}
}
v___jp_6202_:
{
size_t v___x_6204_; size_t v___x_6205_; lean_object* v___x_6206_; 
v___x_6204_ = ((size_t)1ULL);
v___x_6205_ = lean_usize_add(v_i_6188_, v___x_6204_);
v___x_6206_ = lean_array_uset(v_bs_x27_6201_, v_i_6188_, v_a_6203_);
v_i_6188_ = v___x_6205_;
v_bs_6189_ = v___x_6206_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__4___redArg___boxed(lean_object* v___x_6221_, lean_object* v_sz_6222_, lean_object* v_i_6223_, lean_object* v_bs_6224_, lean_object* v___y_6225_, lean_object* v___y_6226_, lean_object* v___y_6227_, lean_object* v___y_6228_, lean_object* v___y_6229_){
_start:
{
size_t v_sz_boxed_6230_; size_t v_i_boxed_6231_; lean_object* v_res_6232_; 
v_sz_boxed_6230_ = lean_unbox_usize(v_sz_6222_);
lean_dec(v_sz_6222_);
v_i_boxed_6231_ = lean_unbox_usize(v_i_6223_);
lean_dec(v_i_6223_);
v_res_6232_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__4___redArg(v___x_6221_, v_sz_boxed_6230_, v_i_boxed_6231_, v_bs_6224_, v___y_6225_, v___y_6226_, v___y_6227_, v___y_6228_);
lean_dec(v___y_6228_);
lean_dec_ref(v___y_6227_);
lean_dec(v___y_6226_);
lean_dec_ref(v___y_6225_);
lean_dec_ref(v___x_6221_);
return v_res_6232_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5_spec__5___redArg(lean_object* v_hi_6235_, lean_object* v_pivot_6236_, lean_object* v_as_6237_, lean_object* v_i_6238_, lean_object* v_k_6239_){
_start:
{
uint8_t v___x_6240_; 
v___x_6240_ = lean_nat_dec_lt(v_k_6239_, v_hi_6235_);
if (v___x_6240_ == 0)
{
lean_object* v___x_6241_; lean_object* v___x_6242_; 
lean_dec(v_k_6239_);
lean_dec_ref(v_pivot_6236_);
v___x_6241_ = lean_array_fswap(v_as_6237_, v_i_6238_, v_hi_6235_);
v___x_6242_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6242_, 0, v_i_6238_);
lean_ctor_set(v___x_6242_, 1, v___x_6241_);
return v___x_6242_;
}
else
{
lean_object* v___x_6243_; lean_object* v_toSignature_6244_; lean_object* v_toSignature_6245_; lean_object* v_name_6246_; lean_object* v_name_6247_; uint8_t v___x_6248_; lean_object* v___x_6249_; lean_object* v___x_6250_; lean_object* v___x_6251_; lean_object* v___x_6252_; lean_object* v___x_6253_; lean_object* v___x_6254_; lean_object* v___x_6255_; lean_object* v___x_6256_; lean_object* v___x_6257_; uint8_t v___x_6258_; 
v___x_6243_ = lean_array_fget_borrowed(v_as_6237_, v_k_6239_);
v_toSignature_6244_ = lean_ctor_get(v___x_6243_, 0);
v_toSignature_6245_ = lean_ctor_get(v_pivot_6236_, 0);
v_name_6246_ = lean_ctor_get(v_toSignature_6244_, 0);
v_name_6247_ = lean_ctor_get(v_toSignature_6245_, 0);
v___x_6248_ = 0;
v___x_6249_ = l_Lean_Compiler_LCNF_Decl_size(v___x_6248_, v___x_6243_);
v___x_6250_ = lean_alloc_closure((void*)(l_instDecidableEqNat___boxed), 2, 0);
v___x_6251_ = ((lean_object*)(l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5_spec__5___redArg___closed__0));
v___x_6252_ = ((lean_object*)(l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5_spec__5___redArg___closed__1));
lean_inc(v_name_6246_);
v___x_6253_ = l_Lean_Name_toString(v_name_6246_, v___x_6240_);
v___x_6254_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6254_, 0, v___x_6249_);
lean_ctor_set(v___x_6254_, 1, v___x_6253_);
v___x_6255_ = l_Lean_Compiler_LCNF_Decl_size(v___x_6248_, v_pivot_6236_);
lean_inc(v_name_6247_);
v___x_6256_ = l_Lean_Name_toString(v_name_6247_, v___x_6240_);
v___x_6257_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6257_, 0, v___x_6255_);
lean_ctor_set(v___x_6257_, 1, v___x_6256_);
v___x_6258_ = l_Prod_Lex_instDecidableRelOfDecidableEq___redArg(v___x_6250_, v___x_6251_, v___x_6252_, v___x_6254_, v___x_6257_);
if (v___x_6258_ == 0)
{
lean_object* v___x_6259_; lean_object* v___x_6260_; 
v___x_6259_ = lean_unsigned_to_nat(1u);
v___x_6260_ = lean_nat_add(v_k_6239_, v___x_6259_);
lean_dec(v_k_6239_);
v_k_6239_ = v___x_6260_;
goto _start;
}
else
{
lean_object* v___x_6262_; lean_object* v___x_6263_; lean_object* v___x_6264_; lean_object* v___x_6265_; 
v___x_6262_ = lean_array_fswap(v_as_6237_, v_i_6238_, v_k_6239_);
v___x_6263_ = lean_unsigned_to_nat(1u);
v___x_6264_ = lean_nat_add(v_i_6238_, v___x_6263_);
lean_dec(v_i_6238_);
v___x_6265_ = lean_nat_add(v_k_6239_, v___x_6263_);
lean_dec(v_k_6239_);
v_as_6237_ = v___x_6262_;
v_i_6238_ = v___x_6264_;
v_k_6239_ = v___x_6265_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5_spec__5___redArg___boxed(lean_object* v_hi_6267_, lean_object* v_pivot_6268_, lean_object* v_as_6269_, lean_object* v_i_6270_, lean_object* v_k_6271_){
_start:
{
lean_object* v_res_6272_; 
v_res_6272_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5_spec__5___redArg(v_hi_6267_, v_pivot_6268_, v_as_6269_, v_i_6270_, v_k_6271_);
lean_dec(v_hi_6267_);
return v_res_6272_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5___redArg___lam__0(uint8_t v___x_6273_, lean_object* v_l_6274_, lean_object* v_r_6275_){
_start:
{
lean_object* v_toSignature_6276_; lean_object* v_toSignature_6277_; lean_object* v_name_6278_; lean_object* v_name_6279_; uint8_t v___x_6280_; lean_object* v___x_6281_; lean_object* v___x_6282_; lean_object* v___x_6283_; lean_object* v___x_6284_; lean_object* v___x_6285_; lean_object* v___x_6286_; lean_object* v___x_6287_; lean_object* v___x_6288_; lean_object* v___x_6289_; uint8_t v___x_6290_; 
v_toSignature_6276_ = lean_ctor_get(v_l_6274_, 0);
v_toSignature_6277_ = lean_ctor_get(v_r_6275_, 0);
v_name_6278_ = lean_ctor_get(v_toSignature_6276_, 0);
lean_inc(v_name_6278_);
v_name_6279_ = lean_ctor_get(v_toSignature_6277_, 0);
lean_inc(v_name_6279_);
v___x_6280_ = 0;
v___x_6281_ = l_Lean_Compiler_LCNF_Decl_size(v___x_6280_, v_l_6274_);
lean_dec_ref(v_l_6274_);
v___x_6282_ = lean_alloc_closure((void*)(l_instDecidableEqNat___boxed), 2, 0);
v___x_6283_ = ((lean_object*)(l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5_spec__5___redArg___closed__0));
v___x_6284_ = ((lean_object*)(l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5_spec__5___redArg___closed__1));
v___x_6285_ = l_Lean_Name_toString(v_name_6278_, v___x_6273_);
v___x_6286_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6286_, 0, v___x_6281_);
lean_ctor_set(v___x_6286_, 1, v___x_6285_);
v___x_6287_ = l_Lean_Compiler_LCNF_Decl_size(v___x_6280_, v_r_6275_);
lean_dec_ref(v_r_6275_);
v___x_6288_ = l_Lean_Name_toString(v_name_6279_, v___x_6273_);
v___x_6289_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6289_, 0, v___x_6287_);
lean_ctor_set(v___x_6289_, 1, v___x_6288_);
v___x_6290_ = l_Prod_Lex_instDecidableRelOfDecidableEq___redArg(v___x_6282_, v___x_6283_, v___x_6284_, v___x_6286_, v___x_6289_);
return v___x_6290_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5___redArg___lam__0___boxed(lean_object* v___x_6291_, lean_object* v_l_6292_, lean_object* v_r_6293_){
_start:
{
uint8_t v___x_13211__boxed_6294_; uint8_t v_res_6295_; lean_object* v_r_6296_; 
v___x_13211__boxed_6294_ = lean_unbox(v___x_6291_);
v_res_6295_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5___redArg___lam__0(v___x_13211__boxed_6294_, v_l_6292_, v_r_6293_);
v_r_6296_ = lean_box(v_res_6295_);
return v_r_6296_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5___redArg(lean_object* v_n_6297_, lean_object* v_as_6298_, lean_object* v_lo_6299_, lean_object* v_hi_6300_){
_start:
{
lean_object* v___y_6302_; uint8_t v___x_6312_; 
v___x_6312_ = lean_nat_dec_lt(v_lo_6299_, v_hi_6300_);
if (v___x_6312_ == 0)
{
lean_dec(v_lo_6299_);
return v_as_6298_;
}
else
{
lean_object* v___x_6313_; lean_object* v___x_6314_; lean_object* v_mid_6315_; lean_object* v___y_6317_; lean_object* v___y_6323_; lean_object* v___x_6328_; lean_object* v___x_6329_; uint8_t v___x_6330_; 
v___x_6313_ = lean_nat_add(v_lo_6299_, v_hi_6300_);
v___x_6314_ = lean_unsigned_to_nat(1u);
v_mid_6315_ = lean_nat_shiftr(v___x_6313_, v___x_6314_);
lean_dec(v___x_6313_);
v___x_6328_ = lean_array_fget_borrowed(v_as_6298_, v_mid_6315_);
v___x_6329_ = lean_array_fget_borrowed(v_as_6298_, v_lo_6299_);
lean_inc(v___x_6329_);
lean_inc(v___x_6328_);
v___x_6330_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5___redArg___lam__0(v___x_6312_, v___x_6328_, v___x_6329_);
if (v___x_6330_ == 0)
{
v___y_6323_ = v_as_6298_;
goto v___jp_6322_;
}
else
{
lean_object* v___x_6331_; 
v___x_6331_ = lean_array_fswap(v_as_6298_, v_lo_6299_, v_mid_6315_);
v___y_6323_ = v___x_6331_;
goto v___jp_6322_;
}
v___jp_6316_:
{
lean_object* v___x_6318_; lean_object* v___x_6319_; uint8_t v___x_6320_; 
v___x_6318_ = lean_array_fget_borrowed(v___y_6317_, v_mid_6315_);
v___x_6319_ = lean_array_fget_borrowed(v___y_6317_, v_hi_6300_);
lean_inc(v___x_6319_);
lean_inc(v___x_6318_);
v___x_6320_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5___redArg___lam__0(v___x_6312_, v___x_6318_, v___x_6319_);
if (v___x_6320_ == 0)
{
lean_dec(v_mid_6315_);
v___y_6302_ = v___y_6317_;
goto v___jp_6301_;
}
else
{
lean_object* v___x_6321_; 
v___x_6321_ = lean_array_fswap(v___y_6317_, v_mid_6315_, v_hi_6300_);
lean_dec(v_mid_6315_);
v___y_6302_ = v___x_6321_;
goto v___jp_6301_;
}
}
v___jp_6322_:
{
lean_object* v___x_6324_; lean_object* v___x_6325_; uint8_t v___x_6326_; 
v___x_6324_ = lean_array_fget_borrowed(v___y_6323_, v_hi_6300_);
v___x_6325_ = lean_array_fget_borrowed(v___y_6323_, v_lo_6299_);
lean_inc(v___x_6325_);
lean_inc(v___x_6324_);
v___x_6326_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5___redArg___lam__0(v___x_6312_, v___x_6324_, v___x_6325_);
if (v___x_6326_ == 0)
{
v___y_6317_ = v___y_6323_;
goto v___jp_6316_;
}
else
{
lean_object* v___x_6327_; 
v___x_6327_ = lean_array_fswap(v___y_6323_, v_lo_6299_, v_hi_6300_);
v___y_6317_ = v___x_6327_;
goto v___jp_6316_;
}
}
}
v___jp_6301_:
{
lean_object* v_pivot_6303_; lean_object* v___x_6304_; lean_object* v_fst_6305_; lean_object* v_snd_6306_; uint8_t v___x_6307_; 
v_pivot_6303_ = lean_array_fget(v___y_6302_, v_hi_6300_);
lean_inc_n(v_lo_6299_, 2);
v___x_6304_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5_spec__5___redArg(v_hi_6300_, v_pivot_6303_, v___y_6302_, v_lo_6299_, v_lo_6299_);
v_fst_6305_ = lean_ctor_get(v___x_6304_, 0);
lean_inc(v_fst_6305_);
v_snd_6306_ = lean_ctor_get(v___x_6304_, 1);
lean_inc(v_snd_6306_);
lean_dec_ref(v___x_6304_);
v___x_6307_ = lean_nat_dec_le(v_hi_6300_, v_fst_6305_);
if (v___x_6307_ == 0)
{
lean_object* v___x_6308_; lean_object* v___x_6309_; lean_object* v___x_6310_; 
v___x_6308_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5___redArg(v_n_6297_, v_snd_6306_, v_lo_6299_, v_fst_6305_);
v___x_6309_ = lean_unsigned_to_nat(1u);
v___x_6310_ = lean_nat_add(v_fst_6305_, v___x_6309_);
lean_dec(v_fst_6305_);
v_as_6298_ = v___x_6308_;
v_lo_6299_ = v___x_6310_;
goto _start;
}
else
{
lean_dec(v_fst_6305_);
lean_dec(v_lo_6299_);
return v_snd_6306_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5___redArg___boxed(lean_object* v_n_6332_, lean_object* v_as_6333_, lean_object* v_lo_6334_, lean_object* v_hi_6335_){
_start:
{
lean_object* v_res_6336_; 
v_res_6336_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5___redArg(v_n_6332_, v_as_6333_, v_lo_6334_, v_hi_6335_);
lean_dec(v_hi_6335_);
lean_dec(v_n_6332_);
return v_res_6336_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__3___redArg(lean_object* v___y_6337_, lean_object* v___x_6338_, lean_object* v_n_6339_, lean_object* v_j_6340_, lean_object* v_a_6341_){
_start:
{
lean_object* v_zero_6342_; uint8_t v_isZero_6343_; 
v_zero_6342_ = lean_unsigned_to_nat(0u);
v_isZero_6343_ = lean_nat_dec_eq(v_j_6340_, v_zero_6342_);
if (v_isZero_6343_ == 1)
{
lean_dec(v_j_6340_);
return v_a_6341_;
}
else
{
lean_object* v___x_6344_; lean_object* v___x_6345_; lean_object* v_toSignature_6346_; lean_object* v_name_6347_; lean_object* v___x_6348_; lean_object* v_one_6349_; lean_object* v_n_6350_; lean_object* v___x_6351_; lean_object* v___x_6352_; 
v___x_6344_ = lean_nat_sub(v_n_6339_, v_j_6340_);
v___x_6345_ = lean_array_fget_borrowed(v___y_6337_, v___x_6344_);
v_toSignature_6346_ = lean_ctor_get(v___x_6345_, 0);
v_name_6347_ = lean_ctor_get(v_toSignature_6346_, 0);
v___x_6348_ = lean_box(0);
v_one_6349_ = lean_unsigned_to_nat(1u);
v_n_6350_ = lean_nat_sub(v_j_6340_, v_one_6349_);
lean_dec(v_j_6340_);
v___x_6351_ = lean_array_get_borrowed(v___x_6348_, v___x_6338_, v___x_6344_);
lean_dec(v___x_6344_);
lean_inc(v___x_6351_);
lean_inc(v_name_6347_);
v___x_6352_ = l_Lean_Compiler_LCNF_UnreachableBranches_addFunctionSummary(v_a_6341_, v_name_6347_, v___x_6351_);
v_j_6340_ = v_n_6350_;
v_a_6341_ = v___x_6352_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__3___redArg___boxed(lean_object* v___y_6354_, lean_object* v___x_6355_, lean_object* v_n_6356_, lean_object* v_j_6357_, lean_object* v_a_6358_){
_start:
{
lean_object* v_res_6359_; 
v_res_6359_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__3___redArg(v___y_6354_, v___x_6355_, v_n_6356_, v_j_6357_, v_a_6358_);
lean_dec(v_n_6356_);
lean_dec_ref(v___x_6355_);
lean_dec_ref(v___y_6354_);
return v_res_6359_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Decl_elimDeadBranches___closed__0(void){
_start:
{
lean_object* v___x_6360_; lean_object* v___x_6361_; 
v___x_6360_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__3___closed__0_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__3___closed__0_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__3___closed__0_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_);
v___x_6361_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6361_, 0, v___x_6360_);
return v___x_6361_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Decl_elimDeadBranches___closed__1(void){
_start:
{
lean_object* v___x_6362_; lean_object* v___x_6363_; 
v___x_6362_ = lean_obj_once(&l_Lean_Compiler_LCNF_Decl_elimDeadBranches___closed__0, &l_Lean_Compiler_LCNF_Decl_elimDeadBranches___closed__0_once, _init_l_Lean_Compiler_LCNF_Decl_elimDeadBranches___closed__0);
v___x_6363_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6363_, 0, v___x_6362_);
lean_ctor_set(v___x_6363_, 1, v___x_6362_);
return v___x_6363_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Decl_elimDeadBranches(lean_object* v_decls_6366_, lean_object* v_a_6367_, lean_object* v_a_6368_, lean_object* v_a_6369_, lean_object* v_a_6370_){
_start:
{
lean_object* v___y_6373_; size_t v___y_6374_; lean_object* v___y_6375_; lean_object* v___y_6376_; size_t v___y_6377_; lean_object* v___y_6378_; lean_object* v___y_6413_; lean_object* v___y_6414_; lean_object* v___y_6415_; uint8_t v___y_6416_; lean_object* v___y_6417_; uint8_t v___y_6418_; lean_object* v___y_6419_; size_t v___y_6420_; lean_object* v___y_6421_; lean_object* v___y_6422_; lean_object* v___y_6423_; lean_object* v___y_6424_; lean_object* v___y_6425_; size_t v___y_6426_; lean_object* v_a_6427_; lean_object* v___y_6437_; lean_object* v___y_6438_; lean_object* v___y_6439_; uint8_t v___y_6440_; lean_object* v___y_6441_; uint8_t v___y_6442_; lean_object* v___y_6443_; size_t v___y_6444_; lean_object* v___y_6445_; lean_object* v___y_6446_; lean_object* v___y_6447_; lean_object* v___y_6448_; lean_object* v___y_6449_; size_t v___y_6450_; lean_object* v_a_6451_; lean_object* v___x_6463_; lean_object* v___y_6465_; uint8_t v___y_6466_; lean_object* v___y_6467_; uint8_t v___y_6468_; lean_object* v___y_6469_; size_t v___y_6470_; lean_object* v___y_6471_; lean_object* v___y_6472_; lean_object* v___y_6473_; lean_object* v___y_6474_; lean_object* v___y_6475_; size_t v___y_6476_; lean_object* v___y_6518_; lean_object* v___x_6542_; lean_object* v___y_6544_; lean_object* v___y_6545_; uint8_t v___x_6547_; 
v___x_6463_ = lean_unsigned_to_nat(0u);
v___x_6542_ = lean_array_get_size(v_decls_6366_);
v___x_6547_ = lean_nat_dec_eq(v___x_6542_, v___x_6463_);
if (v___x_6547_ == 0)
{
lean_object* v___x_6548_; lean_object* v___x_6549_; lean_object* v___y_6551_; uint8_t v___x_6553_; 
v___x_6548_ = lean_unsigned_to_nat(1u);
v___x_6549_ = lean_nat_sub(v___x_6542_, v___x_6548_);
v___x_6553_ = lean_nat_dec_le(v___x_6463_, v___x_6549_);
if (v___x_6553_ == 0)
{
lean_inc(v___x_6549_);
v___y_6551_ = v___x_6549_;
goto v___jp_6550_;
}
else
{
v___y_6551_ = v___x_6463_;
goto v___jp_6550_;
}
v___jp_6550_:
{
uint8_t v___x_6552_; 
v___x_6552_ = lean_nat_dec_le(v___y_6551_, v___x_6549_);
if (v___x_6552_ == 0)
{
lean_dec(v___x_6549_);
lean_inc(v___y_6551_);
v___y_6544_ = v___y_6551_;
v___y_6545_ = v___y_6551_;
goto v___jp_6543_;
}
else
{
v___y_6544_ = v___y_6551_;
v___y_6545_ = v___x_6549_;
goto v___jp_6543_;
}
}
}
else
{
v___y_6518_ = v_decls_6366_;
goto v___jp_6517_;
}
v___jp_6372_:
{
if (lean_obj_tag(v___y_6378_) == 0)
{
lean_object* v___x_6379_; lean_object* v_assignments_6380_; lean_object* v_funVals_6381_; lean_object* v___x_6382_; lean_object* v_env_6383_; lean_object* v_nextMacroScope_6384_; lean_object* v_ngen_6385_; lean_object* v_auxDeclNGen_6386_; lean_object* v_traceState_6387_; lean_object* v_recordedDeps_6388_; lean_object* v_messages_6389_; lean_object* v_infoState_6390_; lean_object* v_snapshotTasks_6391_; lean_object* v___x_6393_; uint8_t v_isShared_6394_; uint8_t v_isSharedCheck_6402_; 
lean_dec_ref_known(v___y_6378_, 1);
v___x_6379_ = lean_st_ref_get(v___y_6376_);
lean_dec(v___y_6376_);
v_assignments_6380_ = lean_ctor_get(v___x_6379_, 0);
lean_inc_ref(v_assignments_6380_);
v_funVals_6381_ = lean_ctor_get(v___x_6379_, 1);
lean_inc_ref(v_funVals_6381_);
lean_dec(v___x_6379_);
v___x_6382_ = lean_st_ref_take(v_a_6370_);
v_env_6383_ = lean_ctor_get(v___x_6382_, 0);
v_nextMacroScope_6384_ = lean_ctor_get(v___x_6382_, 1);
v_ngen_6385_ = lean_ctor_get(v___x_6382_, 2);
v_auxDeclNGen_6386_ = lean_ctor_get(v___x_6382_, 3);
v_traceState_6387_ = lean_ctor_get(v___x_6382_, 4);
v_recordedDeps_6388_ = lean_ctor_get(v___x_6382_, 6);
v_messages_6389_ = lean_ctor_get(v___x_6382_, 7);
v_infoState_6390_ = lean_ctor_get(v___x_6382_, 8);
v_snapshotTasks_6391_ = lean_ctor_get(v___x_6382_, 9);
v_isSharedCheck_6402_ = !lean_is_exclusive(v___x_6382_);
if (v_isSharedCheck_6402_ == 0)
{
lean_object* v_unused_6403_; 
v_unused_6403_ = lean_ctor_get(v___x_6382_, 5);
lean_dec(v_unused_6403_);
v___x_6393_ = v___x_6382_;
v_isShared_6394_ = v_isSharedCheck_6402_;
goto v_resetjp_6392_;
}
else
{
lean_inc(v_snapshotTasks_6391_);
lean_inc(v_infoState_6390_);
lean_inc(v_messages_6389_);
lean_inc(v_recordedDeps_6388_);
lean_inc(v_traceState_6387_);
lean_inc(v_auxDeclNGen_6386_);
lean_inc(v_ngen_6385_);
lean_inc(v_nextMacroScope_6384_);
lean_inc(v_env_6383_);
lean_dec(v___x_6382_);
v___x_6393_ = lean_box(0);
v_isShared_6394_ = v_isSharedCheck_6402_;
goto v_resetjp_6392_;
}
v_resetjp_6392_:
{
lean_object* v___x_6395_; lean_object* v___x_6396_; lean_object* v___x_6398_; 
lean_inc(v___y_6375_);
v___x_6395_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__3___redArg(v___y_6373_, v_funVals_6381_, v___y_6375_, v___y_6375_, v_env_6383_);
lean_dec(v___y_6375_);
lean_dec_ref(v_funVals_6381_);
v___x_6396_ = lean_obj_once(&l_Lean_Compiler_LCNF_Decl_elimDeadBranches___closed__1, &l_Lean_Compiler_LCNF_Decl_elimDeadBranches___closed__1_once, _init_l_Lean_Compiler_LCNF_Decl_elimDeadBranches___closed__1);
if (v_isShared_6394_ == 0)
{
lean_ctor_set(v___x_6393_, 5, v___x_6396_);
lean_ctor_set(v___x_6393_, 0, v___x_6395_);
v___x_6398_ = v___x_6393_;
goto v_reusejp_6397_;
}
else
{
lean_object* v_reuseFailAlloc_6401_; 
v_reuseFailAlloc_6401_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_6401_, 0, v___x_6395_);
lean_ctor_set(v_reuseFailAlloc_6401_, 1, v_nextMacroScope_6384_);
lean_ctor_set(v_reuseFailAlloc_6401_, 2, v_ngen_6385_);
lean_ctor_set(v_reuseFailAlloc_6401_, 3, v_auxDeclNGen_6386_);
lean_ctor_set(v_reuseFailAlloc_6401_, 4, v_traceState_6387_);
lean_ctor_set(v_reuseFailAlloc_6401_, 5, v___x_6396_);
lean_ctor_set(v_reuseFailAlloc_6401_, 6, v_recordedDeps_6388_);
lean_ctor_set(v_reuseFailAlloc_6401_, 7, v_messages_6389_);
lean_ctor_set(v_reuseFailAlloc_6401_, 8, v_infoState_6390_);
lean_ctor_set(v_reuseFailAlloc_6401_, 9, v_snapshotTasks_6391_);
v___x_6398_ = v_reuseFailAlloc_6401_;
goto v_reusejp_6397_;
}
v_reusejp_6397_:
{
lean_object* v___x_6399_; lean_object* v___x_6400_; 
v___x_6399_ = lean_st_ref_put(v_a_6370_, v___x_6398_);
v___x_6400_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__4___redArg(v_assignments_6380_, v___y_6377_, v___y_6374_, v___y_6373_, v_a_6367_, v_a_6368_, v_a_6369_, v_a_6370_);
lean_dec_ref(v_assignments_6380_);
return v___x_6400_;
}
}
}
else
{
lean_object* v_a_6404_; lean_object* v___x_6406_; uint8_t v_isShared_6407_; uint8_t v_isSharedCheck_6411_; 
lean_dec(v___y_6376_);
lean_dec(v___y_6375_);
lean_dec_ref(v___y_6373_);
v_a_6404_ = lean_ctor_get(v___y_6378_, 0);
v_isSharedCheck_6411_ = !lean_is_exclusive(v___y_6378_);
if (v_isSharedCheck_6411_ == 0)
{
v___x_6406_ = v___y_6378_;
v_isShared_6407_ = v_isSharedCheck_6411_;
goto v_resetjp_6405_;
}
else
{
lean_inc(v_a_6404_);
lean_dec(v___y_6378_);
v___x_6406_ = lean_box(0);
v_isShared_6407_ = v_isSharedCheck_6411_;
goto v_resetjp_6405_;
}
v_resetjp_6405_:
{
lean_object* v___x_6409_; 
if (v_isShared_6407_ == 0)
{
v___x_6409_ = v___x_6406_;
goto v_reusejp_6408_;
}
else
{
lean_object* v_reuseFailAlloc_6410_; 
v_reuseFailAlloc_6410_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6410_, 0, v_a_6404_);
v___x_6409_ = v_reuseFailAlloc_6410_;
goto v_reusejp_6408_;
}
v_reusejp_6408_:
{
return v___x_6409_;
}
}
}
}
v___jp_6412_:
{
lean_object* v___x_6428_; double v___x_6429_; double v___x_6430_; lean_object* v___x_6431_; lean_object* v___x_6432_; lean_object* v___x_6433_; lean_object* v___x_6434_; lean_object* v___x_6435_; 
v___x_6428_ = lean_io_get_num_heartbeats();
v___x_6429_ = lean_float_of_nat(v___y_6413_);
lean_dec(v___y_6413_);
v___x_6430_ = lean_float_of_nat(v___x_6428_);
lean_dec(v___x_6428_);
v___x_6431_ = lean_box_float(v___x_6429_);
v___x_6432_ = lean_box_float(v___x_6430_);
v___x_6433_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6433_, 0, v___x_6431_);
lean_ctor_set(v___x_6433_, 1, v___x_6432_);
v___x_6434_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6434_, 0, v_a_6427_);
lean_ctor_set(v___x_6434_, 1, v___x_6433_);
lean_inc_ref(v___y_6419_);
lean_inc(v___y_6423_);
v___x_6435_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2(v___y_6423_, v___y_6416_, v___y_6419_, v___y_6421_, v___y_6418_, v___y_6414_, v___y_6415_, v___x_6434_, v___y_6425_, v___y_6424_, v_a_6367_, v_a_6368_, v_a_6369_, v_a_6370_);
lean_dec_ref(v___y_6425_);
v___y_6373_ = v___y_6417_;
v___y_6374_ = v___y_6420_;
v___y_6375_ = v___y_6422_;
v___y_6376_ = v___y_6424_;
v___y_6377_ = v___y_6426_;
v___y_6378_ = v___x_6435_;
goto v___jp_6372_;
}
v___jp_6436_:
{
lean_object* v___x_6452_; double v___x_6453_; double v___x_6454_; double v___x_6455_; double v___x_6456_; double v___x_6457_; lean_object* v___x_6458_; lean_object* v___x_6459_; lean_object* v___x_6460_; lean_object* v___x_6461_; lean_object* v___x_6462_; 
v___x_6452_ = lean_io_mono_nanos_now();
v___x_6453_ = lean_float_of_nat(v___y_6439_);
lean_dec(v___y_6439_);
v___x_6454_ = lean_float_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__1, &l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__1_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__1);
v___x_6455_ = lean_float_div(v___x_6453_, v___x_6454_);
v___x_6456_ = lean_float_of_nat(v___x_6452_);
lean_dec(v___x_6452_);
v___x_6457_ = lean_float_div(v___x_6456_, v___x_6454_);
v___x_6458_ = lean_box_float(v___x_6455_);
v___x_6459_ = lean_box_float(v___x_6457_);
v___x_6460_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6460_, 0, v___x_6458_);
lean_ctor_set(v___x_6460_, 1, v___x_6459_);
v___x_6461_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6461_, 0, v_a_6451_);
lean_ctor_set(v___x_6461_, 1, v___x_6460_);
lean_inc_ref(v___y_6443_);
lean_inc(v___y_6447_);
v___x_6462_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2(v___y_6447_, v___y_6440_, v___y_6443_, v___y_6445_, v___y_6442_, v___y_6437_, v___y_6438_, v___x_6461_, v___y_6449_, v___y_6448_, v_a_6367_, v_a_6368_, v_a_6369_, v_a_6370_);
lean_dec_ref(v___y_6449_);
v___y_6373_ = v___y_6441_;
v___y_6374_ = v___y_6444_;
v___y_6375_ = v___y_6446_;
v___y_6376_ = v___y_6448_;
v___y_6377_ = v___y_6450_;
v___y_6378_ = v___x_6462_;
goto v___jp_6372_;
}
v___jp_6464_:
{
lean_object* v___x_6477_; lean_object* v_a_6478_; lean_object* v___x_6479_; uint8_t v___x_6480_; 
v___x_6477_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0___redArg(v_a_6370_);
v_a_6478_ = lean_ctor_get(v___x_6477_, 0);
lean_inc(v_a_6478_);
lean_dec_ref(v___x_6477_);
v___x_6479_ = l_Lean_trace_profiler_useHeartbeats;
v___x_6480_ = l_Lean_Option_get___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__1(v___y_6471_, v___x_6479_);
if (v___x_6480_ == 0)
{
lean_object* v___x_6481_; lean_object* v___x_6482_; 
v___x_6481_ = lean_io_mono_nanos_now();
v___x_6482_ = l_Lean_Compiler_LCNF_UnreachableBranches_inferMain(v___x_6463_, v___y_6475_, v___y_6474_, v_a_6367_, v_a_6368_, v_a_6369_, v_a_6370_);
if (lean_obj_tag(v___x_6482_) == 0)
{
lean_object* v_a_6483_; lean_object* v___x_6485_; uint8_t v_isShared_6486_; uint8_t v_isSharedCheck_6490_; 
v_a_6483_ = lean_ctor_get(v___x_6482_, 0);
v_isSharedCheck_6490_ = !lean_is_exclusive(v___x_6482_);
if (v_isSharedCheck_6490_ == 0)
{
v___x_6485_ = v___x_6482_;
v_isShared_6486_ = v_isSharedCheck_6490_;
goto v_resetjp_6484_;
}
else
{
lean_inc(v_a_6483_);
lean_dec(v___x_6482_);
v___x_6485_ = lean_box(0);
v_isShared_6486_ = v_isSharedCheck_6490_;
goto v_resetjp_6484_;
}
v_resetjp_6484_:
{
lean_object* v___x_6488_; 
if (v_isShared_6486_ == 0)
{
lean_ctor_set_tag(v___x_6485_, 1);
v___x_6488_ = v___x_6485_;
goto v_reusejp_6487_;
}
else
{
lean_object* v_reuseFailAlloc_6489_; 
v_reuseFailAlloc_6489_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6489_, 0, v_a_6483_);
v___x_6488_ = v_reuseFailAlloc_6489_;
goto v_reusejp_6487_;
}
v_reusejp_6487_:
{
v___y_6437_ = v_a_6478_;
v___y_6438_ = v___y_6465_;
v___y_6439_ = v___x_6481_;
v___y_6440_ = v___y_6466_;
v___y_6441_ = v___y_6467_;
v___y_6442_ = v___y_6468_;
v___y_6443_ = v___y_6469_;
v___y_6444_ = v___y_6470_;
v___y_6445_ = v___y_6471_;
v___y_6446_ = v___y_6472_;
v___y_6447_ = v___y_6473_;
v___y_6448_ = v___y_6474_;
v___y_6449_ = v___y_6475_;
v___y_6450_ = v___y_6476_;
v_a_6451_ = v___x_6488_;
goto v___jp_6436_;
}
}
}
else
{
lean_object* v_a_6491_; lean_object* v___x_6493_; uint8_t v_isShared_6494_; uint8_t v_isSharedCheck_6498_; 
v_a_6491_ = lean_ctor_get(v___x_6482_, 0);
v_isSharedCheck_6498_ = !lean_is_exclusive(v___x_6482_);
if (v_isSharedCheck_6498_ == 0)
{
v___x_6493_ = v___x_6482_;
v_isShared_6494_ = v_isSharedCheck_6498_;
goto v_resetjp_6492_;
}
else
{
lean_inc(v_a_6491_);
lean_dec(v___x_6482_);
v___x_6493_ = lean_box(0);
v_isShared_6494_ = v_isSharedCheck_6498_;
goto v_resetjp_6492_;
}
v_resetjp_6492_:
{
lean_object* v___x_6496_; 
if (v_isShared_6494_ == 0)
{
lean_ctor_set_tag(v___x_6493_, 0);
v___x_6496_ = v___x_6493_;
goto v_reusejp_6495_;
}
else
{
lean_object* v_reuseFailAlloc_6497_; 
v_reuseFailAlloc_6497_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6497_, 0, v_a_6491_);
v___x_6496_ = v_reuseFailAlloc_6497_;
goto v_reusejp_6495_;
}
v_reusejp_6495_:
{
v___y_6437_ = v_a_6478_;
v___y_6438_ = v___y_6465_;
v___y_6439_ = v___x_6481_;
v___y_6440_ = v___y_6466_;
v___y_6441_ = v___y_6467_;
v___y_6442_ = v___y_6468_;
v___y_6443_ = v___y_6469_;
v___y_6444_ = v___y_6470_;
v___y_6445_ = v___y_6471_;
v___y_6446_ = v___y_6472_;
v___y_6447_ = v___y_6473_;
v___y_6448_ = v___y_6474_;
v___y_6449_ = v___y_6475_;
v___y_6450_ = v___y_6476_;
v_a_6451_ = v___x_6496_;
goto v___jp_6436_;
}
}
}
}
else
{
lean_object* v___x_6499_; lean_object* v___x_6500_; 
v___x_6499_ = lean_io_get_num_heartbeats();
v___x_6500_ = l_Lean_Compiler_LCNF_UnreachableBranches_inferMain(v___x_6463_, v___y_6475_, v___y_6474_, v_a_6367_, v_a_6368_, v_a_6369_, v_a_6370_);
if (lean_obj_tag(v___x_6500_) == 0)
{
lean_object* v_a_6501_; lean_object* v___x_6503_; uint8_t v_isShared_6504_; uint8_t v_isSharedCheck_6508_; 
v_a_6501_ = lean_ctor_get(v___x_6500_, 0);
v_isSharedCheck_6508_ = !lean_is_exclusive(v___x_6500_);
if (v_isSharedCheck_6508_ == 0)
{
v___x_6503_ = v___x_6500_;
v_isShared_6504_ = v_isSharedCheck_6508_;
goto v_resetjp_6502_;
}
else
{
lean_inc(v_a_6501_);
lean_dec(v___x_6500_);
v___x_6503_ = lean_box(0);
v_isShared_6504_ = v_isSharedCheck_6508_;
goto v_resetjp_6502_;
}
v_resetjp_6502_:
{
lean_object* v___x_6506_; 
if (v_isShared_6504_ == 0)
{
lean_ctor_set_tag(v___x_6503_, 1);
v___x_6506_ = v___x_6503_;
goto v_reusejp_6505_;
}
else
{
lean_object* v_reuseFailAlloc_6507_; 
v_reuseFailAlloc_6507_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6507_, 0, v_a_6501_);
v___x_6506_ = v_reuseFailAlloc_6507_;
goto v_reusejp_6505_;
}
v_reusejp_6505_:
{
v___y_6413_ = v___x_6499_;
v___y_6414_ = v_a_6478_;
v___y_6415_ = v___y_6465_;
v___y_6416_ = v___y_6466_;
v___y_6417_ = v___y_6467_;
v___y_6418_ = v___y_6468_;
v___y_6419_ = v___y_6469_;
v___y_6420_ = v___y_6470_;
v___y_6421_ = v___y_6471_;
v___y_6422_ = v___y_6472_;
v___y_6423_ = v___y_6473_;
v___y_6424_ = v___y_6474_;
v___y_6425_ = v___y_6475_;
v___y_6426_ = v___y_6476_;
v_a_6427_ = v___x_6506_;
goto v___jp_6412_;
}
}
}
else
{
lean_object* v_a_6509_; lean_object* v___x_6511_; uint8_t v_isShared_6512_; uint8_t v_isSharedCheck_6516_; 
v_a_6509_ = lean_ctor_get(v___x_6500_, 0);
v_isSharedCheck_6516_ = !lean_is_exclusive(v___x_6500_);
if (v_isSharedCheck_6516_ == 0)
{
v___x_6511_ = v___x_6500_;
v_isShared_6512_ = v_isSharedCheck_6516_;
goto v_resetjp_6510_;
}
else
{
lean_inc(v_a_6509_);
lean_dec(v___x_6500_);
v___x_6511_ = lean_box(0);
v_isShared_6512_ = v_isSharedCheck_6516_;
goto v_resetjp_6510_;
}
v_resetjp_6510_:
{
lean_object* v___x_6514_; 
if (v_isShared_6512_ == 0)
{
lean_ctor_set_tag(v___x_6511_, 0);
v___x_6514_ = v___x_6511_;
goto v_reusejp_6513_;
}
else
{
lean_object* v_reuseFailAlloc_6515_; 
v_reuseFailAlloc_6515_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6515_, 0, v_a_6509_);
v___x_6514_ = v_reuseFailAlloc_6515_;
goto v_reusejp_6513_;
}
v_reusejp_6513_:
{
v___y_6413_ = v___x_6499_;
v___y_6414_ = v_a_6478_;
v___y_6415_ = v___y_6465_;
v___y_6416_ = v___y_6466_;
v___y_6417_ = v___y_6467_;
v___y_6418_ = v___y_6468_;
v___y_6419_ = v___y_6469_;
v___y_6420_ = v___y_6470_;
v___y_6421_ = v___y_6471_;
v___y_6422_ = v___y_6472_;
v___y_6423_ = v___y_6473_;
v___y_6424_ = v___y_6474_;
v___y_6425_ = v___y_6475_;
v___y_6426_ = v___y_6476_;
v_a_6427_ = v___x_6514_;
goto v___jp_6412_;
}
}
}
}
}
v___jp_6517_:
{
lean_object* v___f_6519_; size_t v_sz_6520_; size_t v___x_6521_; lean_object* v_assignments_6522_; lean_object* v___x_6523_; lean_object* v___x_6524_; lean_object* v_funVals_6525_; lean_object* v_ctx_6526_; lean_object* v_state_6527_; lean_object* v___x_6528_; uint8_t v___x_6529_; lean_object* v___x_6530_; lean_object* v___x_6531_; lean_object* v_toCold_6532_; lean_object* v_options_6533_; uint8_t v_hasTrace_6534_; 
lean_inc_ref_n(v___y_6518_, 3);
v___f_6519_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Decl_elimDeadBranches___lam__0___boxed), 9, 1);
lean_closure_set(v___f_6519_, 0, v___y_6518_);
v_sz_6520_ = lean_array_size(v___y_6518_);
v___x_6521_ = ((size_t)0ULL);
v_assignments_6522_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__0(v_sz_6520_, v___x_6521_, v___y_6518_);
v___x_6523_ = lean_array_get_size(v___y_6518_);
v___x_6524_ = ((lean_object*)(l_Lean_Compiler_LCNF_Decl_elimDeadBranches___closed__2));
v_funVals_6525_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__2___redArg(v___y_6518_, v___x_6523_, v___x_6523_, v___x_6524_);
v_ctx_6526_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_ctx_6526_, 0, v___y_6518_);
lean_ctor_set(v_ctx_6526_, 1, v___x_6463_);
v_state_6527_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_state_6527_, 0, v_assignments_6522_);
lean_ctor_set(v_state_6527_, 1, v_funVals_6525_);
v___x_6528_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__3));
v___x_6529_ = 1;
v___x_6530_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__4));
v___x_6531_ = lean_st_mk_ref(v_state_6527_);
v_toCold_6532_ = lean_ctor_get(v_a_6369_, 0);
v_options_6533_ = lean_ctor_get(v_toCold_6532_, 2);
v_hasTrace_6534_ = lean_ctor_get_uint8(v_options_6533_, sizeof(void*)*1);
if (v_hasTrace_6534_ == 0)
{
lean_object* v___x_6535_; 
lean_dec_ref(v___f_6519_);
v___x_6535_ = l_Lean_Compiler_LCNF_UnreachableBranches_inferMain(v___x_6463_, v_ctx_6526_, v___x_6531_, v_a_6367_, v_a_6368_, v_a_6369_, v_a_6370_);
lean_dec_ref_known(v_ctx_6526_, 2);
v___y_6373_ = v___y_6518_;
v___y_6374_ = v___x_6521_;
v___y_6375_ = v___x_6523_;
v___y_6376_ = v___x_6531_;
v___y_6377_ = v_sz_6520_;
v___y_6378_ = v___x_6535_;
goto v___jp_6372_;
}
else
{
lean_object* v_inheritedTraceOptions_6536_; lean_object* v___x_6537_; uint8_t v___x_6538_; 
v_inheritedTraceOptions_6536_ = lean_ctor_get(v_toCold_6532_, 11);
v___x_6537_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__7, &l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__7_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__7);
v___x_6538_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_6536_, v_options_6533_, v___x_6537_);
if (v___x_6538_ == 0)
{
lean_object* v___x_6539_; uint8_t v___x_6540_; 
v___x_6539_ = l_Lean_trace_profiler;
v___x_6540_ = l_Lean_Option_get___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__1(v_options_6533_, v___x_6539_);
if (v___x_6540_ == 0)
{
lean_object* v___x_6541_; 
lean_dec_ref(v___f_6519_);
v___x_6541_ = l_Lean_Compiler_LCNF_UnreachableBranches_inferMain(v___x_6463_, v_ctx_6526_, v___x_6531_, v_a_6367_, v_a_6368_, v_a_6369_, v_a_6370_);
lean_dec_ref_known(v_ctx_6526_, 2);
v___y_6373_ = v___y_6518_;
v___y_6374_ = v___x_6521_;
v___y_6375_ = v___x_6523_;
v___y_6376_ = v___x_6531_;
v___y_6377_ = v_sz_6520_;
v___y_6378_ = v___x_6541_;
goto v___jp_6372_;
}
else
{
v___y_6465_ = v___f_6519_;
v___y_6466_ = v___x_6529_;
v___y_6467_ = v___y_6518_;
v___y_6468_ = v___x_6538_;
v___y_6469_ = v___x_6530_;
v___y_6470_ = v___x_6521_;
v___y_6471_ = v_options_6533_;
v___y_6472_ = v___x_6523_;
v___y_6473_ = v___x_6528_;
v___y_6474_ = v___x_6531_;
v___y_6475_ = v_ctx_6526_;
v___y_6476_ = v_sz_6520_;
goto v___jp_6464_;
}
}
else
{
v___y_6465_ = v___f_6519_;
v___y_6466_ = v___x_6529_;
v___y_6467_ = v___y_6518_;
v___y_6468_ = v___x_6538_;
v___y_6469_ = v___x_6530_;
v___y_6470_ = v___x_6521_;
v___y_6471_ = v_options_6533_;
v___y_6472_ = v___x_6523_;
v___y_6473_ = v___x_6528_;
v___y_6474_ = v___x_6531_;
v___y_6475_ = v_ctx_6526_;
v___y_6476_ = v_sz_6520_;
goto v___jp_6464_;
}
}
}
v___jp_6543_:
{
lean_object* v___x_6546_; 
v___x_6546_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5___redArg(v___x_6542_, v_decls_6366_, v___y_6544_, v___y_6545_);
lean_dec(v___y_6545_);
v___y_6518_ = v___x_6546_;
goto v___jp_6517_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Decl_elimDeadBranches___boxed(lean_object* v_decls_6554_, lean_object* v_a_6555_, lean_object* v_a_6556_, lean_object* v_a_6557_, lean_object* v_a_6558_, lean_object* v_a_6559_){
_start:
{
lean_object* v_res_6560_; 
v_res_6560_ = l_Lean_Compiler_LCNF_Decl_elimDeadBranches(v_decls_6554_, v_a_6555_, v_a_6556_, v_a_6557_, v_a_6558_);
lean_dec(v_a_6558_);
lean_dec_ref(v_a_6557_);
lean_dec(v_a_6556_);
lean_dec_ref(v_a_6555_);
return v_res_6560_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__2(lean_object* v___y_6561_, lean_object* v_n_6562_, lean_object* v_j_6563_, lean_object* v_a_6564_, lean_object* v_a_6565_){
_start:
{
lean_object* v___x_6566_; 
v___x_6566_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__2___redArg(v___y_6561_, v_n_6562_, v_j_6563_, v_a_6565_);
return v___x_6566_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__2___boxed(lean_object* v___y_6567_, lean_object* v_n_6568_, lean_object* v_j_6569_, lean_object* v_a_6570_, lean_object* v_a_6571_){
_start:
{
lean_object* v_res_6572_; 
v_res_6572_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__2(v___y_6567_, v_n_6568_, v_j_6569_, v_a_6570_, v_a_6571_);
lean_dec(v_n_6568_);
lean_dec_ref(v___y_6567_);
return v_res_6572_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__3(lean_object* v___y_6573_, lean_object* v___x_6574_, lean_object* v_n_6575_, lean_object* v_j_6576_, lean_object* v_a_6577_, lean_object* v_a_6578_){
_start:
{
lean_object* v___x_6579_; 
v___x_6579_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__3___redArg(v___y_6573_, v___x_6574_, v_n_6575_, v_j_6576_, v_a_6578_);
return v___x_6579_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__3___boxed(lean_object* v___y_6580_, lean_object* v___x_6581_, lean_object* v_n_6582_, lean_object* v_j_6583_, lean_object* v_a_6584_, lean_object* v_a_6585_){
_start:
{
lean_object* v_res_6586_; 
v_res_6586_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__3(v___y_6580_, v___x_6581_, v_n_6582_, v_j_6583_, v_a_6584_, v_a_6585_);
lean_dec(v_n_6582_);
lean_dec_ref(v___x_6581_);
lean_dec_ref(v___y_6580_);
return v_res_6586_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__4(lean_object* v___x_6587_, lean_object* v_as_6588_, size_t v_sz_6589_, size_t v_i_6590_, lean_object* v_bs_6591_, lean_object* v___y_6592_, lean_object* v___y_6593_, lean_object* v___y_6594_, lean_object* v___y_6595_){
_start:
{
lean_object* v___x_6597_; 
v___x_6597_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__4___redArg(v___x_6587_, v_sz_6589_, v_i_6590_, v_bs_6591_, v___y_6592_, v___y_6593_, v___y_6594_, v___y_6595_);
return v___x_6597_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__4___boxed(lean_object* v___x_6598_, lean_object* v_as_6599_, lean_object* v_sz_6600_, lean_object* v_i_6601_, lean_object* v_bs_6602_, lean_object* v___y_6603_, lean_object* v___y_6604_, lean_object* v___y_6605_, lean_object* v___y_6606_, lean_object* v___y_6607_){
_start:
{
size_t v_sz_boxed_6608_; size_t v_i_boxed_6609_; lean_object* v_res_6610_; 
v_sz_boxed_6608_ = lean_unbox_usize(v_sz_6600_);
lean_dec(v_sz_6600_);
v_i_boxed_6609_ = lean_unbox_usize(v_i_6601_);
lean_dec(v_i_6601_);
v_res_6610_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__4(v___x_6598_, v_as_6599_, v_sz_boxed_6608_, v_i_boxed_6609_, v_bs_6602_, v___y_6603_, v___y_6604_, v___y_6605_, v___y_6606_);
lean_dec(v___y_6606_);
lean_dec_ref(v___y_6605_);
lean_dec(v___y_6604_);
lean_dec_ref(v___y_6603_);
lean_dec_ref(v_as_6599_);
lean_dec_ref(v___x_6598_);
return v_res_6610_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5(lean_object* v_n_6611_, lean_object* v_as_6612_, lean_object* v_lo_6613_, lean_object* v_hi_6614_, lean_object* v_w_6615_, lean_object* v_hlo_6616_, lean_object* v_hhi_6617_){
_start:
{
lean_object* v___x_6618_; 
v___x_6618_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5___redArg(v_n_6611_, v_as_6612_, v_lo_6613_, v_hi_6614_);
return v___x_6618_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5___boxed(lean_object* v_n_6619_, lean_object* v_as_6620_, lean_object* v_lo_6621_, lean_object* v_hi_6622_, lean_object* v_w_6623_, lean_object* v_hlo_6624_, lean_object* v_hhi_6625_){
_start:
{
lean_object* v_res_6626_; 
v_res_6626_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5(v_n_6619_, v_as_6620_, v_lo_6621_, v_hi_6622_, v_w_6623_, v_hlo_6624_, v_hhi_6625_);
lean_dec(v_hi_6622_);
lean_dec(v_n_6619_);
return v_res_6626_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5_spec__5(lean_object* v_n_6627_, lean_object* v_lo_6628_, lean_object* v_hi_6629_, lean_object* v_hhi_6630_, lean_object* v_pivot_6631_, lean_object* v_as_6632_, lean_object* v_i_6633_, lean_object* v_k_6634_, lean_object* v_ilo_6635_, lean_object* v_ik_6636_, lean_object* v_w_6637_){
_start:
{
lean_object* v___x_6638_; 
v___x_6638_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5_spec__5___redArg(v_hi_6629_, v_pivot_6631_, v_as_6632_, v_i_6633_, v_k_6634_);
return v___x_6638_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5_spec__5___boxed(lean_object* v_n_6639_, lean_object* v_lo_6640_, lean_object* v_hi_6641_, lean_object* v_hhi_6642_, lean_object* v_pivot_6643_, lean_object* v_as_6644_, lean_object* v_i_6645_, lean_object* v_k_6646_, lean_object* v_ilo_6647_, lean_object* v_ik_6648_, lean_object* v_w_6649_){
_start:
{
lean_object* v_res_6650_; 
v_res_6650_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5_spec__5(v_n_6639_, v_lo_6640_, v_hi_6641_, v_hhi_6642_, v_pivot_6643_, v_as_6644_, v_i_6645_, v_k_6646_, v_ilo_6647_, v_ik_6648_, v_w_6649_);
lean_dec(v_hi_6641_);
lean_dec(v_lo_6640_);
lean_dec(v_n_6639_);
return v_res_6650_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_6710_; lean_object* v___x_6711_; lean_object* v___x_6712_; 
v___x_6710_ = lean_unsigned_to_nat(3955956072u);
v___x_6711_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__18_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_));
v___x_6712_ = l_Lean_Name_num___override(v___x_6711_, v___x_6710_);
return v___x_6712_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_6714_; lean_object* v___x_6715_; lean_object* v___x_6716_; 
v___x_6714_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__20_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_));
v___x_6715_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_);
v___x_6716_ = l_Lean_Name_str___override(v___x_6715_, v___x_6714_);
return v___x_6716_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_6718_; lean_object* v___x_6719_; lean_object* v___x_6720_; 
v___x_6718_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_));
v___x_6719_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_);
v___x_6720_ = l_Lean_Name_str___override(v___x_6719_, v___x_6718_);
return v___x_6720_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_6721_; lean_object* v___x_6722_; lean_object* v___x_6723_; 
v___x_6721_ = lean_unsigned_to_nat(2u);
v___x_6722_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_);
v___x_6723_ = l_Lean_Name_num___override(v___x_6722_, v___x_6721_);
return v___x_6723_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_6725_; uint8_t v___x_6726_; lean_object* v___x_6727_; lean_object* v___x_6728_; 
v___x_6725_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__3));
v___x_6726_ = 1;
v___x_6727_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_);
v___x_6728_ = l_Lean_registerTraceClass(v___x_6725_, v___x_6726_, v___x_6727_);
return v___x_6728_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2____boxed(lean_object* v_a_6729_){
_start:
{
lean_object* v_res_6730_; 
v_res_6730_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_();
return v_res_6730_;
}
}
lean_object* runtime_initialize_Lean_Compiler_LCNF_InferType(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Compiler_LCNF_ElimDeadBranches(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Compiler_LCNF_InferType(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Compiler_LCNF_UnreachableBranches_instInhabitedValue_default = _init_l_Lean_Compiler_LCNF_UnreachableBranches_instInhabitedValue_default();
lean_mark_persistent(l_Lean_Compiler_LCNF_UnreachableBranches_instInhabitedValue_default);
l_Lean_Compiler_LCNF_UnreachableBranches_instInhabitedValue = _init_l_Lean_Compiler_LCNF_UnreachableBranches_instInhabitedValue();
lean_mark_persistent(l_Lean_Compiler_LCNF_UnreachableBranches_instInhabitedValue);
l_Lean_Compiler_LCNF_UnreachableBranches_Value_maxValueDepth = _init_l_Lean_Compiler_LCNF_UnreachableBranches_Value_maxValueDepth();
lean_mark_persistent(l_Lean_Compiler_LCNF_UnreachableBranches_Value_maxValueDepth);
res = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_();
if (lean_io_result_is_error(res)) return res;
l_Lean_Compiler_LCNF_UnreachableBranches_functionSummariesExt = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Compiler_LCNF_UnreachableBranches_functionSummariesExt);
lean_dec_ref(res);
res = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Compiler_LCNF_ElimDeadBranches(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Compiler_LCNF_InferType(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Compiler_LCNF_ElimDeadBranches(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Compiler_LCNF_InferType(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_ElimDeadBranches(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Compiler_LCNF_ElimDeadBranches(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Compiler_LCNF_ElimDeadBranches(builtin);
}
#ifdef __cplusplus
}
#endif
