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
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_push(lean_object*, lean_object*);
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
lean_object* lean_array_fget(lean_object*, lean_object*);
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
double lean_float_of_nat(lean_object*);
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
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "<exception thrown while producing trace node message>"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2___closed__0 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2___closed__0_value;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__0_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "elimDeadBranches"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__1 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__1_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(253, 55, 142, 128, 91, 63, 88, 28)}};
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__2_value_aux_0),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(94, 80, 110, 205, 32, 43, 118, 213)}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__2 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__2_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__3 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__3_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__4 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__4_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__4_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__5 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__5_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__6;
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
static const lean_ctor_object l_Lean_Compiler_LCNF_elimDeadBranches___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(160, 204, 232, 255, 130, 130, 66, 205)}};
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
if (!lean_is_scalar(v_x_92_))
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
else
{
uint8_t v___x_93_; 
v___x_93_ = 0;
return v___x_93_;
}
}
}
LEAN_EXPORT uint8_t l_List_all___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_beq_spec__1(lean_object* v_bs_98_, lean_object* v_x_99_){
_start:
{
if (!lean_is_scalar(v_x_99_))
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
else
{
uint8_t v___x_100_; 
v___x_100_ = 1;
return v___x_100_;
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
if (!lean_is_scalar(v_x_141_))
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
else
{
lean_dec(v_x_139_);
return v_x_140_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat_spec__3(lean_object* v_x_153_, lean_object* v_x_154_){
_start:
{
if (!lean_is_scalar(v_x_153_))
{
lean_object* v_tail_156_; 
v_tail_156_ = lean_ctor_get(v_x_153_, 1);
if (!lean_is_scalar(v_tail_156_))
{
lean_object* v_head_158_; lean_object* v___x_159_; 
lean_inc_ref(v_tail_156_);
v_head_158_ = lean_ctor_get(v_x_153_, 0);
lean_inc(v_head_158_);
lean_dec_ref_known(v_x_153_, 2);
v___x_159_ = l_List_foldl___at___00Std_Format_joinSep___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat_spec__3_spec__3(v_x_154_, v_head_158_, v_tail_156_);
return v___x_159_;
}
else
{
lean_object* v_head_157_; 
lean_dec(v_x_154_);
v_head_157_ = lean_ctor_get(v_x_153_, 0);
lean_inc(v_head_157_);
lean_dec_ref_known(v_x_153_, 2);
return v_head_157_;
}
}
else
{
lean_object* v___x_155_; 
lean_dec(v_x_154_);
v___x_155_ = lean_box(0);
return v___x_155_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat_spec__0(lean_object* v_a_169_, lean_object* v_a_170_){
_start:
{
if (!lean_is_scalar(v_a_169_))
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
else
{
lean_object* v___x_171_; 
v___x_171_ = l_List_reverse___redArg(v_a_170_);
return v___x_171_;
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
if (!lean_is_scalar(v_a_243_))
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
else
{
lean_object* v___x_245_; 
v___x_245_ = l_List_reverse___redArg(v_a_244_);
return v___x_245_;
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
uint8_t v___x_118__boxed_338_; uint8_t v_res_339_; lean_object* v_r_340_; 
v___x_118__boxed_338_ = lean_unbox(v___x_336_);
v_res_339_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_merge_eligible___lam__0(v___x_118__boxed_338_, v_v_337_);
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
if (!lean_is_scalar(v_x_408_))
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
else
{
uint8_t v___x_409_; 
v___x_409_ = 1;
return v___x_409_;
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
if (!lean_is_scalar(v_x_454_))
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
else
{
lean_dec(v_x_452_);
return v_x_453_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0_spec__0(lean_object* v_x_467_, lean_object* v_x_468_){
_start:
{
if (!lean_is_scalar(v_x_467_))
{
lean_object* v_tail_470_; 
v_tail_470_ = lean_ctor_get(v_x_467_, 1);
if (!lean_is_scalar(v_tail_470_))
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
else
{
lean_object* v_head_471_; lean_object* v___x_472_; 
lean_dec(v_x_468_);
v_head_471_ = lean_ctor_get(v_x_467_, 0);
lean_inc(v_head_471_);
lean_dec_ref_known(v_x_467_, 2);
v___x_472_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat(v_head_471_);
return v___x_472_;
}
}
else
{
lean_object* v___x_469_; 
lean_dec(v_x_468_);
v___x_469_ = lean_box(0);
return v___x_469_;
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
if (!lean_is_scalar(v_a_495_))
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
else
{
lean_object* v___x_496_; 
v___x_496_ = ((lean_object*)(l_List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0___redArg___closed__1));
return v___x_496_;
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
v___x_519_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_merge_inductHasNumCtors(v___y_517_, v_env_512_, v___x_518_);
lean_dec(v___y_517_);
if (v___x_519_ == 0)
{
return v___y_516_;
}
else
{
lean_object* v___x_520_; 
lean_dec(v___y_516_);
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
v___y_516_ = v___y_522_;
v___y_517_ = v_i_523_;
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
v___y_516_ = v___y_522_;
v___y_517_ = v_i_523_;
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
if (!lean_is_scalar(v_vs_587_))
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
else
{
lean_object* v___x_607_; 
v___x_607_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_607_, 0, v_v_588_);
lean_ctor_set(v___x_607_, 1, v_vs_587_);
return v___x_607_;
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
if (!lean_is_scalar(v_x_641_))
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
else
{
return v_x_640_;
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
if (!lean_is_scalar(v_x_671_))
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
else
{
uint8_t v___x_672_; 
v___x_672_ = 0;
return v___x_672_;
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
if (!lean_is_scalar(v_a_741_))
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
else
{
lean_object* v___x_743_; 
lean_dec(v_forbiddenTypes_739_);
v___x_743_ = l_List_reverse___redArg(v_a_742_);
return v___x_743_;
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
if (!lean_is_scalar(v_x_793_))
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
else
{
uint8_t v___x_794_; 
v___x_794_ = 0;
return v___x_794_;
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
if (!lean_is_scalar(v_as_x27_818_))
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
else
{
lean_object* v___x_820_; 
v___x_820_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_820_, 0, v_b_819_);
return v___x_820_;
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
if (!lean_is_scalar(v_fst_849_))
{
return v_fst_849_;
}
else
{
return v___x_845_;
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
if (lean_ptr_tag(v_x_898_) == 0)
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
if (!lean_is_scalar(v_x_918_))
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
else
{
return v_x_917_;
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
lean_object* v___x_1039_; lean_object* v___x_1040_; lean_object* v___x_1041_; lean_object* v___x_1042_; lean_object* v___x_1043_; lean_object* v___f_1044_; lean_object* v___x_1494__overap_1045_; lean_object* v___x_1046_; 
v___x_1039_ = l_StateRefT_x27_instMonad___redArg(v___x_1038_);
v___x_1040_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go_spec__0___closed__3, &l_panic___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go_spec__0___closed__3_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go_spec__0___closed__3);
v___x_1041_ = lean_box(0);
v___x_1042_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1042_, 0, v___x_1040_);
lean_ctor_set(v___x_1042_, 1, v___x_1041_);
v___x_1043_ = l_instInhabitedOfMonad___redArg(v___x_1039_, v___x_1042_);
v___f_1044_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1044_, 0, v___x_1043_);
v___x_1494__overap_1045_ = lean_panic_fn_borrowed(v___f_1044_, v_msg_1008_);
lean_dec_ref(v___f_1044_);
lean_inc(v___y_1012_);
lean_inc_ref(v___y_1011_);
lean_inc(v___y_1010_);
lean_inc_ref(v___y_1009_);
v___x_1046_ = lean_apply_5(v___x_1494__overap_1045_, v___y_1009_, v___y_1010_, v___y_1011_, v___y_1012_, lean_box(0));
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
if (lean_ptr_tag(v___x_1226_) == 0)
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
if (lean_ptr_tag(v___x_1256_) == 0)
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
if (lean_ptr_tag(v___x_1177_) == 0)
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
v___y_1119_ = v___y_1168_;
v___y_1120_ = v_ctorName_1164_;
v___y_1121_ = v___y_1166_;
v___y_1122_ = v___y_1167_;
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
v___y_1119_ = v___y_1168_;
v___y_1120_ = v_ctorName_1164_;
v___y_1121_ = v___y_1166_;
v___y_1122_ = v___y_1167_;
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
lean_ctor_set(v___x_1128_, 0, v___y_1120_);
lean_ctor_set(v___x_1128_, 1, v___x_1127_);
lean_ctor_set(v___x_1128_, 2, v_snd_1125_);
v___x_1129_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go___closed__1));
v___x_1130_ = l_Lean_Compiler_LCNF_mkAuxLetDecl(v___x_1126_, v___x_1128_, v___x_1129_, v___y_1123_, v___y_1121_, v___y_1122_, v___y_1119_);
if (lean_ptr_tag(v___x_1130_) == 0)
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
if (lean_ptr_tag(v___x_1295_) == 0)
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
if (lean_ptr_tag(v___x_1336_) == 0)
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
if (!lean_is_scalar(v___x_1386_))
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
else
{
lean_object* v___x_1387_; 
v___x_1387_ = lean_box(0);
return v___x_1387_;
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
if (lean_ptr_tag(v_x_1417_) == 0)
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
size_t v_x_955__boxed_1439_; uint8_t v_res_1440_; lean_object* v_r_1441_; 
v_x_955__boxed_1439_ = lean_unbox_usize(v_x_1437_);
lean_dec(v_x_1437_);
v_res_1440_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0_spec__0___redArg(v_x_1436_, v_x_955__boxed_1439_, v_x_1438_);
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
if (lean_ptr_tag(v_x_1501_) == 0)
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
if (lean_ptr_tag(v_x_1698_) == 0)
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
lean_object* v___x_1710_; uint8_t v_isShared_1711_; uint8_t v_isSharedCheck_1748_; 
lean_inc_ref(v_es_1703_);
v_isSharedCheck_1748_ = !lean_is_exclusive(v_x_1698_);
if (v_isSharedCheck_1748_ == 0)
{
lean_object* v_unused_1749_; 
v_unused_1749_ = lean_ctor_get(v_x_1698_, 0);
lean_dec(v_unused_1749_);
v___x_1710_ = v_x_1698_;
v_isShared_1711_ = v_isSharedCheck_1748_;
goto v_resetjp_1709_;
}
else
{
lean_dec(v_x_1698_);
v___x_1710_ = lean_box(0);
v_isShared_1711_ = v_isSharedCheck_1748_;
goto v_resetjp_1709_;
}
v_resetjp_1709_:
{
lean_object* v_xs_1712_; lean_object* v_v_1713_; lean_object* v___x_1714_; lean_object* v_xs_x27_1715_; lean_object* v___y_1717_; 
v_xs_1712_ = lean_ensure_exclusive_array(v_es_1703_);
v_v_1713_ = lean_array_fget_borrowed(v_xs_1712_, v_j_1706_);
v___x_1714_ = lean_box(0);
v_xs_x27_1715_ = lean_array_fset_exclusive_no_dec(v_xs_1712_, v_j_1706_, v___x_1714_);
switch(lean_obj_tag(v_v_1713_))
{
case 0:
{
lean_object* v_key_1722_; lean_object* v_val_1723_; lean_object* v___x_1725_; uint8_t v_isShared_1726_; uint8_t v_isSharedCheck_1733_; 
v_key_1722_ = lean_ctor_get(v_v_1713_, 0);
v_val_1723_ = lean_ctor_get(v_v_1713_, 1);
v_isSharedCheck_1733_ = !lean_is_exclusive(v_v_1713_);
if (v_isSharedCheck_1733_ == 0)
{
v___x_1725_ = v_v_1713_;
v_isShared_1726_ = v_isSharedCheck_1733_;
goto v_resetjp_1724_;
}
else
{
lean_inc(v_val_1723_);
lean_inc(v_key_1722_);
lean_dec(v_v_1713_);
v___x_1725_ = lean_box(0);
v_isShared_1726_ = v_isSharedCheck_1733_;
goto v_resetjp_1724_;
}
v_resetjp_1724_:
{
uint8_t v___x_1727_; 
v___x_1727_ = lean_name_eq(v_x_1701_, v_key_1722_);
if (v___x_1727_ == 0)
{
lean_object* v___x_1728_; lean_object* v___x_1729_; 
lean_del_object(v___x_1725_);
v___x_1728_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_1722_, v_val_1723_, v_x_1701_, v_x_1702_);
v___x_1729_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1729_, 0, v___x_1728_);
v___y_1717_ = v___x_1729_;
goto v___jp_1716_;
}
else
{
lean_object* v___x_1731_; 
lean_dec(v_val_1723_);
lean_dec(v_key_1722_);
if (v_isShared_1726_ == 0)
{
lean_ctor_set(v___x_1725_, 1, v_x_1702_);
lean_ctor_set(v___x_1725_, 0, v_x_1701_);
v___x_1731_ = v___x_1725_;
goto v_reusejp_1730_;
}
else
{
lean_object* v_reuseFailAlloc_1732_; 
v_reuseFailAlloc_1732_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1732_, 0, v_x_1701_);
lean_ctor_set(v_reuseFailAlloc_1732_, 1, v_x_1702_);
v___x_1731_ = v_reuseFailAlloc_1732_;
goto v_reusejp_1730_;
}
v_reusejp_1730_:
{
v___y_1717_ = v___x_1731_;
goto v___jp_1716_;
}
}
}
}
case 1:
{
lean_object* v_node_1734_; lean_object* v___x_1736_; uint8_t v_isShared_1737_; uint8_t v_isSharedCheck_1746_; 
v_node_1734_ = lean_ctor_get(v_v_1713_, 0);
v_isSharedCheck_1746_ = !lean_is_exclusive(v_v_1713_);
if (v_isSharedCheck_1746_ == 0)
{
v___x_1736_ = v_v_1713_;
v_isShared_1737_ = v_isSharedCheck_1746_;
goto v_resetjp_1735_;
}
else
{
lean_inc(v_node_1734_);
lean_dec(v_v_1713_);
v___x_1736_ = lean_box(0);
v_isShared_1737_ = v_isSharedCheck_1746_;
goto v_resetjp_1735_;
}
v_resetjp_1735_:
{
size_t v___x_1738_; size_t v___x_1739_; size_t v___x_1740_; size_t v___x_1741_; lean_object* v___x_1742_; lean_object* v___x_1744_; 
v___x_1738_ = ((size_t)5ULL);
v___x_1739_ = lean_usize_shift_right(v_x_1699_, v___x_1738_);
v___x_1740_ = ((size_t)1ULL);
v___x_1741_ = lean_usize_add(v_x_1700_, v___x_1740_);
v___x_1742_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__6___redArg(v_node_1734_, v___x_1739_, v___x_1741_, v_x_1701_, v_x_1702_);
if (v_isShared_1737_ == 0)
{
lean_ctor_set(v___x_1736_, 0, v___x_1742_);
v___x_1744_ = v___x_1736_;
goto v_reusejp_1743_;
}
else
{
lean_object* v_reuseFailAlloc_1745_; 
v_reuseFailAlloc_1745_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1745_, 0, v___x_1742_);
v___x_1744_ = v_reuseFailAlloc_1745_;
goto v_reusejp_1743_;
}
v_reusejp_1743_:
{
v___y_1717_ = v___x_1744_;
goto v___jp_1716_;
}
}
}
default: 
{
lean_object* v___x_1747_; 
v___x_1747_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1747_, 0, v_x_1701_);
lean_ctor_set(v___x_1747_, 1, v_x_1702_);
v___y_1717_ = v___x_1747_;
goto v___jp_1716_;
}
}
v___jp_1716_:
{
lean_object* v___x_1718_; lean_object* v___x_1720_; 
v___x_1718_ = lean_array_fset(v_xs_x27_1715_, v_j_1706_, v___y_1717_);
lean_dec(v_j_1706_);
if (v_isShared_1711_ == 0)
{
lean_ctor_set(v___x_1710_, 0, v___x_1718_);
v___x_1720_ = v___x_1710_;
goto v_reusejp_1719_;
}
else
{
lean_object* v_reuseFailAlloc_1721_; 
v_reuseFailAlloc_1721_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1721_, 0, v___x_1718_);
v___x_1720_ = v_reuseFailAlloc_1721_;
goto v_reusejp_1719_;
}
v_reusejp_1719_:
{
return v___x_1720_;
}
}
}
}
}
else
{
lean_object* v_ks_1750_; lean_object* v_vs_1751_; lean_object* v___x_1753_; uint8_t v_isShared_1754_; uint8_t v_isSharedCheck_1769_; 
v_ks_1750_ = lean_ctor_get(v_x_1698_, 0);
v_vs_1751_ = lean_ctor_get(v_x_1698_, 1);
v_isSharedCheck_1769_ = !lean_is_exclusive(v_x_1698_);
if (v_isSharedCheck_1769_ == 0)
{
v___x_1753_ = v_x_1698_;
v_isShared_1754_ = v_isSharedCheck_1769_;
goto v_resetjp_1752_;
}
else
{
lean_inc(v_vs_1751_);
lean_inc(v_ks_1750_);
lean_dec(v_x_1698_);
v___x_1753_ = lean_box(0);
v_isShared_1754_ = v_isSharedCheck_1769_;
goto v_resetjp_1752_;
}
v_resetjp_1752_:
{
lean_object* v___x_1756_; 
if (v_isShared_1754_ == 0)
{
v___x_1756_ = v___x_1753_;
goto v_reusejp_1755_;
}
else
{
lean_object* v_reuseFailAlloc_1768_; 
v_reuseFailAlloc_1768_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1768_, 0, v_ks_1750_);
lean_ctor_set(v_reuseFailAlloc_1768_, 1, v_vs_1751_);
v___x_1756_ = v_reuseFailAlloc_1768_;
goto v_reusejp_1755_;
}
v_reusejp_1755_:
{
lean_object* v_newNode_1757_; size_t v___x_1758_; uint8_t v___x_1759_; 
v_newNode_1757_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__6_spec__9___redArg(v___x_1756_, v_x_1701_, v_x_1702_);
v___x_1758_ = ((size_t)7ULL);
v___x_1759_ = lean_usize_dec_le(v___x_1758_, v_x_1700_);
if (v___x_1759_ == 0)
{
lean_object* v___x_1760_; lean_object* v___x_1761_; uint8_t v___x_1762_; 
v___x_1760_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_1757_);
v___x_1761_ = lean_unsigned_to_nat(4u);
v___x_1762_ = lean_nat_dec_lt(v___x_1760_, v___x_1761_);
lean_dec(v___x_1760_);
if (v___x_1762_ == 0)
{
lean_object* v_ks_1763_; lean_object* v_vs_1764_; lean_object* v___x_1765_; lean_object* v___x_1766_; lean_object* v___x_1767_; 
v_ks_1763_ = lean_ctor_get(v_newNode_1757_, 0);
lean_inc_ref(v_ks_1763_);
v_vs_1764_ = lean_ctor_get(v_newNode_1757_, 1);
lean_inc_ref(v_vs_1764_);
lean_dec_ref(v_newNode_1757_);
v___x_1765_ = lean_unsigned_to_nat(0u);
v___x_1766_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__6___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__6___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__6___redArg___closed__0);
v___x_1767_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__6_spec__10___redArg(v_x_1700_, v_ks_1763_, v_vs_1764_, v___x_1765_, v___x_1766_);
lean_dec_ref(v_vs_1764_);
lean_dec_ref(v_ks_1763_);
return v___x_1767_;
}
else
{
return v_newNode_1757_;
}
}
else
{
return v_newNode_1757_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__6_spec__10___redArg(size_t v_depth_1770_, lean_object* v_keys_1771_, lean_object* v_vals_1772_, lean_object* v_i_1773_, lean_object* v_entries_1774_){
_start:
{
lean_object* v___x_1775_; uint8_t v___x_1776_; 
v___x_1775_ = lean_array_get_size(v_keys_1771_);
v___x_1776_ = lean_nat_dec_lt(v_i_1773_, v___x_1775_);
if (v___x_1776_ == 0)
{
lean_dec(v_i_1773_);
return v_entries_1774_;
}
else
{
lean_object* v_k_1777_; lean_object* v_v_1778_; uint64_t v___y_1780_; 
v_k_1777_ = lean_array_fget_borrowed(v_keys_1771_, v_i_1773_);
v_v_1778_ = lean_array_fget_borrowed(v_vals_1772_, v_i_1773_);
if (lean_obj_tag(v_k_1777_) == 0)
{
uint64_t v___x_1791_; 
v___x_1791_ = 1723ULL;
v___y_1780_ = v___x_1791_;
goto v___jp_1779_;
}
else
{
uint64_t v_hash_1792_; 
v_hash_1792_ = lean_ctor_get_uint64(v_k_1777_, sizeof(void*)*2);
v___y_1780_ = v_hash_1792_;
goto v___jp_1779_;
}
v___jp_1779_:
{
size_t v_h_1781_; size_t v___x_1782_; lean_object* v___x_1783_; size_t v___x_1784_; size_t v___x_1785_; size_t v___x_1786_; size_t v_h_1787_; lean_object* v___x_1788_; lean_object* v___x_1789_; 
v_h_1781_ = lean_uint64_to_usize(v___y_1780_);
v___x_1782_ = ((size_t)5ULL);
v___x_1783_ = lean_unsigned_to_nat(1u);
v___x_1784_ = ((size_t)1ULL);
v___x_1785_ = lean_usize_sub(v_depth_1770_, v___x_1784_);
v___x_1786_ = lean_usize_mul(v___x_1782_, v___x_1785_);
v_h_1787_ = lean_usize_shift_right(v_h_1781_, v___x_1786_);
v___x_1788_ = lean_nat_add(v_i_1773_, v___x_1783_);
lean_dec(v_i_1773_);
lean_inc(v_v_1778_);
lean_inc(v_k_1777_);
v___x_1789_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__6___redArg(v_entries_1774_, v_h_1787_, v_depth_1770_, v_k_1777_, v_v_1778_);
v_i_1773_ = v___x_1788_;
v_entries_1774_ = v___x_1789_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__6_spec__10___redArg___boxed(lean_object* v_depth_1793_, lean_object* v_keys_1794_, lean_object* v_vals_1795_, lean_object* v_i_1796_, lean_object* v_entries_1797_){
_start:
{
size_t v_depth_boxed_1798_; lean_object* v_res_1799_; 
v_depth_boxed_1798_ = lean_unbox_usize(v_depth_1793_);
lean_dec(v_depth_1793_);
v_res_1799_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__6_spec__10___redArg(v_depth_boxed_1798_, v_keys_1794_, v_vals_1795_, v_i_1796_, v_entries_1797_);
lean_dec_ref(v_vals_1795_);
lean_dec_ref(v_keys_1794_);
return v_res_1799_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__6___redArg___boxed(lean_object* v_x_1800_, lean_object* v_x_1801_, lean_object* v_x_1802_, lean_object* v_x_1803_, lean_object* v_x_1804_){
_start:
{
size_t v_x_1349__boxed_1805_; size_t v_x_1350__boxed_1806_; lean_object* v_res_1807_; 
v_x_1349__boxed_1805_ = lean_unbox_usize(v_x_1801_);
lean_dec(v_x_1801_);
v_x_1350__boxed_1806_ = lean_unbox_usize(v_x_1802_);
lean_dec(v_x_1802_);
v_res_1807_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__6___redArg(v_x_1800_, v_x_1349__boxed_1805_, v_x_1350__boxed_1806_, v_x_1803_, v_x_1804_);
return v_res_1807_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3___redArg(lean_object* v_x_1808_, lean_object* v_x_1809_, lean_object* v_x_1810_){
_start:
{
uint64_t v___y_1812_; 
if (lean_obj_tag(v_x_1809_) == 0)
{
uint64_t v___x_1816_; 
v___x_1816_ = 1723ULL;
v___y_1812_ = v___x_1816_;
goto v___jp_1811_;
}
else
{
uint64_t v_hash_1817_; 
v_hash_1817_ = lean_ctor_get_uint64(v_x_1809_, sizeof(void*)*2);
v___y_1812_ = v_hash_1817_;
goto v___jp_1811_;
}
v___jp_1811_:
{
size_t v___x_1813_; size_t v___x_1814_; lean_object* v___x_1815_; 
v___x_1813_ = lean_uint64_to_usize(v___y_1812_);
v___x_1814_ = ((size_t)1ULL);
v___x_1815_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__6___redArg(v_x_1808_, v___x_1813_, v___x_1814_, v_x_1809_, v_x_1810_);
return v___x_1815_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__4_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_(lean_object* v_s_1818_, lean_object* v_x_1819_){
_start:
{
lean_object* v_fst_1820_; lean_object* v_snd_1821_; lean_object* v___x_1822_; 
v_fst_1820_ = lean_ctor_get(v_x_1819_, 0);
lean_inc(v_fst_1820_);
v_snd_1821_ = lean_ctor_get(v_x_1819_, 1);
lean_inc(v_snd_1821_);
lean_dec_ref(v_x_1819_);
v___x_1822_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3___redArg(v_s_1818_, v_fst_1820_, v_snd_1821_);
return v___x_1822_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_1856_; lean_object* v___x_1857_; 
v___x_1856_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__14_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_));
v___x_1857_ = l_Lean_registerSimplePersistentEnvExtension___redArg(v___x_1856_);
return v___x_1857_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2____boxed(lean_object* v_a_1858_){
_start:
{
lean_object* v_res_1859_; 
v_res_1859_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_();
return v_res_1859_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0(lean_object* v_00_u03b2_1860_, lean_object* v_x_1861_, lean_object* v_x_1862_){
_start:
{
uint8_t v___x_1863_; 
v___x_1863_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0___redArg(v_x_1861_, v_x_1862_);
return v___x_1863_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0___boxed(lean_object* v_00_u03b2_1864_, lean_object* v_x_1865_, lean_object* v_x_1866_){
_start:
{
uint8_t v_res_1867_; lean_object* v_r_1868_; 
v_res_1867_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0(v_00_u03b2_1864_, v_x_1865_, v_x_1866_);
lean_dec(v_x_1866_);
lean_dec_ref(v_x_1865_);
v_r_1868_ = lean_box(v_res_1867_);
return v_r_1868_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1(lean_object* v_00_u03b2_1869_, lean_object* v_m_1870_){
_start:
{
lean_object* v___x_1871_; 
v___x_1871_ = l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1___redArg(v_m_1870_);
return v___x_1871_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1___boxed(lean_object* v_00_u03b2_1872_, lean_object* v_m_1873_){
_start:
{
lean_object* v_res_1874_; 
v_res_1874_ = l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1(v_00_u03b2_1872_, v_m_1873_);
lean_dec_ref(v_m_1873_);
return v_res_1874_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__2(lean_object* v_n_1875_, lean_object* v_as_1876_, lean_object* v_lo_1877_, lean_object* v_hi_1878_, lean_object* v_w_1879_, lean_object* v_hlo_1880_, lean_object* v_hhi_1881_){
_start:
{
lean_object* v___x_1882_; 
v___x_1882_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__2___redArg(v_n_1875_, v_as_1876_, v_lo_1877_, v_hi_1878_);
return v___x_1882_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__2___boxed(lean_object* v_n_1883_, lean_object* v_as_1884_, lean_object* v_lo_1885_, lean_object* v_hi_1886_, lean_object* v_w_1887_, lean_object* v_hlo_1888_, lean_object* v_hhi_1889_){
_start:
{
lean_object* v_res_1890_; 
v_res_1890_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__2(v_n_1883_, v_as_1884_, v_lo_1885_, v_hi_1886_, v_w_1887_, v_hlo_1888_, v_hhi_1889_);
lean_dec(v_hi_1886_);
lean_dec(v_n_1883_);
return v_res_1890_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3(lean_object* v_00_u03b2_1891_, lean_object* v_x_1892_, lean_object* v_x_1893_, lean_object* v_x_1894_){
_start:
{
lean_object* v___x_1895_; 
v___x_1895_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3___redArg(v_x_1892_, v_x_1893_, v_x_1894_);
return v___x_1895_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0_spec__0(lean_object* v_00_u03b2_1896_, lean_object* v_x_1897_, size_t v_x_1898_, lean_object* v_x_1899_){
_start:
{
uint8_t v___x_1900_; 
v___x_1900_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0_spec__0___redArg(v_x_1897_, v_x_1898_, v_x_1899_);
return v___x_1900_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object* v_00_u03b2_1901_, lean_object* v_x_1902_, lean_object* v_x_1903_, lean_object* v_x_1904_){
_start:
{
size_t v_x_1654__boxed_1905_; uint8_t v_res_1906_; lean_object* v_r_1907_; 
v_x_1654__boxed_1905_ = lean_unbox_usize(v_x_1903_);
lean_dec(v_x_1903_);
v_res_1906_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0_spec__0(v_00_u03b2_1901_, v_x_1902_, v_x_1654__boxed_1905_, v_x_1904_);
lean_dec(v_x_1904_);
lean_dec_ref(v_x_1902_);
v_r_1907_ = lean_box(v_res_1906_);
return v_r_1907_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2(lean_object* v_00_u03c3_1908_, lean_object* v_00_u03b2_1909_, lean_object* v_map_1910_, lean_object* v_f_1911_, lean_object* v_init_1912_){
_start:
{
lean_object* v___x_1913_; 
v___x_1913_ = l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2___redArg(v_map_1910_, v_f_1911_, v_init_1912_);
return v___x_1913_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2___boxed(lean_object* v_00_u03c3_1914_, lean_object* v_00_u03b2_1915_, lean_object* v_map_1916_, lean_object* v_f_1917_, lean_object* v_init_1918_){
_start:
{
lean_object* v_res_1919_; 
v_res_1919_ = l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2(v_00_u03c3_1914_, v_00_u03b2_1915_, v_map_1916_, v_f_1917_, v_init_1918_);
lean_dec_ref(v_map_1916_);
return v_res_1919_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__2_spec__4(lean_object* v_n_1920_, lean_object* v_lo_1921_, lean_object* v_hi_1922_, lean_object* v_hhi_1923_, lean_object* v_pivot_1924_, lean_object* v_as_1925_, lean_object* v_i_1926_, lean_object* v_k_1927_, lean_object* v_ilo_1928_, lean_object* v_ik_1929_, lean_object* v_w_1930_){
_start:
{
lean_object* v___x_1931_; 
v___x_1931_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__2_spec__4___redArg(v_hi_1922_, v_pivot_1924_, v_as_1925_, v_i_1926_, v_k_1927_);
return v___x_1931_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__2_spec__4___boxed(lean_object* v_n_1932_, lean_object* v_lo_1933_, lean_object* v_hi_1934_, lean_object* v_hhi_1935_, lean_object* v_pivot_1936_, lean_object* v_as_1937_, lean_object* v_i_1938_, lean_object* v_k_1939_, lean_object* v_ilo_1940_, lean_object* v_ik_1941_, lean_object* v_w_1942_){
_start:
{
lean_object* v_res_1943_; 
v_res_1943_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__2_spec__4(v_n_1932_, v_lo_1933_, v_hi_1934_, v_hhi_1935_, v_pivot_1936_, v_as_1937_, v_i_1938_, v_k_1939_, v_ilo_1940_, v_ik_1941_, v_w_1942_);
lean_dec_ref(v_pivot_1936_);
lean_dec(v_hi_1934_);
lean_dec(v_lo_1933_);
lean_dec(v_n_1932_);
return v_res_1943_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__6(lean_object* v_00_u03b2_1944_, lean_object* v_x_1945_, size_t v_x_1946_, size_t v_x_1947_, lean_object* v_x_1948_, lean_object* v_x_1949_){
_start:
{
lean_object* v___x_1950_; 
v___x_1950_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__6___redArg(v_x_1945_, v_x_1946_, v_x_1947_, v_x_1948_, v_x_1949_);
return v___x_1950_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__6___boxed(lean_object* v_00_u03b2_1951_, lean_object* v_x_1952_, lean_object* v_x_1953_, lean_object* v_x_1954_, lean_object* v_x_1955_, lean_object* v_x_1956_){
_start:
{
size_t v_x_1669__boxed_1957_; size_t v_x_1670__boxed_1958_; lean_object* v_res_1959_; 
v_x_1669__boxed_1957_ = lean_unbox_usize(v_x_1953_);
lean_dec(v_x_1953_);
v_x_1670__boxed_1958_ = lean_unbox_usize(v_x_1954_);
lean_dec(v_x_1954_);
v_res_1959_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__6(v_00_u03b2_1951_, v_x_1952_, v_x_1669__boxed_1957_, v_x_1670__boxed_1958_, v_x_1955_, v_x_1956_);
return v_res_1959_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1960_, lean_object* v_keys_1961_, lean_object* v_vals_1962_, lean_object* v_heq_1963_, lean_object* v_i_1964_, lean_object* v_k_1965_){
_start:
{
uint8_t v___x_1966_; 
v___x_1966_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0_spec__0_spec__1___redArg(v_keys_1961_, v_i_1964_, v_k_1965_);
return v___x_1966_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_1967_, lean_object* v_keys_1968_, lean_object* v_vals_1969_, lean_object* v_heq_1970_, lean_object* v_i_1971_, lean_object* v_k_1972_){
_start:
{
uint8_t v_res_1973_; lean_object* v_r_1974_; 
v_res_1973_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0_spec__0_spec__1(v_00_u03b2_1967_, v_keys_1968_, v_vals_1969_, v_heq_1970_, v_i_1971_, v_k_1972_);
lean_dec(v_k_1972_);
lean_dec_ref(v_vals_1969_);
lean_dec_ref(v_keys_1968_);
v_r_1974_ = lean_box(v_res_1973_);
return v_r_1974_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4___redArg(lean_object* v_map_1975_, lean_object* v_f_1976_, lean_object* v_init_1977_){
_start:
{
lean_object* v___x_1978_; 
v___x_1978_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7___redArg(v_f_1976_, v_map_1975_, v_init_1977_);
return v___x_1978_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4___redArg___boxed(lean_object* v_map_1979_, lean_object* v_f_1980_, lean_object* v_init_1981_){
_start:
{
lean_object* v_res_1982_; 
v_res_1982_ = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4___redArg(v_map_1979_, v_f_1980_, v_init_1981_);
lean_dec_ref(v_map_1979_);
return v_res_1982_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4(lean_object* v_00_u03c3_1983_, lean_object* v_00_u03b2_1984_, lean_object* v_map_1985_, lean_object* v_f_1986_, lean_object* v_init_1987_){
_start:
{
lean_object* v___x_1988_; 
v___x_1988_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7___redArg(v_f_1986_, v_map_1985_, v_init_1987_);
return v___x_1988_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4___boxed(lean_object* v_00_u03c3_1989_, lean_object* v_00_u03b2_1990_, lean_object* v_map_1991_, lean_object* v_f_1992_, lean_object* v_init_1993_){
_start:
{
lean_object* v_res_1994_; 
v_res_1994_ = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4(v_00_u03c3_1989_, v_00_u03b2_1990_, v_map_1991_, v_f_1992_, v_init_1993_);
lean_dec_ref(v_map_1991_);
return v_res_1994_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__6_spec__9(lean_object* v_00_u03b2_1995_, lean_object* v_n_1996_, lean_object* v_k_1997_, lean_object* v_v_1998_){
_start:
{
lean_object* v___x_1999_; 
v___x_1999_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__6_spec__9___redArg(v_n_1996_, v_k_1997_, v_v_1998_);
return v___x_1999_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__6_spec__10(lean_object* v_00_u03b2_2000_, size_t v_depth_2001_, lean_object* v_keys_2002_, lean_object* v_vals_2003_, lean_object* v_heq_2004_, lean_object* v_i_2005_, lean_object* v_entries_2006_){
_start:
{
lean_object* v___x_2007_; 
v___x_2007_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__6_spec__10___redArg(v_depth_2001_, v_keys_2002_, v_vals_2003_, v_i_2005_, v_entries_2006_);
return v___x_2007_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__6_spec__10___boxed(lean_object* v_00_u03b2_2008_, lean_object* v_depth_2009_, lean_object* v_keys_2010_, lean_object* v_vals_2011_, lean_object* v_heq_2012_, lean_object* v_i_2013_, lean_object* v_entries_2014_){
_start:
{
size_t v_depth_boxed_2015_; lean_object* v_res_2016_; 
v_depth_boxed_2015_ = lean_unbox_usize(v_depth_2009_);
lean_dec(v_depth_2009_);
v_res_2016_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__6_spec__10(v_00_u03b2_2008_, v_depth_boxed_2015_, v_keys_2010_, v_vals_2011_, v_heq_2012_, v_i_2013_, v_entries_2014_);
lean_dec_ref(v_vals_2011_);
lean_dec_ref(v_keys_2010_);
return v_res_2016_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7(lean_object* v_00_u03c3_2017_, lean_object* v_00_u03b1_2018_, lean_object* v_00_u03b2_2019_, lean_object* v_f_2020_, lean_object* v_x_2021_, lean_object* v_x_2022_){
_start:
{
lean_object* v___x_2023_; 
v___x_2023_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7___redArg(v_f_2020_, v_x_2021_, v_x_2022_);
return v___x_2023_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7___boxed(lean_object* v_00_u03c3_2024_, lean_object* v_00_u03b1_2025_, lean_object* v_00_u03b2_2026_, lean_object* v_f_2027_, lean_object* v_x_2028_, lean_object* v_x_2029_){
_start:
{
lean_object* v_res_2030_; 
v_res_2030_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7(v_00_u03c3_2024_, v_00_u03b1_2025_, v_00_u03b2_2026_, v_f_2027_, v_x_2028_, v_x_2029_);
lean_dec_ref(v_x_2028_);
return v_res_2030_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__6_spec__9_spec__11(lean_object* v_00_u03b2_2031_, lean_object* v_x_2032_, lean_object* v_x_2033_, lean_object* v_x_2034_, lean_object* v_x_2035_){
_start:
{
lean_object* v___x_2036_; 
v___x_2036_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__6_spec__9_spec__11___redArg(v_x_2032_, v_x_2033_, v_x_2034_, v_x_2035_);
return v___x_2036_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7_spec__10(lean_object* v_00_u03b1_2037_, lean_object* v_00_u03b2_2038_, lean_object* v_00_u03c3_2039_, lean_object* v_f_2040_, lean_object* v_as_2041_, size_t v_i_2042_, size_t v_stop_2043_, lean_object* v_b_2044_){
_start:
{
lean_object* v___x_2045_; 
v___x_2045_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7_spec__10___redArg(v_f_2040_, v_as_2041_, v_i_2042_, v_stop_2043_, v_b_2044_);
return v___x_2045_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7_spec__10___boxed(lean_object* v_00_u03b1_2046_, lean_object* v_00_u03b2_2047_, lean_object* v_00_u03c3_2048_, lean_object* v_f_2049_, lean_object* v_as_2050_, lean_object* v_i_2051_, lean_object* v_stop_2052_, lean_object* v_b_2053_){
_start:
{
size_t v_i_boxed_2054_; size_t v_stop_boxed_2055_; lean_object* v_res_2056_; 
v_i_boxed_2054_ = lean_unbox_usize(v_i_2051_);
lean_dec(v_i_2051_);
v_stop_boxed_2055_ = lean_unbox_usize(v_stop_2052_);
lean_dec(v_stop_2052_);
v_res_2056_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7_spec__10(v_00_u03b1_2046_, v_00_u03b2_2047_, v_00_u03c3_2048_, v_f_2049_, v_as_2050_, v_i_boxed_2054_, v_stop_boxed_2055_, v_b_2053_);
lean_dec_ref(v_as_2050_);
return v_res_2056_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7_spec__11(lean_object* v_00_u03c3_2057_, lean_object* v_00_u03b1_2058_, lean_object* v_00_u03b2_2059_, lean_object* v_f_2060_, lean_object* v_keys_2061_, lean_object* v_vals_2062_, lean_object* v_heq_2063_, lean_object* v_i_2064_, lean_object* v_acc_2065_){
_start:
{
lean_object* v___x_2066_; 
v___x_2066_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7_spec__11___redArg(v_f_2060_, v_keys_2061_, v_vals_2062_, v_i_2064_, v_acc_2065_);
return v___x_2066_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7_spec__11___boxed(lean_object* v_00_u03c3_2067_, lean_object* v_00_u03b1_2068_, lean_object* v_00_u03b2_2069_, lean_object* v_f_2070_, lean_object* v_keys_2071_, lean_object* v_vals_2072_, lean_object* v_heq_2073_, lean_object* v_i_2074_, lean_object* v_acc_2075_){
_start:
{
lean_object* v_res_2076_; 
v_res_2076_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7_spec__11(v_00_u03c3_2067_, v_00_u03b1_2068_, v_00_u03b2_2069_, v_f_2070_, v_keys_2071_, v_vals_2072_, v_heq_2073_, v_i_2074_, v_acc_2075_);
lean_dec_ref(v_vals_2072_);
lean_dec_ref(v_keys_2071_);
return v_res_2076_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_addFunctionSummary___lam__0(lean_object* v_addEntryFn_2077_, lean_object* v___x_2078_, lean_object* v_s_2079_){
_start:
{
lean_object* v_importedEntries_2080_; lean_object* v_state_2081_; lean_object* v___x_2083_; uint8_t v_isShared_2084_; uint8_t v_isSharedCheck_2089_; 
v_importedEntries_2080_ = lean_ctor_get(v_s_2079_, 0);
v_state_2081_ = lean_ctor_get(v_s_2079_, 1);
v_isSharedCheck_2089_ = !lean_is_exclusive(v_s_2079_);
if (v_isSharedCheck_2089_ == 0)
{
v___x_2083_ = v_s_2079_;
v_isShared_2084_ = v_isSharedCheck_2089_;
goto v_resetjp_2082_;
}
else
{
lean_inc(v_state_2081_);
lean_inc(v_importedEntries_2080_);
lean_dec(v_s_2079_);
v___x_2083_ = lean_box(0);
v_isShared_2084_ = v_isSharedCheck_2089_;
goto v_resetjp_2082_;
}
v_resetjp_2082_:
{
lean_object* v_state_2085_; lean_object* v___x_2087_; 
v_state_2085_ = lean_apply_2(v_addEntryFn_2077_, v_state_2081_, v___x_2078_);
if (v_isShared_2084_ == 0)
{
lean_ctor_set(v___x_2083_, 1, v_state_2085_);
v___x_2087_ = v___x_2083_;
goto v_reusejp_2086_;
}
else
{
lean_object* v_reuseFailAlloc_2088_; 
v_reuseFailAlloc_2088_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2088_, 0, v_importedEntries_2080_);
lean_ctor_set(v_reuseFailAlloc_2088_, 1, v_state_2085_);
v___x_2087_ = v_reuseFailAlloc_2088_;
goto v_reusejp_2086_;
}
v_reusejp_2086_:
{
return v___x_2087_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_addFunctionSummary(lean_object* v_env_2090_, lean_object* v_fid_2091_, lean_object* v_v_2092_){
_start:
{
lean_object* v___x_2093_; lean_object* v_toEnvExtension_2094_; lean_object* v_addEntryFn_2095_; lean_object* v_asyncMode_2096_; uint8_t v_logWrites_2097_; lean_object* v___x_2098_; lean_object* v___f_2099_; lean_object* v___x_2100_; uint8_t v___x_2101_; 
v___x_2093_ = l_Lean_Compiler_LCNF_UnreachableBranches_functionSummariesExt;
v_toEnvExtension_2094_ = lean_ctor_get(v___x_2093_, 0);
v_addEntryFn_2095_ = lean_ctor_get(v___x_2093_, 3);
v_asyncMode_2096_ = lean_ctor_get(v_toEnvExtension_2094_, 2);
v_logWrites_2097_ = lean_ctor_get_uint8(v_toEnvExtension_2094_, sizeof(void*)*6);
v___x_2098_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2098_, 0, v_fid_2091_);
lean_ctor_set(v___x_2098_, 1, v_v_2092_);
lean_inc(v_addEntryFn_2095_);
v___f_2099_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_UnreachableBranches_addFunctionSummary___lam__0), 3, 2);
lean_closure_set(v___f_2099_, 0, v_addEntryFn_2095_);
lean_closure_set(v___f_2099_, 1, v___x_2098_);
v___x_2100_ = lean_box(0);
v___x_2101_ = 1;
if (v_logWrites_2097_ == 0)
{
lean_object* v___x_2102_; 
lean_inc_ref(v_toEnvExtension_2094_);
v___x_2102_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2094_, v_env_2090_, v___f_2099_, v_asyncMode_2096_, v___x_2100_, v___x_2101_);
return v___x_2102_;
}
else
{
lean_object* v___x_2103_; lean_object* v___x_2104_; 
lean_inc_ref_n(v_toEnvExtension_2094_, 2);
v___x_2103_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_2094_, v_env_2090_);
lean_dec_ref(v_env_2090_);
v___x_2104_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2094_, v___x_2103_, v___f_2099_, v_asyncMode_2096_, v___x_2100_, v___x_2101_);
return v___x_2104_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_2105_, lean_object* v_vals_2106_, lean_object* v_i_2107_, lean_object* v_k_2108_){
_start:
{
lean_object* v___x_2109_; uint8_t v___x_2110_; 
v___x_2109_ = lean_array_get_size(v_keys_2105_);
v___x_2110_ = lean_nat_dec_lt(v_i_2107_, v___x_2109_);
if (v___x_2110_ == 0)
{
lean_object* v___x_2111_; 
lean_dec(v_i_2107_);
v___x_2111_ = lean_box(0);
return v___x_2111_;
}
else
{
lean_object* v_k_x27_2112_; uint8_t v___x_2113_; 
v_k_x27_2112_ = lean_array_fget_borrowed(v_keys_2105_, v_i_2107_);
v___x_2113_ = lean_name_eq(v_k_2108_, v_k_x27_2112_);
if (v___x_2113_ == 0)
{
lean_object* v___x_2114_; lean_object* v___x_2115_; 
v___x_2114_ = lean_unsigned_to_nat(1u);
v___x_2115_ = lean_nat_add(v_i_2107_, v___x_2114_);
lean_dec(v_i_2107_);
v_i_2107_ = v___x_2115_;
goto _start;
}
else
{
lean_object* v___x_2117_; lean_object* v___x_2118_; 
v___x_2117_ = lean_array_fget_borrowed(v_vals_2106_, v_i_2107_);
lean_dec(v_i_2107_);
lean_inc(v___x_2117_);
v___x_2118_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2118_, 0, v___x_2117_);
return v___x_2118_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_2119_, lean_object* v_vals_2120_, lean_object* v_i_2121_, lean_object* v_k_2122_){
_start:
{
lean_object* v_res_2123_; 
v_res_2123_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0_spec__0_spec__1___redArg(v_keys_2119_, v_vals_2120_, v_i_2121_, v_k_2122_);
lean_dec(v_k_2122_);
lean_dec_ref(v_vals_2120_);
lean_dec_ref(v_keys_2119_);
return v_res_2123_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0_spec__0___redArg(lean_object* v_x_2124_, size_t v_x_2125_, lean_object* v_x_2126_){
_start:
{
if (lean_ptr_tag(v_x_2124_) == 0)
{
lean_object* v_es_2127_; lean_object* v___x_2128_; size_t v___x_2129_; size_t v___x_2130_; lean_object* v_j_2131_; lean_object* v___x_2132_; 
v_es_2127_ = lean_ctor_get(v_x_2124_, 0);
v___x_2128_ = lean_box(2);
v___x_2129_ = ((size_t)31ULL);
v___x_2130_ = lean_usize_land(v_x_2125_, v___x_2129_);
v_j_2131_ = lean_usize_to_nat(v___x_2130_);
v___x_2132_ = lean_array_get_borrowed(v___x_2128_, v_es_2127_, v_j_2131_);
lean_dec(v_j_2131_);
switch(lean_obj_tag(v___x_2132_))
{
case 0:
{
lean_object* v_key_2133_; lean_object* v_val_2134_; uint8_t v___x_2135_; 
v_key_2133_ = lean_ctor_get(v___x_2132_, 0);
v_val_2134_ = lean_ctor_get(v___x_2132_, 1);
v___x_2135_ = lean_name_eq(v_x_2126_, v_key_2133_);
if (v___x_2135_ == 0)
{
lean_object* v___x_2136_; 
v___x_2136_ = lean_box(0);
return v___x_2136_;
}
else
{
lean_object* v___x_2137_; 
lean_inc(v_val_2134_);
v___x_2137_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2137_, 0, v_val_2134_);
return v___x_2137_;
}
}
case 1:
{
lean_object* v_node_2138_; size_t v___x_2139_; size_t v___x_2140_; 
v_node_2138_ = lean_ctor_get(v___x_2132_, 0);
v___x_2139_ = ((size_t)5ULL);
v___x_2140_ = lean_usize_shift_right(v_x_2125_, v___x_2139_);
v_x_2124_ = v_node_2138_;
v_x_2125_ = v___x_2140_;
goto _start;
}
default: 
{
lean_object* v___x_2142_; 
v___x_2142_ = lean_box(0);
return v___x_2142_;
}
}
}
else
{
lean_object* v_ks_2143_; lean_object* v_vs_2144_; lean_object* v___x_2145_; lean_object* v___x_2146_; 
v_ks_2143_ = lean_ctor_get(v_x_2124_, 0);
v_vs_2144_ = lean_ctor_get(v_x_2124_, 1);
v___x_2145_ = lean_unsigned_to_nat(0u);
v___x_2146_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0_spec__0_spec__1___redArg(v_ks_2143_, v_vs_2144_, v___x_2145_, v_x_2126_);
return v___x_2146_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0_spec__0___redArg___boxed(lean_object* v_x_2147_, lean_object* v_x_2148_, lean_object* v_x_2149_){
_start:
{
size_t v_x_409__boxed_2150_; lean_object* v_res_2151_; 
v_x_409__boxed_2150_ = lean_unbox_usize(v_x_2148_);
lean_dec(v_x_2148_);
v_res_2151_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0_spec__0___redArg(v_x_2147_, v_x_409__boxed_2150_, v_x_2149_);
lean_dec(v_x_2149_);
lean_dec_ref(v_x_2147_);
return v_res_2151_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0___redArg(lean_object* v_x_2152_, lean_object* v_x_2153_){
_start:
{
uint64_t v___y_2155_; 
if (lean_obj_tag(v_x_2153_) == 0)
{
uint64_t v___x_2158_; 
v___x_2158_ = 1723ULL;
v___y_2155_ = v___x_2158_;
goto v___jp_2154_;
}
else
{
uint64_t v_hash_2159_; 
v_hash_2159_ = lean_ctor_get_uint64(v_x_2153_, sizeof(void*)*2);
v___y_2155_ = v_hash_2159_;
goto v___jp_2154_;
}
v___jp_2154_:
{
size_t v___x_2156_; lean_object* v___x_2157_; 
v___x_2156_ = lean_uint64_to_usize(v___y_2155_);
v___x_2157_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0_spec__0___redArg(v_x_2152_, v___x_2156_, v_x_2153_);
return v___x_2157_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0___redArg___boxed(lean_object* v_x_2160_, lean_object* v_x_2161_){
_start:
{
lean_object* v_res_2162_; 
v_res_2162_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0___redArg(v_x_2160_, v_x_2161_);
lean_dec(v_x_2161_);
lean_dec_ref(v_x_2160_);
return v_res_2162_;
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__1___redArg(lean_object* v_as_2163_, lean_object* v_k_2164_, lean_object* v_x_2165_, lean_object* v_x_2166_){
_start:
{
lean_object* v___x_2167_; lean_object* v___x_2168_; lean_object* v_m_2169_; lean_object* v_a_2170_; uint8_t v___x_2171_; 
v___x_2167_ = lean_nat_add(v_x_2165_, v_x_2166_);
v___x_2168_ = lean_unsigned_to_nat(1u);
v_m_2169_ = lean_nat_shiftr(v___x_2167_, v___x_2168_);
lean_dec(v___x_2167_);
v_a_2170_ = lean_array_fget_borrowed(v_as_2163_, v_m_2169_);
v___x_2171_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__2___redArg___lam__0(v_a_2170_, v_k_2164_);
if (v___x_2171_ == 0)
{
uint8_t v___x_2172_; 
lean_dec(v_x_2166_);
v___x_2172_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__2___redArg___lam__0(v_k_2164_, v_a_2170_);
if (v___x_2172_ == 0)
{
lean_object* v___x_2173_; 
lean_dec(v_m_2169_);
lean_dec(v_x_2165_);
lean_inc(v_a_2170_);
v___x_2173_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2173_, 0, v_a_2170_);
return v___x_2173_;
}
else
{
lean_object* v___x_2174_; uint8_t v___x_2175_; 
v___x_2174_ = lean_unsigned_to_nat(0u);
v___x_2175_ = lean_nat_dec_eq(v_m_2169_, v___x_2174_);
if (v___x_2175_ == 0)
{
lean_object* v___x_2176_; uint8_t v___x_2177_; 
v___x_2176_ = lean_nat_sub(v_m_2169_, v___x_2168_);
lean_dec(v_m_2169_);
v___x_2177_ = lean_nat_dec_lt(v___x_2176_, v_x_2165_);
if (v___x_2177_ == 0)
{
v_x_2166_ = v___x_2176_;
goto _start;
}
else
{
lean_object* v___x_2179_; 
lean_dec(v___x_2176_);
lean_dec(v_x_2165_);
v___x_2179_ = lean_box(0);
return v___x_2179_;
}
}
else
{
lean_object* v___x_2180_; 
lean_dec(v_m_2169_);
lean_dec(v_x_2165_);
v___x_2180_ = lean_box(0);
return v___x_2180_;
}
}
}
else
{
uint8_t v___x_2181_; 
lean_dec(v_x_2165_);
v___x_2181_ = lean_nat_dec_lt(v_m_2169_, v_x_2166_);
if (v___x_2181_ == 0)
{
lean_object* v___x_2182_; 
lean_dec(v_m_2169_);
lean_dec(v_x_2166_);
v___x_2182_ = lean_box(0);
return v___x_2182_;
}
else
{
lean_object* v___x_2183_; 
v___x_2183_ = lean_nat_add(v_m_2169_, v___x_2168_);
lean_dec(v_m_2169_);
v_x_2165_ = v___x_2183_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__1___redArg___boxed(lean_object* v_as_2185_, lean_object* v_k_2186_, lean_object* v_x_2187_, lean_object* v_x_2188_){
_start:
{
lean_object* v_res_2189_; 
v_res_2189_ = l_Array_binSearchAux___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__1___redArg(v_as_2185_, v_k_2186_, v_x_2187_, v_x_2188_);
lean_dec_ref(v_k_2186_);
lean_dec_ref(v_as_2185_);
return v_res_2189_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f___closed__0(void){
_start:
{
lean_object* v___x_2190_; 
v___x_2190_ = l_Lean_PersistentHashMap_instInhabited___redArg();
return v___x_2190_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f___closed__1(void){
_start:
{
lean_object* v___x_2191_; lean_object* v___x_2192_; 
v___x_2191_ = lean_obj_once(&l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f___closed__0, &l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f___closed__0_once, _init_l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f___closed__0);
v___x_2192_ = lean_thunk_pure(v___x_2191_);
return v___x_2192_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f___closed__2(void){
_start:
{
lean_object* v___x_2193_; lean_object* v___x_2194_; lean_object* v___x_2195_; 
v___x_2193_ = lean_obj_once(&l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f___closed__1, &l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f___closed__1_once, _init_l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f___closed__1);
v___x_2194_ = lean_box(0);
v___x_2195_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2195_, 0, v___x_2194_);
lean_ctor_set(v___x_2195_, 1, v___x_2193_);
return v___x_2195_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f___closed__3(void){
_start:
{
lean_object* v___x_2196_; lean_object* v___x_2197_; 
v___x_2196_ = lean_obj_once(&l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f___closed__2, &l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f___closed__2_once, _init_l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f___closed__2);
v___x_2197_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_2196_);
return v___x_2197_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f(lean_object* v_env_2198_, lean_object* v_fid_2199_){
_start:
{
lean_object* v___x_2200_; lean_object* v___x_2201_; lean_object* v___x_2213_; 
v___x_2200_ = lean_obj_once(&l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f___closed__2, &l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f___closed__2_once, _init_l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f___closed__2);
v___x_2201_ = l_Lean_Compiler_LCNF_UnreachableBranches_functionSummariesExt;
v___x_2213_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_2198_, v_fid_2199_);
if (!lean_is_scalar(v___x_2213_))
{
lean_object* v_val_2214_; lean_object* v___x_2236_; lean_object* v___x_2237_; lean_object* v___x_2238_; uint8_t v___x_2239_; 
v_val_2214_ = lean_ctor_get(v___x_2213_, 0);
lean_inc(v_val_2214_);
lean_dec_ref_known(v___x_2213_, 1);
v___x_2236_ = l_Lean_PersistentEnvExtension_getModuleIREntries___redArg(v___x_2200_, v___x_2201_, v_env_2198_, v_val_2214_);
v___x_2237_ = lean_unsigned_to_nat(0u);
v___x_2238_ = lean_array_get_size(v___x_2236_);
v___x_2239_ = lean_nat_dec_lt(v___x_2237_, v___x_2238_);
if (v___x_2239_ == 0)
{
lean_dec_ref(v___x_2236_);
goto v___jp_2215_;
}
else
{
lean_object* v___x_2240_; lean_object* v___x_2241_; uint8_t v___x_2242_; 
v___x_2240_ = lean_unsigned_to_nat(1u);
v___x_2241_ = lean_nat_sub(v___x_2238_, v___x_2240_);
v___x_2242_ = lean_nat_dec_le(v___x_2237_, v___x_2241_);
if (v___x_2242_ == 0)
{
lean_dec(v___x_2241_);
lean_dec_ref(v___x_2236_);
goto v___jp_2215_;
}
else
{
lean_object* v___x_2243_; lean_object* v___x_2244_; lean_object* v___x_2245_; 
v___x_2243_ = lean_box(0);
lean_inc(v_fid_2199_);
v___x_2244_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2244_, 0, v_fid_2199_);
lean_ctor_set(v___x_2244_, 1, v___x_2243_);
v___x_2245_ = l_Array_binSearchAux___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__1___redArg(v___x_2236_, v___x_2244_, v___x_2237_, v___x_2241_);
lean_dec_ref_known(v___x_2244_, 2);
lean_dec_ref(v___x_2236_);
if (!lean_is_scalar(v___x_2245_))
{
lean_object* v_val_2246_; lean_object* v___x_2248_; uint8_t v_isShared_2249_; uint8_t v_isSharedCheck_2254_; 
lean_dec(v_val_2214_);
lean_dec(v_fid_2199_);
v_val_2246_ = lean_ctor_get(v___x_2245_, 0);
v_isSharedCheck_2254_ = !lean_is_exclusive(v___x_2245_);
if (v_isSharedCheck_2254_ == 0)
{
v___x_2248_ = v___x_2245_;
v_isShared_2249_ = v_isSharedCheck_2254_;
goto v_resetjp_2247_;
}
else
{
lean_inc(v_val_2246_);
lean_dec(v___x_2245_);
v___x_2248_ = lean_box(0);
v_isShared_2249_ = v_isSharedCheck_2254_;
goto v_resetjp_2247_;
}
v_resetjp_2247_:
{
lean_object* v_snd_2250_; lean_object* v___x_2252_; 
v_snd_2250_ = lean_ctor_get(v_val_2246_, 1);
lean_inc(v_snd_2250_);
lean_dec(v_val_2246_);
if (v_isShared_2249_ == 0)
{
lean_ctor_set(v___x_2248_, 0, v_snd_2250_);
v___x_2252_ = v___x_2248_;
goto v_reusejp_2251_;
}
else
{
lean_object* v_reuseFailAlloc_2253_; 
v_reuseFailAlloc_2253_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2253_, 0, v_snd_2250_);
v___x_2252_ = v_reuseFailAlloc_2253_;
goto v_reusejp_2251_;
}
v_reusejp_2251_:
{
return v___x_2252_;
}
}
}
else
{
goto v___jp_2215_;
}
}
}
v___jp_2215_:
{
uint8_t v___x_2216_; lean_object* v___x_2217_; lean_object* v___x_2218_; lean_object* v___x_2219_; uint8_t v___x_2220_; 
v___x_2216_ = 0;
v___x_2217_ = l_Lean_PersistentEnvExtension_getModuleEntries___redArg(v___x_2200_, v___x_2201_, v_env_2198_, v_val_2214_, v___x_2216_);
lean_dec(v_val_2214_);
v___x_2218_ = lean_unsigned_to_nat(0u);
v___x_2219_ = lean_array_get_size(v___x_2217_);
v___x_2220_ = lean_nat_dec_lt(v___x_2218_, v___x_2219_);
if (v___x_2220_ == 0)
{
lean_dec_ref(v___x_2217_);
goto v___jp_2202_;
}
else
{
lean_object* v___x_2221_; lean_object* v___x_2222_; uint8_t v___x_2223_; 
v___x_2221_ = lean_unsigned_to_nat(1u);
v___x_2222_ = lean_nat_sub(v___x_2219_, v___x_2221_);
v___x_2223_ = lean_nat_dec_le(v___x_2218_, v___x_2222_);
if (v___x_2223_ == 0)
{
lean_dec(v___x_2222_);
lean_dec_ref(v___x_2217_);
goto v___jp_2202_;
}
else
{
lean_object* v___x_2224_; lean_object* v___x_2225_; lean_object* v___x_2226_; 
v___x_2224_ = lean_box(0);
lean_inc(v_fid_2199_);
v___x_2225_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2225_, 0, v_fid_2199_);
lean_ctor_set(v___x_2225_, 1, v___x_2224_);
v___x_2226_ = l_Array_binSearchAux___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__1___redArg(v___x_2217_, v___x_2225_, v___x_2218_, v___x_2222_);
lean_dec_ref_known(v___x_2225_, 2);
lean_dec_ref(v___x_2217_);
if (!lean_is_scalar(v___x_2226_))
{
lean_object* v_val_2227_; lean_object* v___x_2229_; uint8_t v_isShared_2230_; uint8_t v_isSharedCheck_2235_; 
lean_dec(v_fid_2199_);
v_val_2227_ = lean_ctor_get(v___x_2226_, 0);
v_isSharedCheck_2235_ = !lean_is_exclusive(v___x_2226_);
if (v_isSharedCheck_2235_ == 0)
{
v___x_2229_ = v___x_2226_;
v_isShared_2230_ = v_isSharedCheck_2235_;
goto v_resetjp_2228_;
}
else
{
lean_inc(v_val_2227_);
lean_dec(v___x_2226_);
v___x_2229_ = lean_box(0);
v_isShared_2230_ = v_isSharedCheck_2235_;
goto v_resetjp_2228_;
}
v_resetjp_2228_:
{
lean_object* v_snd_2231_; lean_object* v___x_2233_; 
v_snd_2231_ = lean_ctor_get(v_val_2227_, 1);
lean_inc(v_snd_2231_);
lean_dec(v_val_2227_);
if (v_isShared_2230_ == 0)
{
lean_ctor_set(v___x_2229_, 0, v_snd_2231_);
v___x_2233_ = v___x_2229_;
goto v_reusejp_2232_;
}
else
{
lean_object* v_reuseFailAlloc_2234_; 
v_reuseFailAlloc_2234_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2234_, 0, v_snd_2231_);
v___x_2233_ = v_reuseFailAlloc_2234_;
goto v_reusejp_2232_;
}
v_reusejp_2232_:
{
return v___x_2233_;
}
}
}
else
{
goto v___jp_2202_;
}
}
}
}
}
else
{
goto v___jp_2202_;
}
v___jp_2202_:
{
lean_object* v_toEnvExtension_2203_; lean_object* v_asyncMode_2204_; lean_object* v___x_2205_; uint8_t v___x_2206_; lean_object* v___x_2207_; lean_object* v___x_2208_; lean_object* v_state_2209_; lean_object* v_snd_2210_; lean_object* v___x_2211_; lean_object* v___x_2212_; 
v_toEnvExtension_2203_ = lean_ctor_get(v___x_2201_, 0);
v_asyncMode_2204_ = lean_ctor_get(v_toEnvExtension_2203_, 2);
v___x_2205_ = lean_box(0);
v___x_2206_ = 0;
v___x_2207_ = lean_obj_once(&l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f___closed__3, &l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f___closed__3_once, _init_l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f___closed__3);
v___x_2208_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_2207_, v_toEnvExtension_2203_, v_env_2198_, v_asyncMode_2204_, v___x_2205_, v___x_2206_);
v_state_2209_ = lean_ctor_get(v___x_2208_, 1);
lean_inc(v_state_2209_);
lean_dec(v___x_2208_);
v_snd_2210_ = lean_ctor_get(v_state_2209_, 1);
lean_inc(v_snd_2210_);
lean_dec(v_state_2209_);
v___x_2211_ = lean_thunk_get_own(v_snd_2210_);
lean_dec(v_snd_2210_);
v___x_2212_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0___redArg(v___x_2211_, v_fid_2199_);
lean_dec(v_fid_2199_);
lean_dec(v___x_2211_);
return v___x_2212_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f___boxed(lean_object* v_env_2255_, lean_object* v_fid_2256_){
_start:
{
lean_object* v_res_2257_; 
v_res_2257_ = l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f(v_env_2255_, v_fid_2256_);
lean_dec_ref(v_env_2255_);
return v_res_2257_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0(lean_object* v_00_u03b2_2258_, lean_object* v_x_2259_, lean_object* v_x_2260_){
_start:
{
lean_object* v___x_2261_; 
v___x_2261_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0___redArg(v_x_2259_, v_x_2260_);
return v___x_2261_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0___boxed(lean_object* v_00_u03b2_2262_, lean_object* v_x_2263_, lean_object* v_x_2264_){
_start:
{
lean_object* v_res_2265_; 
v_res_2265_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0(v_00_u03b2_2262_, v_x_2263_, v_x_2264_);
lean_dec(v_x_2264_);
lean_dec_ref(v_x_2263_);
return v_res_2265_;
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__1(lean_object* v_as_2266_, lean_object* v_k_2267_, lean_object* v_x_2268_, lean_object* v_x_2269_, lean_object* v_x_2270_){
_start:
{
lean_object* v___x_2271_; 
v___x_2271_ = l_Array_binSearchAux___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__1___redArg(v_as_2266_, v_k_2267_, v_x_2268_, v_x_2269_);
return v___x_2271_;
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__1___boxed(lean_object* v_as_2272_, lean_object* v_k_2273_, lean_object* v_x_2274_, lean_object* v_x_2275_, lean_object* v_x_2276_){
_start:
{
lean_object* v_res_2277_; 
v_res_2277_ = l_Array_binSearchAux___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__1(v_as_2272_, v_k_2273_, v_x_2274_, v_x_2275_, v_x_2276_);
lean_dec_ref(v_k_2273_);
lean_dec_ref(v_as_2272_);
return v_res_2277_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0_spec__0(lean_object* v_00_u03b2_2278_, lean_object* v_x_2279_, size_t v_x_2280_, lean_object* v_x_2281_){
_start:
{
lean_object* v___x_2282_; 
v___x_2282_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0_spec__0___redArg(v_x_2279_, v_x_2280_, v_x_2281_);
return v___x_2282_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0_spec__0___boxed(lean_object* v_00_u03b2_2283_, lean_object* v_x_2284_, lean_object* v_x_2285_, lean_object* v_x_2286_){
_start:
{
size_t v_x_651__boxed_2287_; lean_object* v_res_2288_; 
v_x_651__boxed_2287_ = lean_unbox_usize(v_x_2285_);
lean_dec(v_x_2285_);
v_res_2288_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0_spec__0(v_00_u03b2_2283_, v_x_2284_, v_x_651__boxed_2287_, v_x_2286_);
lean_dec(v_x_2286_);
lean_dec_ref(v_x_2284_);
return v_res_2288_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_2289_, lean_object* v_keys_2290_, lean_object* v_vals_2291_, lean_object* v_heq_2292_, lean_object* v_i_2293_, lean_object* v_k_2294_){
_start:
{
lean_object* v___x_2295_; 
v___x_2295_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0_spec__0_spec__1___redArg(v_keys_2290_, v_vals_2291_, v_i_2293_, v_k_2294_);
return v___x_2295_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_2296_, lean_object* v_keys_2297_, lean_object* v_vals_2298_, lean_object* v_heq_2299_, lean_object* v_i_2300_, lean_object* v_k_2301_){
_start:
{
lean_object* v_res_2302_; 
v_res_2302_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0_spec__0_spec__1(v_00_u03b2_2296_, v_keys_2297_, v_vals_2298_, v_heq_2299_, v_i_2300_, v_k_2301_);
lean_dec(v_k_2301_);
lean_dec_ref(v_vals_2298_);
lean_dec_ref(v_keys_2297_);
return v_res_2302_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_UnreachableBranches_getAssignment___redArg___closed__0(void){
_start:
{
lean_object* v___x_2303_; 
v___x_2303_ = l_Std_HashMap_instInhabited___redArg();
return v___x_2303_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_getAssignment___redArg(lean_object* v_a_2304_, lean_object* v_a_2305_){
_start:
{
lean_object* v___x_2307_; lean_object* v___x_2308_; lean_object* v_assignments_2309_; lean_object* v_currFnIdx_2310_; lean_object* v___x_2311_; lean_object* v___x_2312_; 
v___x_2307_ = lean_obj_once(&l_Lean_Compiler_LCNF_UnreachableBranches_getAssignment___redArg___closed__0, &l_Lean_Compiler_LCNF_UnreachableBranches_getAssignment___redArg___closed__0_once, _init_l_Lean_Compiler_LCNF_UnreachableBranches_getAssignment___redArg___closed__0);
v___x_2308_ = lean_st_ref_get(v_a_2305_);
v_assignments_2309_ = lean_ctor_get(v___x_2308_, 0);
lean_inc_ref(v_assignments_2309_);
lean_dec(v___x_2308_);
v_currFnIdx_2310_ = lean_ctor_get(v_a_2304_, 1);
v___x_2311_ = lean_array_get(v___x_2307_, v_assignments_2309_, v_currFnIdx_2310_);
lean_dec_ref(v_assignments_2309_);
v___x_2312_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2312_, 0, v___x_2311_);
return v___x_2312_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_getAssignment___redArg___boxed(lean_object* v_a_2313_, lean_object* v_a_2314_, lean_object* v_a_2315_){
_start:
{
lean_object* v_res_2316_; 
v_res_2316_ = l_Lean_Compiler_LCNF_UnreachableBranches_getAssignment___redArg(v_a_2313_, v_a_2314_);
lean_dec(v_a_2314_);
lean_dec_ref(v_a_2313_);
return v_res_2316_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_getAssignment(lean_object* v_a_2317_, lean_object* v_a_2318_, lean_object* v_a_2319_, lean_object* v_a_2320_, lean_object* v_a_2321_, lean_object* v_a_2322_){
_start:
{
lean_object* v___x_2324_; 
v___x_2324_ = l_Lean_Compiler_LCNF_UnreachableBranches_getAssignment___redArg(v_a_2317_, v_a_2318_);
return v___x_2324_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_getAssignment___boxed(lean_object* v_a_2325_, lean_object* v_a_2326_, lean_object* v_a_2327_, lean_object* v_a_2328_, lean_object* v_a_2329_, lean_object* v_a_2330_, lean_object* v_a_2331_){
_start:
{
lean_object* v_res_2332_; 
v_res_2332_ = l_Lean_Compiler_LCNF_UnreachableBranches_getAssignment(v_a_2325_, v_a_2326_, v_a_2327_, v_a_2328_, v_a_2329_, v_a_2330_);
lean_dec(v_a_2330_);
lean_dec_ref(v_a_2329_);
lean_dec(v_a_2328_);
lean_dec_ref(v_a_2327_);
lean_dec(v_a_2326_);
lean_dec_ref(v_a_2325_);
return v_res_2332_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_getFunVal___redArg(lean_object* v_funIdx_2333_, lean_object* v_a_2334_){
_start:
{
lean_object* v___x_2336_; lean_object* v___x_2337_; lean_object* v_funVals_2338_; lean_object* v___x_2339_; lean_object* v___x_2340_; 
v___x_2336_ = lean_box(0);
v___x_2337_ = lean_st_ref_get(v_a_2334_);
v_funVals_2338_ = lean_ctor_get(v___x_2337_, 1);
lean_inc_ref(v_funVals_2338_);
lean_dec(v___x_2337_);
v___x_2339_ = lean_array_get(v___x_2336_, v_funVals_2338_, v_funIdx_2333_);
lean_dec_ref(v_funVals_2338_);
v___x_2340_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2340_, 0, v___x_2339_);
return v___x_2340_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_getFunVal___redArg___boxed(lean_object* v_funIdx_2341_, lean_object* v_a_2342_, lean_object* v_a_2343_){
_start:
{
lean_object* v_res_2344_; 
v_res_2344_ = l_Lean_Compiler_LCNF_UnreachableBranches_getFunVal___redArg(v_funIdx_2341_, v_a_2342_);
lean_dec(v_a_2342_);
lean_dec(v_funIdx_2341_);
return v_res_2344_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_getFunVal(lean_object* v_funIdx_2345_, lean_object* v_a_2346_, lean_object* v_a_2347_, lean_object* v_a_2348_, lean_object* v_a_2349_, lean_object* v_a_2350_, lean_object* v_a_2351_){
_start:
{
lean_object* v___x_2353_; 
v___x_2353_ = l_Lean_Compiler_LCNF_UnreachableBranches_getFunVal___redArg(v_funIdx_2345_, v_a_2347_);
return v___x_2353_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_getFunVal___boxed(lean_object* v_funIdx_2354_, lean_object* v_a_2355_, lean_object* v_a_2356_, lean_object* v_a_2357_, lean_object* v_a_2358_, lean_object* v_a_2359_, lean_object* v_a_2360_, lean_object* v_a_2361_){
_start:
{
lean_object* v_res_2362_; 
v_res_2362_ = l_Lean_Compiler_LCNF_UnreachableBranches_getFunVal(v_funIdx_2354_, v_a_2355_, v_a_2356_, v_a_2357_, v_a_2358_, v_a_2359_, v_a_2360_);
lean_dec(v_a_2360_);
lean_dec_ref(v_a_2359_);
lean_dec(v_a_2358_);
lean_dec_ref(v_a_2357_);
lean_dec(v_a_2356_);
lean_dec_ref(v_a_2355_);
lean_dec(v_funIdx_2354_);
return v_res_2362_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_findFunVal_x3f_spec__0(lean_object* v_declName_2363_, lean_object* v_as_2364_, lean_object* v_j_2365_){
_start:
{
lean_object* v___x_2366_; uint8_t v___x_2367_; 
v___x_2366_ = lean_array_get_size(v_as_2364_);
v___x_2367_ = lean_nat_dec_lt(v_j_2365_, v___x_2366_);
if (v___x_2367_ == 0)
{
lean_object* v___x_2368_; 
lean_dec(v_j_2365_);
v___x_2368_ = lean_box(0);
return v___x_2368_;
}
else
{
lean_object* v___x_2369_; lean_object* v_toSignature_2370_; lean_object* v_name_2371_; uint8_t v___x_2372_; 
v___x_2369_ = lean_array_fget_borrowed(v_as_2364_, v_j_2365_);
v_toSignature_2370_ = lean_ctor_get(v___x_2369_, 0);
v_name_2371_ = lean_ctor_get(v_toSignature_2370_, 0);
v___x_2372_ = lean_name_eq(v_name_2371_, v_declName_2363_);
if (v___x_2372_ == 0)
{
lean_object* v___x_2373_; lean_object* v___x_2374_; 
v___x_2373_ = lean_unsigned_to_nat(1u);
v___x_2374_ = lean_nat_add(v_j_2365_, v___x_2373_);
lean_dec(v_j_2365_);
v_j_2365_ = v___x_2374_;
goto _start;
}
else
{
lean_object* v___x_2376_; 
v___x_2376_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2376_, 0, v_j_2365_);
return v___x_2376_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_findFunVal_x3f_spec__0___boxed(lean_object* v_declName_2377_, lean_object* v_as_2378_, lean_object* v_j_2379_){
_start:
{
lean_object* v_res_2380_; 
v_res_2380_ = l_Array_findIdx_x3f_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_findFunVal_x3f_spec__0(v_declName_2377_, v_as_2378_, v_j_2379_);
lean_dec_ref(v_as_2378_);
lean_dec(v_declName_2377_);
return v_res_2380_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_findFunVal_x3f___redArg(lean_object* v_declName_2381_, lean_object* v_a_2382_, lean_object* v_a_2383_){
_start:
{
lean_object* v_decls_2385_; lean_object* v___x_2386_; lean_object* v___x_2387_; 
v_decls_2385_ = lean_ctor_get(v_a_2382_, 0);
v___x_2386_ = lean_unsigned_to_nat(0u);
v___x_2387_ = l_Array_findIdx_x3f_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_findFunVal_x3f_spec__0(v_declName_2381_, v_decls_2385_, v___x_2386_);
if (!lean_is_scalar(v___x_2387_))
{
lean_object* v_val_2390_; lean_object* v___x_2392_; uint8_t v_isShared_2393_; uint8_t v_isSharedCheck_2406_; 
v_val_2390_ = lean_ctor_get(v___x_2387_, 0);
v_isSharedCheck_2406_ = !lean_is_exclusive(v___x_2387_);
if (v_isSharedCheck_2406_ == 0)
{
v___x_2392_ = v___x_2387_;
v_isShared_2393_ = v_isSharedCheck_2406_;
goto v_resetjp_2391_;
}
else
{
lean_inc(v_val_2390_);
lean_dec(v___x_2387_);
v___x_2392_ = lean_box(0);
v_isShared_2393_ = v_isSharedCheck_2406_;
goto v_resetjp_2391_;
}
v_resetjp_2391_:
{
lean_object* v___x_2394_; lean_object* v_a_2395_; lean_object* v___x_2397_; uint8_t v_isShared_2398_; uint8_t v_isSharedCheck_2405_; 
v___x_2394_ = l_Lean_Compiler_LCNF_UnreachableBranches_getFunVal___redArg(v_val_2390_, v_a_2383_);
lean_dec(v_val_2390_);
v_a_2395_ = lean_ctor_get(v___x_2394_, 0);
v_isSharedCheck_2405_ = !lean_is_exclusive(v___x_2394_);
if (v_isSharedCheck_2405_ == 0)
{
v___x_2397_ = v___x_2394_;
v_isShared_2398_ = v_isSharedCheck_2405_;
goto v_resetjp_2396_;
}
else
{
lean_inc(v_a_2395_);
lean_dec(v___x_2394_);
v___x_2397_ = lean_box(0);
v_isShared_2398_ = v_isSharedCheck_2405_;
goto v_resetjp_2396_;
}
v_resetjp_2396_:
{
lean_object* v___x_2400_; 
if (v_isShared_2393_ == 0)
{
lean_ctor_set(v___x_2392_, 0, v_a_2395_);
v___x_2400_ = v___x_2392_;
goto v_reusejp_2399_;
}
else
{
lean_object* v_reuseFailAlloc_2404_; 
v_reuseFailAlloc_2404_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2404_, 0, v_a_2395_);
v___x_2400_ = v_reuseFailAlloc_2404_;
goto v_reusejp_2399_;
}
v_reusejp_2399_:
{
lean_object* v___x_2402_; 
if (v_isShared_2398_ == 0)
{
lean_ctor_set(v___x_2397_, 0, v___x_2400_);
v___x_2402_ = v___x_2397_;
goto v_reusejp_2401_;
}
else
{
lean_object* v_reuseFailAlloc_2403_; 
v_reuseFailAlloc_2403_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2403_, 0, v___x_2400_);
v___x_2402_ = v_reuseFailAlloc_2403_;
goto v_reusejp_2401_;
}
v_reusejp_2401_:
{
return v___x_2402_;
}
}
}
}
}
else
{
lean_object* v___x_2388_; lean_object* v___x_2389_; 
v___x_2388_ = lean_box(0);
v___x_2389_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2389_, 0, v___x_2388_);
return v___x_2389_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_findFunVal_x3f___redArg___boxed(lean_object* v_declName_2407_, lean_object* v_a_2408_, lean_object* v_a_2409_, lean_object* v_a_2410_){
_start:
{
lean_object* v_res_2411_; 
v_res_2411_ = l_Lean_Compiler_LCNF_UnreachableBranches_findFunVal_x3f___redArg(v_declName_2407_, v_a_2408_, v_a_2409_);
lean_dec(v_a_2409_);
lean_dec_ref(v_a_2408_);
lean_dec(v_declName_2407_);
return v_res_2411_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_findFunVal_x3f(lean_object* v_declName_2412_, lean_object* v_a_2413_, lean_object* v_a_2414_, lean_object* v_a_2415_, lean_object* v_a_2416_, lean_object* v_a_2417_, lean_object* v_a_2418_){
_start:
{
lean_object* v___x_2420_; 
v___x_2420_ = l_Lean_Compiler_LCNF_UnreachableBranches_findFunVal_x3f___redArg(v_declName_2412_, v_a_2413_, v_a_2414_);
return v___x_2420_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_findFunVal_x3f___boxed(lean_object* v_declName_2421_, lean_object* v_a_2422_, lean_object* v_a_2423_, lean_object* v_a_2424_, lean_object* v_a_2425_, lean_object* v_a_2426_, lean_object* v_a_2427_, lean_object* v_a_2428_){
_start:
{
lean_object* v_res_2429_; 
v_res_2429_ = l_Lean_Compiler_LCNF_UnreachableBranches_findFunVal_x3f(v_declName_2421_, v_a_2422_, v_a_2423_, v_a_2424_, v_a_2425_, v_a_2426_, v_a_2427_);
lean_dec(v_a_2427_);
lean_dec_ref(v_a_2426_);
lean_dec(v_a_2425_);
lean_dec_ref(v_a_2424_);
lean_dec(v_a_2423_);
lean_dec_ref(v_a_2422_);
lean_dec(v_declName_2421_);
return v_res_2429_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_modifyAssignment___redArg(lean_object* v_f_2430_, lean_object* v_a_2431_, lean_object* v_a_2432_){
_start:
{
lean_object* v_currFnIdx_2434_; lean_object* v___x_2435_; lean_object* v_assignments_2436_; lean_object* v_funVals_2437_; lean_object* v___x_2439_; uint8_t v_isShared_2440_; uint8_t v_isSharedCheck_2456_; 
v_currFnIdx_2434_ = lean_ctor_get(v_a_2431_, 1);
v___x_2435_ = lean_st_ref_take(v_a_2432_);
v_assignments_2436_ = lean_ctor_get(v___x_2435_, 0);
v_funVals_2437_ = lean_ctor_get(v___x_2435_, 1);
v_isSharedCheck_2456_ = !lean_is_exclusive(v___x_2435_);
if (v_isSharedCheck_2456_ == 0)
{
v___x_2439_ = v___x_2435_;
v_isShared_2440_ = v_isSharedCheck_2456_;
goto v_resetjp_2438_;
}
else
{
lean_inc(v_funVals_2437_);
lean_inc(v_assignments_2436_);
lean_dec(v___x_2435_);
v___x_2439_ = lean_box(0);
v_isShared_2440_ = v_isSharedCheck_2456_;
goto v_resetjp_2438_;
}
v_resetjp_2438_:
{
lean_object* v___x_2441_; lean_object* v___y_2443_; lean_object* v___x_2449_; uint8_t v___x_2450_; 
v___x_2441_ = lean_box(0);
v___x_2449_ = lean_array_get_size(v_assignments_2436_);
v___x_2450_ = lean_nat_dec_lt(v_currFnIdx_2434_, v___x_2449_);
if (v___x_2450_ == 0)
{
lean_dec_ref(v_f_2430_);
v___y_2443_ = v_assignments_2436_;
goto v___jp_2442_;
}
else
{
lean_object* v_xs_2451_; lean_object* v_v_2452_; lean_object* v_xs_x27_2453_; lean_object* v___x_2454_; lean_object* v___x_2455_; 
v_xs_2451_ = lean_ensure_exclusive_array(v_assignments_2436_);
v_v_2452_ = lean_array_fget_borrowed(v_xs_2451_, v_currFnIdx_2434_);
v_xs_x27_2453_ = lean_array_fset_exclusive_no_dec(v_xs_2451_, v_currFnIdx_2434_, v___x_2441_);
v___x_2454_ = lean_apply_1(v_f_2430_, v_v_2452_);
v___x_2455_ = lean_array_fset(v_xs_x27_2453_, v_currFnIdx_2434_, v___x_2454_);
v___y_2443_ = v___x_2455_;
goto v___jp_2442_;
}
v___jp_2442_:
{
lean_object* v___x_2445_; 
if (v_isShared_2440_ == 0)
{
lean_ctor_set(v___x_2439_, 0, v___y_2443_);
v___x_2445_ = v___x_2439_;
goto v_reusejp_2444_;
}
else
{
lean_object* v_reuseFailAlloc_2448_; 
v_reuseFailAlloc_2448_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2448_, 0, v___y_2443_);
lean_ctor_set(v_reuseFailAlloc_2448_, 1, v_funVals_2437_);
v___x_2445_ = v_reuseFailAlloc_2448_;
goto v_reusejp_2444_;
}
v_reusejp_2444_:
{
lean_object* v___x_2446_; lean_object* v___x_2447_; 
v___x_2446_ = lean_st_ref_put(v_a_2432_, v___x_2445_);
v___x_2447_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2447_, 0, v___x_2441_);
return v___x_2447_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_modifyAssignment___redArg___boxed(lean_object* v_f_2457_, lean_object* v_a_2458_, lean_object* v_a_2459_, lean_object* v_a_2460_){
_start:
{
lean_object* v_res_2461_; 
v_res_2461_ = l_Lean_Compiler_LCNF_UnreachableBranches_modifyAssignment___redArg(v_f_2457_, v_a_2458_, v_a_2459_);
lean_dec(v_a_2459_);
lean_dec_ref(v_a_2458_);
return v_res_2461_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_modifyAssignment(lean_object* v_f_2462_, lean_object* v_a_2463_, lean_object* v_a_2464_, lean_object* v_a_2465_, lean_object* v_a_2466_, lean_object* v_a_2467_, lean_object* v_a_2468_){
_start:
{
lean_object* v___x_2470_; 
v___x_2470_ = l_Lean_Compiler_LCNF_UnreachableBranches_modifyAssignment___redArg(v_f_2462_, v_a_2463_, v_a_2464_);
return v___x_2470_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_modifyAssignment___boxed(lean_object* v_f_2471_, lean_object* v_a_2472_, lean_object* v_a_2473_, lean_object* v_a_2474_, lean_object* v_a_2475_, lean_object* v_a_2476_, lean_object* v_a_2477_, lean_object* v_a_2478_){
_start:
{
lean_object* v_res_2479_; 
v_res_2479_ = l_Lean_Compiler_LCNF_UnreachableBranches_modifyAssignment(v_f_2471_, v_a_2472_, v_a_2473_, v_a_2474_, v_a_2475_, v_a_2476_, v_a_2477_);
lean_dec(v_a_2477_);
lean_dec_ref(v_a_2476_);
lean_dec(v_a_2475_);
lean_dec_ref(v_a_2474_);
lean_dec(v_a_2473_);
lean_dec_ref(v_a_2472_);
return v_res_2479_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0_spec__0___redArg(lean_object* v_a_2480_, lean_object* v_fallback_2481_, lean_object* v_x_2482_){
_start:
{
if (!lean_is_scalar(v_x_2482_))
{
lean_object* v_key_2483_; lean_object* v_value_2484_; lean_object* v_tail_2485_; uint8_t v___x_2486_; 
v_key_2483_ = lean_ctor_get(v_x_2482_, 0);
v_value_2484_ = lean_ctor_get(v_x_2482_, 1);
v_tail_2485_ = lean_ctor_get(v_x_2482_, 2);
v___x_2486_ = l_Lean_instBEqFVarId_beq(v_key_2483_, v_a_2480_);
if (v___x_2486_ == 0)
{
v_x_2482_ = v_tail_2485_;
goto _start;
}
else
{
lean_inc(v_value_2484_);
return v_value_2484_;
}
}
else
{
lean_inc(v_fallback_2481_);
return v_fallback_2481_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0_spec__0___redArg___boxed(lean_object* v_a_2488_, lean_object* v_fallback_2489_, lean_object* v_x_2490_){
_start:
{
lean_object* v_res_2491_; 
v_res_2491_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0_spec__0___redArg(v_a_2488_, v_fallback_2489_, v_x_2490_);
lean_dec(v_x_2490_);
lean_dec(v_fallback_2489_);
lean_dec(v_a_2488_);
return v_res_2491_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0___redArg(lean_object* v_m_2492_, lean_object* v_a_2493_, lean_object* v_fallback_2494_){
_start:
{
lean_object* v_buckets_2495_; lean_object* v___x_2496_; uint64_t v___x_2497_; uint64_t v___x_2498_; uint64_t v___x_2499_; uint64_t v_fold_2500_; uint64_t v___x_2501_; uint64_t v___x_2502_; uint64_t v___x_2503_; size_t v___x_2504_; size_t v___x_2505_; size_t v___x_2506_; size_t v___x_2507_; size_t v___x_2508_; lean_object* v___x_2509_; lean_object* v___x_2510_; 
v_buckets_2495_ = lean_ctor_get(v_m_2492_, 1);
v___x_2496_ = lean_array_get_size(v_buckets_2495_);
v___x_2497_ = l_Lean_instHashableFVarId_hash(v_a_2493_);
v___x_2498_ = 32ULL;
v___x_2499_ = lean_uint64_shift_right(v___x_2497_, v___x_2498_);
v_fold_2500_ = lean_uint64_xor(v___x_2497_, v___x_2499_);
v___x_2501_ = 16ULL;
v___x_2502_ = lean_uint64_shift_right(v_fold_2500_, v___x_2501_);
v___x_2503_ = lean_uint64_xor(v_fold_2500_, v___x_2502_);
v___x_2504_ = lean_uint64_to_usize(v___x_2503_);
v___x_2505_ = lean_usize_of_nat(v___x_2496_);
v___x_2506_ = ((size_t)1ULL);
v___x_2507_ = lean_usize_sub(v___x_2505_, v___x_2506_);
v___x_2508_ = lean_usize_land(v___x_2504_, v___x_2507_);
v___x_2509_ = lean_array_uget_borrowed(v_buckets_2495_, v___x_2508_);
v___x_2510_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0_spec__0___redArg(v_a_2493_, v_fallback_2494_, v___x_2509_);
return v___x_2510_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0___redArg___boxed(lean_object* v_m_2511_, lean_object* v_a_2512_, lean_object* v_fallback_2513_){
_start:
{
lean_object* v_res_2514_; 
v_res_2514_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0___redArg(v_m_2511_, v_a_2512_, v_fallback_2513_);
lean_dec(v_fallback_2513_);
lean_dec(v_a_2512_);
lean_dec_ref(v_m_2511_);
return v_res_2514_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_findVarValue___redArg(lean_object* v_var_2515_, lean_object* v_a_2516_, lean_object* v_a_2517_){
_start:
{
lean_object* v___x_2519_; lean_object* v_a_2520_; lean_object* v___x_2522_; uint8_t v_isShared_2523_; uint8_t v_isSharedCheck_2529_; 
v___x_2519_ = l_Lean_Compiler_LCNF_UnreachableBranches_getAssignment___redArg(v_a_2516_, v_a_2517_);
v_a_2520_ = lean_ctor_get(v___x_2519_, 0);
v_isSharedCheck_2529_ = !lean_is_exclusive(v___x_2519_);
if (v_isSharedCheck_2529_ == 0)
{
v___x_2522_ = v___x_2519_;
v_isShared_2523_ = v_isSharedCheck_2529_;
goto v_resetjp_2521_;
}
else
{
lean_inc(v_a_2520_);
lean_dec(v___x_2519_);
v___x_2522_ = lean_box(0);
v_isShared_2523_ = v_isSharedCheck_2529_;
goto v_resetjp_2521_;
}
v_resetjp_2521_:
{
lean_object* v___x_2524_; lean_object* v___x_2525_; lean_object* v___x_2527_; 
v___x_2524_ = lean_box(0);
v___x_2525_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0___redArg(v_a_2520_, v_var_2515_, v___x_2524_);
lean_dec(v_a_2520_);
if (v_isShared_2523_ == 0)
{
lean_ctor_set(v___x_2522_, 0, v___x_2525_);
v___x_2527_ = v___x_2522_;
goto v_reusejp_2526_;
}
else
{
lean_object* v_reuseFailAlloc_2528_; 
v_reuseFailAlloc_2528_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2528_, 0, v___x_2525_);
v___x_2527_ = v_reuseFailAlloc_2528_;
goto v_reusejp_2526_;
}
v_reusejp_2526_:
{
return v___x_2527_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_findVarValue___redArg___boxed(lean_object* v_var_2530_, lean_object* v_a_2531_, lean_object* v_a_2532_, lean_object* v_a_2533_){
_start:
{
lean_object* v_res_2534_; 
v_res_2534_ = l_Lean_Compiler_LCNF_UnreachableBranches_findVarValue___redArg(v_var_2530_, v_a_2531_, v_a_2532_);
lean_dec(v_a_2532_);
lean_dec_ref(v_a_2531_);
lean_dec(v_var_2530_);
return v_res_2534_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_findVarValue(lean_object* v_var_2535_, lean_object* v_a_2536_, lean_object* v_a_2537_, lean_object* v_a_2538_, lean_object* v_a_2539_, lean_object* v_a_2540_, lean_object* v_a_2541_){
_start:
{
lean_object* v___x_2543_; 
v___x_2543_ = l_Lean_Compiler_LCNF_UnreachableBranches_findVarValue___redArg(v_var_2535_, v_a_2536_, v_a_2537_);
return v___x_2543_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_findVarValue___boxed(lean_object* v_var_2544_, lean_object* v_a_2545_, lean_object* v_a_2546_, lean_object* v_a_2547_, lean_object* v_a_2548_, lean_object* v_a_2549_, lean_object* v_a_2550_, lean_object* v_a_2551_){
_start:
{
lean_object* v_res_2552_; 
v_res_2552_ = l_Lean_Compiler_LCNF_UnreachableBranches_findVarValue(v_var_2544_, v_a_2545_, v_a_2546_, v_a_2547_, v_a_2548_, v_a_2549_, v_a_2550_);
lean_dec(v_a_2550_);
lean_dec_ref(v_a_2549_);
lean_dec(v_a_2548_);
lean_dec_ref(v_a_2547_);
lean_dec(v_a_2546_);
lean_dec_ref(v_a_2545_);
lean_dec(v_var_2544_);
return v_res_2552_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0(lean_object* v_00_u03b2_2553_, lean_object* v_m_2554_, lean_object* v_a_2555_, lean_object* v_fallback_2556_){
_start:
{
lean_object* v___x_2557_; 
v___x_2557_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0___redArg(v_m_2554_, v_a_2555_, v_fallback_2556_);
return v___x_2557_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0___boxed(lean_object* v_00_u03b2_2558_, lean_object* v_m_2559_, lean_object* v_a_2560_, lean_object* v_fallback_2561_){
_start:
{
lean_object* v_res_2562_; 
v_res_2562_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0(v_00_u03b2_2558_, v_m_2559_, v_a_2560_, v_fallback_2561_);
lean_dec(v_fallback_2561_);
lean_dec(v_a_2560_);
lean_dec_ref(v_m_2559_);
return v_res_2562_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0_spec__0(lean_object* v_00_u03b2_2563_, lean_object* v_a_2564_, lean_object* v_fallback_2565_, lean_object* v_x_2566_){
_start:
{
lean_object* v___x_2567_; 
v___x_2567_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0_spec__0___redArg(v_a_2564_, v_fallback_2565_, v_x_2566_);
return v___x_2567_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0_spec__0___boxed(lean_object* v_00_u03b2_2568_, lean_object* v_a_2569_, lean_object* v_fallback_2570_, lean_object* v_x_2571_){
_start:
{
lean_object* v_res_2572_; 
v_res_2572_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0_spec__0(v_00_u03b2_2568_, v_a_2569_, v_fallback_2570_, v_x_2571_);
lean_dec(v_x_2571_);
lean_dec(v_fallback_2570_);
lean_dec(v_a_2569_);
return v_res_2572_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_findArgValue___redArg(lean_object* v_arg_2573_, lean_object* v_a_2574_, lean_object* v_a_2575_){
_start:
{
if (lean_obj_tag(v_arg_2573_) == 1)
{
lean_object* v_fvarId_2577_; lean_object* v___x_2578_; 
v_fvarId_2577_ = lean_ctor_get(v_arg_2573_, 0);
v___x_2578_ = l_Lean_Compiler_LCNF_UnreachableBranches_findVarValue___redArg(v_fvarId_2577_, v_a_2574_, v_a_2575_);
return v___x_2578_;
}
else
{
lean_object* v___x_2579_; lean_object* v___x_2580_; 
v___x_2579_ = lean_box(1);
v___x_2580_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2580_, 0, v___x_2579_);
return v___x_2580_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_findArgValue___redArg___boxed(lean_object* v_arg_2581_, lean_object* v_a_2582_, lean_object* v_a_2583_, lean_object* v_a_2584_){
_start:
{
lean_object* v_res_2585_; 
v_res_2585_ = l_Lean_Compiler_LCNF_UnreachableBranches_findArgValue___redArg(v_arg_2581_, v_a_2582_, v_a_2583_);
lean_dec(v_a_2583_);
lean_dec_ref(v_a_2582_);
lean_dec(v_arg_2581_);
return v_res_2585_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_findArgValue(lean_object* v_arg_2586_, lean_object* v_a_2587_, lean_object* v_a_2588_, lean_object* v_a_2589_, lean_object* v_a_2590_, lean_object* v_a_2591_, lean_object* v_a_2592_){
_start:
{
lean_object* v___x_2594_; 
v___x_2594_ = l_Lean_Compiler_LCNF_UnreachableBranches_findArgValue___redArg(v_arg_2586_, v_a_2587_, v_a_2588_);
return v___x_2594_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_findArgValue___boxed(lean_object* v_arg_2595_, lean_object* v_a_2596_, lean_object* v_a_2597_, lean_object* v_a_2598_, lean_object* v_a_2599_, lean_object* v_a_2600_, lean_object* v_a_2601_, lean_object* v_a_2602_){
_start:
{
lean_object* v_res_2603_; 
v_res_2603_ = l_Lean_Compiler_LCNF_UnreachableBranches_findArgValue(v_arg_2595_, v_a_2596_, v_a_2597_, v_a_2598_, v_a_2599_, v_a_2600_, v_a_2601_);
lean_dec(v_a_2601_);
lean_dec_ref(v_a_2600_);
lean_dec(v_a_2599_);
lean_dec_ref(v_a_2598_);
lean_dec(v_a_2597_);
lean_dec_ref(v_a_2596_);
lean_dec(v_arg_2595_);
return v_res_2603_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__2___redArg(lean_object* v_a_2604_, lean_object* v_b_2605_, lean_object* v_x_2606_){
_start:
{
if (!lean_is_scalar(v_x_2606_))
{
lean_object* v_key_2607_; lean_object* v_value_2608_; lean_object* v_tail_2609_; lean_object* v___x_2611_; uint8_t v_isShared_2612_; uint8_t v_isSharedCheck_2621_; 
v_key_2607_ = lean_ctor_get(v_x_2606_, 0);
v_value_2608_ = lean_ctor_get(v_x_2606_, 1);
v_tail_2609_ = lean_ctor_get(v_x_2606_, 2);
v_isSharedCheck_2621_ = !lean_is_exclusive(v_x_2606_);
if (v_isSharedCheck_2621_ == 0)
{
v___x_2611_ = v_x_2606_;
v_isShared_2612_ = v_isSharedCheck_2621_;
goto v_resetjp_2610_;
}
else
{
lean_inc(v_tail_2609_);
lean_inc(v_value_2608_);
lean_inc(v_key_2607_);
lean_dec(v_x_2606_);
v___x_2611_ = lean_box(0);
v_isShared_2612_ = v_isSharedCheck_2621_;
goto v_resetjp_2610_;
}
v_resetjp_2610_:
{
uint8_t v___x_2613_; 
v___x_2613_ = l_Lean_instBEqFVarId_beq(v_key_2607_, v_a_2604_);
if (v___x_2613_ == 0)
{
lean_object* v___x_2614_; lean_object* v___x_2616_; 
v___x_2614_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__2___redArg(v_a_2604_, v_b_2605_, v_tail_2609_);
if (v_isShared_2612_ == 0)
{
lean_ctor_set(v___x_2611_, 2, v___x_2614_);
v___x_2616_ = v___x_2611_;
goto v_reusejp_2615_;
}
else
{
lean_object* v_reuseFailAlloc_2617_; 
v_reuseFailAlloc_2617_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2617_, 0, v_key_2607_);
lean_ctor_set(v_reuseFailAlloc_2617_, 1, v_value_2608_);
lean_ctor_set(v_reuseFailAlloc_2617_, 2, v___x_2614_);
v___x_2616_ = v_reuseFailAlloc_2617_;
goto v_reusejp_2615_;
}
v_reusejp_2615_:
{
return v___x_2616_;
}
}
else
{
lean_object* v___x_2619_; 
lean_dec(v_value_2608_);
lean_dec(v_key_2607_);
if (v_isShared_2612_ == 0)
{
lean_ctor_set(v___x_2611_, 1, v_b_2605_);
lean_ctor_set(v___x_2611_, 0, v_a_2604_);
v___x_2619_ = v___x_2611_;
goto v_reusejp_2618_;
}
else
{
lean_object* v_reuseFailAlloc_2620_; 
v_reuseFailAlloc_2620_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2620_, 0, v_a_2604_);
lean_ctor_set(v_reuseFailAlloc_2620_, 1, v_b_2605_);
lean_ctor_set(v_reuseFailAlloc_2620_, 2, v_tail_2609_);
v___x_2619_ = v_reuseFailAlloc_2620_;
goto v_reusejp_2618_;
}
v_reusejp_2618_:
{
return v___x_2619_;
}
}
}
}
else
{
lean_dec(v_b_2605_);
lean_dec(v_a_2604_);
return v_x_2606_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__1_spec__2_spec__3___redArg(lean_object* v_x_2622_, lean_object* v_x_2623_){
_start:
{
if (!lean_is_scalar(v_x_2623_))
{
lean_object* v_key_2624_; lean_object* v_value_2625_; lean_object* v_tail_2626_; lean_object* v___x_2628_; uint8_t v_isShared_2629_; uint8_t v_isSharedCheck_2649_; 
v_key_2624_ = lean_ctor_get(v_x_2623_, 0);
v_value_2625_ = lean_ctor_get(v_x_2623_, 1);
v_tail_2626_ = lean_ctor_get(v_x_2623_, 2);
v_isSharedCheck_2649_ = !lean_is_exclusive(v_x_2623_);
if (v_isSharedCheck_2649_ == 0)
{
v___x_2628_ = v_x_2623_;
v_isShared_2629_ = v_isSharedCheck_2649_;
goto v_resetjp_2627_;
}
else
{
lean_inc(v_tail_2626_);
lean_inc(v_value_2625_);
lean_inc(v_key_2624_);
lean_dec(v_x_2623_);
v___x_2628_ = lean_box(0);
v_isShared_2629_ = v_isSharedCheck_2649_;
goto v_resetjp_2627_;
}
v_resetjp_2627_:
{
lean_object* v___x_2630_; uint64_t v___x_2631_; uint64_t v___x_2632_; uint64_t v___x_2633_; uint64_t v_fold_2634_; uint64_t v___x_2635_; uint64_t v___x_2636_; uint64_t v___x_2637_; size_t v___x_2638_; size_t v___x_2639_; size_t v___x_2640_; size_t v___x_2641_; size_t v___x_2642_; lean_object* v___x_2643_; lean_object* v___x_2645_; 
v___x_2630_ = lean_array_get_size(v_x_2622_);
v___x_2631_ = l_Lean_instHashableFVarId_hash(v_key_2624_);
v___x_2632_ = 32ULL;
v___x_2633_ = lean_uint64_shift_right(v___x_2631_, v___x_2632_);
v_fold_2634_ = lean_uint64_xor(v___x_2631_, v___x_2633_);
v___x_2635_ = 16ULL;
v___x_2636_ = lean_uint64_shift_right(v_fold_2634_, v___x_2635_);
v___x_2637_ = lean_uint64_xor(v_fold_2634_, v___x_2636_);
v___x_2638_ = lean_uint64_to_usize(v___x_2637_);
v___x_2639_ = lean_usize_of_nat(v___x_2630_);
v___x_2640_ = ((size_t)1ULL);
v___x_2641_ = lean_usize_sub(v___x_2639_, v___x_2640_);
v___x_2642_ = lean_usize_land(v___x_2638_, v___x_2641_);
v___x_2643_ = lean_array_uget_borrowed(v_x_2622_, v___x_2642_);
lean_inc(v___x_2643_);
if (v_isShared_2629_ == 0)
{
lean_ctor_set(v___x_2628_, 2, v___x_2643_);
v___x_2645_ = v___x_2628_;
goto v_reusejp_2644_;
}
else
{
lean_object* v_reuseFailAlloc_2648_; 
v_reuseFailAlloc_2648_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2648_, 0, v_key_2624_);
lean_ctor_set(v_reuseFailAlloc_2648_, 1, v_value_2625_);
lean_ctor_set(v_reuseFailAlloc_2648_, 2, v___x_2643_);
v___x_2645_ = v_reuseFailAlloc_2648_;
goto v_reusejp_2644_;
}
v_reusejp_2644_:
{
lean_object* v___x_2646_; 
v___x_2646_ = lean_array_uset(v_x_2622_, v___x_2642_, v___x_2645_);
v_x_2622_ = v___x_2646_;
v_x_2623_ = v_tail_2626_;
goto _start;
}
}
}
else
{
return v_x_2622_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__1_spec__2___redArg(lean_object* v_i_2650_, lean_object* v_source_2651_, lean_object* v_target_2652_){
_start:
{
lean_object* v___x_2653_; uint8_t v___x_2654_; 
v___x_2653_ = lean_array_get_size(v_source_2651_);
v___x_2654_ = lean_nat_dec_lt(v_i_2650_, v___x_2653_);
if (v___x_2654_ == 0)
{
lean_dec_ref(v_source_2651_);
lean_dec(v_i_2650_);
return v_target_2652_;
}
else
{
lean_object* v_xs_2655_; lean_object* v_es_2656_; lean_object* v___x_2657_; lean_object* v_source_2658_; lean_object* v_target_2659_; lean_object* v___x_2660_; lean_object* v___x_2661_; 
v_xs_2655_ = lean_ensure_exclusive_array(v_source_2651_);
v_es_2656_ = lean_array_fget_borrowed(v_xs_2655_, v_i_2650_);
v___x_2657_ = lean_box(0);
v_source_2658_ = lean_array_fset_exclusive_no_dec(v_xs_2655_, v_i_2650_, v___x_2657_);
v_target_2659_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__1_spec__2_spec__3___redArg(v_target_2652_, v_es_2656_);
v___x_2660_ = lean_unsigned_to_nat(1u);
v___x_2661_ = lean_nat_add(v_i_2650_, v___x_2660_);
lean_dec(v_i_2650_);
v_i_2650_ = v___x_2661_;
v_source_2651_ = v_source_2658_;
v_target_2652_ = v_target_2659_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__1___redArg(lean_object* v_data_2663_){
_start:
{
lean_object* v___x_2664_; lean_object* v___x_2665_; lean_object* v_nbuckets_2666_; lean_object* v___x_2667_; lean_object* v___x_2668_; lean_object* v___x_2669_; lean_object* v___x_2670_; lean_object* v___x_2671_; 
v___x_2664_ = lean_array_get_size(v_data_2663_);
v___x_2665_ = lean_unsigned_to_nat(2u);
v_nbuckets_2666_ = lean_nat_mul(v___x_2664_, v___x_2665_);
v___x_2667_ = lean_unsigned_to_nat(0u);
v___x_2668_ = lean_box(0);
v___x_2669_ = lean_mk_array(v_nbuckets_2666_, v___x_2668_);
v___x_2670_ = lean_array_propagate_mark(v_data_2663_, v___x_2669_);
v___x_2671_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__1_spec__2___redArg(v___x_2667_, v_data_2663_, v___x_2670_);
return v___x_2671_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__0___redArg(lean_object* v_a_2672_, lean_object* v_x_2673_){
_start:
{
if (!lean_is_scalar(v_x_2673_))
{
lean_object* v_key_2675_; lean_object* v_tail_2676_; uint8_t v___x_2677_; 
v_key_2675_ = lean_ctor_get(v_x_2673_, 0);
v_tail_2676_ = lean_ctor_get(v_x_2673_, 2);
v___x_2677_ = l_Lean_instBEqFVarId_beq(v_key_2675_, v_a_2672_);
if (v___x_2677_ == 0)
{
v_x_2673_ = v_tail_2676_;
goto _start;
}
else
{
return v___x_2677_;
}
}
else
{
uint8_t v___x_2674_; 
v___x_2674_ = 0;
return v___x_2674_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__0___redArg___boxed(lean_object* v_a_2679_, lean_object* v_x_2680_){
_start:
{
uint8_t v_res_2681_; lean_object* v_r_2682_; 
v_res_2681_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__0___redArg(v_a_2679_, v_x_2680_);
lean_dec(v_x_2680_);
lean_dec(v_a_2679_);
v_r_2682_ = lean_box(v_res_2681_);
return v_r_2682_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0___redArg(lean_object* v_m_2683_, lean_object* v_a_2684_, lean_object* v_b_2685_){
_start:
{
lean_object* v_size_2686_; lean_object* v_buckets_2687_; lean_object* v___x_2689_; uint8_t v_isShared_2690_; uint8_t v_isSharedCheck_2730_; 
v_size_2686_ = lean_ctor_get(v_m_2683_, 0);
v_buckets_2687_ = lean_ctor_get(v_m_2683_, 1);
v_isSharedCheck_2730_ = !lean_is_exclusive(v_m_2683_);
if (v_isSharedCheck_2730_ == 0)
{
v___x_2689_ = v_m_2683_;
v_isShared_2690_ = v_isSharedCheck_2730_;
goto v_resetjp_2688_;
}
else
{
lean_inc(v_buckets_2687_);
lean_inc(v_size_2686_);
lean_dec(v_m_2683_);
v___x_2689_ = lean_box(0);
v_isShared_2690_ = v_isSharedCheck_2730_;
goto v_resetjp_2688_;
}
v_resetjp_2688_:
{
lean_object* v___x_2691_; uint64_t v___x_2692_; uint64_t v___x_2693_; uint64_t v___x_2694_; uint64_t v_fold_2695_; uint64_t v___x_2696_; uint64_t v___x_2697_; uint64_t v___x_2698_; size_t v___x_2699_; size_t v___x_2700_; size_t v___x_2701_; size_t v___x_2702_; size_t v___x_2703_; lean_object* v_bkt_2704_; uint8_t v___x_2705_; 
v___x_2691_ = lean_array_get_size(v_buckets_2687_);
v___x_2692_ = l_Lean_instHashableFVarId_hash(v_a_2684_);
v___x_2693_ = 32ULL;
v___x_2694_ = lean_uint64_shift_right(v___x_2692_, v___x_2693_);
v_fold_2695_ = lean_uint64_xor(v___x_2692_, v___x_2694_);
v___x_2696_ = 16ULL;
v___x_2697_ = lean_uint64_shift_right(v_fold_2695_, v___x_2696_);
v___x_2698_ = lean_uint64_xor(v_fold_2695_, v___x_2697_);
v___x_2699_ = lean_uint64_to_usize(v___x_2698_);
v___x_2700_ = lean_usize_of_nat(v___x_2691_);
v___x_2701_ = ((size_t)1ULL);
v___x_2702_ = lean_usize_sub(v___x_2700_, v___x_2701_);
v___x_2703_ = lean_usize_land(v___x_2699_, v___x_2702_);
v_bkt_2704_ = lean_array_uget_borrowed(v_buckets_2687_, v___x_2703_);
v___x_2705_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__0___redArg(v_a_2684_, v_bkt_2704_);
if (v___x_2705_ == 0)
{
lean_object* v___x_2706_; lean_object* v_size_x27_2707_; lean_object* v___x_2708_; lean_object* v_buckets_x27_2709_; lean_object* v___x_2710_; lean_object* v___x_2711_; lean_object* v___x_2712_; lean_object* v___x_2713_; lean_object* v___x_2714_; uint8_t v___x_2715_; 
v___x_2706_ = lean_unsigned_to_nat(1u);
v_size_x27_2707_ = lean_nat_add(v_size_2686_, v___x_2706_);
lean_dec(v_size_2686_);
lean_inc(v_bkt_2704_);
v___x_2708_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2708_, 0, v_a_2684_);
lean_ctor_set(v___x_2708_, 1, v_b_2685_);
lean_ctor_set(v___x_2708_, 2, v_bkt_2704_);
v_buckets_x27_2709_ = lean_array_uset(v_buckets_2687_, v___x_2703_, v___x_2708_);
v___x_2710_ = lean_unsigned_to_nat(4u);
v___x_2711_ = lean_nat_mul(v_size_x27_2707_, v___x_2710_);
v___x_2712_ = lean_unsigned_to_nat(3u);
v___x_2713_ = lean_nat_div(v___x_2711_, v___x_2712_);
lean_dec(v___x_2711_);
v___x_2714_ = lean_array_get_size(v_buckets_x27_2709_);
v___x_2715_ = lean_nat_dec_le(v___x_2713_, v___x_2714_);
lean_dec(v___x_2713_);
if (v___x_2715_ == 0)
{
lean_object* v_val_2716_; lean_object* v___x_2718_; 
v_val_2716_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__1___redArg(v_buckets_x27_2709_);
if (v_isShared_2690_ == 0)
{
lean_ctor_set(v___x_2689_, 1, v_val_2716_);
lean_ctor_set(v___x_2689_, 0, v_size_x27_2707_);
v___x_2718_ = v___x_2689_;
goto v_reusejp_2717_;
}
else
{
lean_object* v_reuseFailAlloc_2719_; 
v_reuseFailAlloc_2719_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2719_, 0, v_size_x27_2707_);
lean_ctor_set(v_reuseFailAlloc_2719_, 1, v_val_2716_);
v___x_2718_ = v_reuseFailAlloc_2719_;
goto v_reusejp_2717_;
}
v_reusejp_2717_:
{
return v___x_2718_;
}
}
else
{
lean_object* v___x_2721_; 
if (v_isShared_2690_ == 0)
{
lean_ctor_set(v___x_2689_, 1, v_buckets_x27_2709_);
lean_ctor_set(v___x_2689_, 0, v_size_x27_2707_);
v___x_2721_ = v___x_2689_;
goto v_reusejp_2720_;
}
else
{
lean_object* v_reuseFailAlloc_2722_; 
v_reuseFailAlloc_2722_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2722_, 0, v_size_x27_2707_);
lean_ctor_set(v_reuseFailAlloc_2722_, 1, v_buckets_x27_2709_);
v___x_2721_ = v_reuseFailAlloc_2722_;
goto v_reusejp_2720_;
}
v_reusejp_2720_:
{
return v___x_2721_;
}
}
}
else
{
lean_object* v___x_2723_; lean_object* v_buckets_x27_2724_; lean_object* v___x_2725_; lean_object* v___x_2726_; lean_object* v___x_2728_; 
lean_inc(v_bkt_2704_);
v___x_2723_ = lean_box(0);
v_buckets_x27_2724_ = lean_array_uset(v_buckets_2687_, v___x_2703_, v___x_2723_);
v___x_2725_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__2___redArg(v_a_2684_, v_b_2685_, v_bkt_2704_);
v___x_2726_ = lean_array_uset(v_buckets_x27_2724_, v___x_2703_, v___x_2725_);
if (v_isShared_2690_ == 0)
{
lean_ctor_set(v___x_2689_, 1, v___x_2726_);
v___x_2728_ = v___x_2689_;
goto v_reusejp_2727_;
}
else
{
lean_object* v_reuseFailAlloc_2729_; 
v_reuseFailAlloc_2729_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2729_, 0, v_size_2686_);
lean_ctor_set(v_reuseFailAlloc_2729_, 1, v___x_2726_);
v___x_2728_ = v_reuseFailAlloc_2729_;
goto v_reusejp_2727_;
}
v_reusejp_2727_:
{
return v___x_2728_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment___redArg___lam__0(lean_object* v_var_2731_, lean_object* v___x_2732_, lean_object* v_x_2733_){
_start:
{
lean_object* v___x_2734_; 
v___x_2734_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0___redArg(v_x_2733_, v_var_2731_, v___x_2732_);
return v___x_2734_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment___redArg(lean_object* v_var_2735_, lean_object* v_newVal_2736_, lean_object* v_a_2737_, lean_object* v_a_2738_, lean_object* v_a_2739_){
_start:
{
lean_object* v___x_2741_; lean_object* v_env_2742_; lean_object* v___x_2743_; 
v___x_2741_ = lean_st_ref_get(v_a_2739_);
v_env_2742_ = lean_ctor_get(v___x_2741_, 0);
lean_inc_ref(v_env_2742_);
lean_dec(v___x_2741_);
v___x_2743_ = l_Lean_Compiler_LCNF_UnreachableBranches_findVarValue___redArg(v_var_2735_, v_a_2737_, v_a_2738_);
if (lean_ptr_tag(v___x_2743_) == 0)
{
lean_object* v_a_2744_; lean_object* v___x_2745_; lean_object* v___f_2746_; lean_object* v___x_2747_; 
v_a_2744_ = lean_ctor_get(v___x_2743_, 0);
lean_inc(v_a_2744_);
lean_dec_ref_known(v___x_2743_, 1);
v___x_2745_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_widening(v_env_2742_, v_a_2744_, v_newVal_2736_);
lean_dec_ref(v_env_2742_);
v___f_2746_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2746_, 0, v_var_2735_);
lean_closure_set(v___f_2746_, 1, v___x_2745_);
v___x_2747_ = l_Lean_Compiler_LCNF_UnreachableBranches_modifyAssignment___redArg(v___f_2746_, v_a_2737_, v_a_2738_);
return v___x_2747_;
}
else
{
lean_object* v_a_2748_; lean_object* v___x_2750_; uint8_t v_isShared_2751_; uint8_t v_isSharedCheck_2755_; 
lean_dec_ref(v_env_2742_);
lean_dec(v_newVal_2736_);
lean_dec(v_var_2735_);
v_a_2748_ = lean_ctor_get(v___x_2743_, 0);
v_isSharedCheck_2755_ = !lean_is_exclusive(v___x_2743_);
if (v_isSharedCheck_2755_ == 0)
{
v___x_2750_ = v___x_2743_;
v_isShared_2751_ = v_isSharedCheck_2755_;
goto v_resetjp_2749_;
}
else
{
lean_inc(v_a_2748_);
lean_dec(v___x_2743_);
v___x_2750_ = lean_box(0);
v_isShared_2751_ = v_isSharedCheck_2755_;
goto v_resetjp_2749_;
}
v_resetjp_2749_:
{
lean_object* v___x_2753_; 
if (v_isShared_2751_ == 0)
{
v___x_2753_ = v___x_2750_;
goto v_reusejp_2752_;
}
else
{
lean_object* v_reuseFailAlloc_2754_; 
v_reuseFailAlloc_2754_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2754_, 0, v_a_2748_);
v___x_2753_ = v_reuseFailAlloc_2754_;
goto v_reusejp_2752_;
}
v_reusejp_2752_:
{
return v___x_2753_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment___redArg___boxed(lean_object* v_var_2756_, lean_object* v_newVal_2757_, lean_object* v_a_2758_, lean_object* v_a_2759_, lean_object* v_a_2760_, lean_object* v_a_2761_){
_start:
{
lean_object* v_res_2762_; 
v_res_2762_ = l_Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment___redArg(v_var_2756_, v_newVal_2757_, v_a_2758_, v_a_2759_, v_a_2760_);
lean_dec(v_a_2760_);
lean_dec(v_a_2759_);
lean_dec_ref(v_a_2758_);
return v_res_2762_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment(lean_object* v_var_2763_, lean_object* v_newVal_2764_, lean_object* v_a_2765_, lean_object* v_a_2766_, lean_object* v_a_2767_, lean_object* v_a_2768_, lean_object* v_a_2769_, lean_object* v_a_2770_){
_start:
{
lean_object* v___x_2772_; 
v___x_2772_ = l_Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment___redArg(v_var_2763_, v_newVal_2764_, v_a_2765_, v_a_2766_, v_a_2770_);
return v___x_2772_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment___boxed(lean_object* v_var_2773_, lean_object* v_newVal_2774_, lean_object* v_a_2775_, lean_object* v_a_2776_, lean_object* v_a_2777_, lean_object* v_a_2778_, lean_object* v_a_2779_, lean_object* v_a_2780_, lean_object* v_a_2781_){
_start:
{
lean_object* v_res_2782_; 
v_res_2782_ = l_Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment(v_var_2773_, v_newVal_2774_, v_a_2775_, v_a_2776_, v_a_2777_, v_a_2778_, v_a_2779_, v_a_2780_);
lean_dec(v_a_2780_);
lean_dec_ref(v_a_2779_);
lean_dec(v_a_2778_);
lean_dec_ref(v_a_2777_);
lean_dec(v_a_2776_);
lean_dec_ref(v_a_2775_);
return v_res_2782_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0(lean_object* v_00_u03b2_2783_, lean_object* v_m_2784_, lean_object* v_a_2785_, lean_object* v_b_2786_){
_start:
{
lean_object* v___x_2787_; 
v___x_2787_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0___redArg(v_m_2784_, v_a_2785_, v_b_2786_);
return v___x_2787_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__0(lean_object* v_00_u03b2_2788_, lean_object* v_a_2789_, lean_object* v_x_2790_){
_start:
{
uint8_t v___x_2791_; 
v___x_2791_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__0___redArg(v_a_2789_, v_x_2790_);
return v___x_2791_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__0___boxed(lean_object* v_00_u03b2_2792_, lean_object* v_a_2793_, lean_object* v_x_2794_){
_start:
{
uint8_t v_res_2795_; lean_object* v_r_2796_; 
v_res_2795_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__0(v_00_u03b2_2792_, v_a_2793_, v_x_2794_);
lean_dec(v_x_2794_);
lean_dec(v_a_2793_);
v_r_2796_ = lean_box(v_res_2795_);
return v_r_2796_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__1(lean_object* v_00_u03b2_2797_, lean_object* v_data_2798_){
_start:
{
lean_object* v___x_2799_; 
v___x_2799_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__1___redArg(v_data_2798_);
return v___x_2799_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__2(lean_object* v_00_u03b2_2800_, lean_object* v_a_2801_, lean_object* v_b_2802_, lean_object* v_x_2803_){
_start:
{
lean_object* v___x_2804_; 
v___x_2804_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__2___redArg(v_a_2801_, v_b_2802_, v_x_2803_);
return v___x_2804_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_2805_, lean_object* v_i_2806_, lean_object* v_source_2807_, lean_object* v_target_2808_){
_start:
{
lean_object* v___x_2809_; 
v___x_2809_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__1_spec__2___redArg(v_i_2806_, v_source_2807_, v_target_2808_);
return v___x_2809_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_2810_, lean_object* v_x_2811_, lean_object* v_x_2812_){
_start:
{
lean_object* v___x_2813_; 
v___x_2813_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__1_spec__2_spec__3___redArg(v_x_2811_, v_x_2812_);
return v___x_2813_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_resetVarAssignment___redArg___lam__0(lean_object* v_var_2814_, lean_object* v_x_2815_){
_start:
{
lean_object* v___x_2816_; lean_object* v___x_2817_; 
v___x_2816_ = lean_box(0);
v___x_2817_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0___redArg(v_x_2815_, v_var_2814_, v___x_2816_);
return v___x_2817_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_resetVarAssignment___redArg(lean_object* v_var_2818_, lean_object* v_a_2819_, lean_object* v_a_2820_){
_start:
{
lean_object* v___f_2822_; lean_object* v___x_2823_; 
v___f_2822_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_UnreachableBranches_resetVarAssignment___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2822_, 0, v_var_2818_);
v___x_2823_ = l_Lean_Compiler_LCNF_UnreachableBranches_modifyAssignment___redArg(v___f_2822_, v_a_2819_, v_a_2820_);
return v___x_2823_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_resetVarAssignment___redArg___boxed(lean_object* v_var_2824_, lean_object* v_a_2825_, lean_object* v_a_2826_, lean_object* v_a_2827_){
_start:
{
lean_object* v_res_2828_; 
v_res_2828_ = l_Lean_Compiler_LCNF_UnreachableBranches_resetVarAssignment___redArg(v_var_2824_, v_a_2825_, v_a_2826_);
lean_dec(v_a_2826_);
lean_dec_ref(v_a_2825_);
return v_res_2828_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_resetVarAssignment(lean_object* v_var_2829_, lean_object* v_a_2830_, lean_object* v_a_2831_, lean_object* v_a_2832_, lean_object* v_a_2833_, lean_object* v_a_2834_, lean_object* v_a_2835_){
_start:
{
lean_object* v___x_2837_; 
v___x_2837_ = l_Lean_Compiler_LCNF_UnreachableBranches_resetVarAssignment___redArg(v_var_2829_, v_a_2830_, v_a_2831_);
return v___x_2837_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_resetVarAssignment___boxed(lean_object* v_var_2838_, lean_object* v_a_2839_, lean_object* v_a_2840_, lean_object* v_a_2841_, lean_object* v_a_2842_, lean_object* v_a_2843_, lean_object* v_a_2844_, lean_object* v_a_2845_){
_start:
{
lean_object* v_res_2846_; 
v_res_2846_ = l_Lean_Compiler_LCNF_UnreachableBranches_resetVarAssignment(v_var_2838_, v_a_2839_, v_a_2840_, v_a_2841_, v_a_2842_, v_a_2843_, v_a_2844_);
lean_dec(v_a_2844_);
lean_dec_ref(v_a_2843_);
lean_dec(v_a_2842_);
lean_dec_ref(v_a_2841_);
lean_dec(v_a_2840_);
lean_dec_ref(v_a_2839_);
return v_res_2846_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_updateCurrFnSummary___redArg(lean_object* v_v_2847_, lean_object* v_a_2848_, lean_object* v_a_2849_, lean_object* v_a_2850_){
_start:
{
lean_object* v___x_2852_; lean_object* v_env_2853_; lean_object* v_currFnIdx_2854_; lean_object* v___x_2855_; lean_object* v_fst_2857_; lean_object* v_snd_2858_; lean_object* v_assignments_2861_; lean_object* v_funVals_2862_; lean_object* v___x_2863_; lean_object* v___x_2864_; uint8_t v___x_2865_; 
v___x_2852_ = lean_st_ref_get(v_a_2850_);
v_env_2853_ = lean_ctor_get(v___x_2852_, 0);
lean_inc_ref(v_env_2853_);
lean_dec(v___x_2852_);
v_currFnIdx_2854_ = lean_ctor_get(v_a_2848_, 1);
v___x_2855_ = lean_st_ref_take(v_a_2849_);
v_assignments_2861_ = lean_ctor_get(v___x_2855_, 0);
v_funVals_2862_ = lean_ctor_get(v___x_2855_, 1);
v___x_2863_ = lean_box(0);
v___x_2864_ = lean_array_get_size(v_funVals_2862_);
v___x_2865_ = lean_nat_dec_lt(v_currFnIdx_2854_, v___x_2864_);
if (v___x_2865_ == 0)
{
lean_dec_ref(v_env_2853_);
lean_dec(v_v_2847_);
v_fst_2857_ = v___x_2863_;
v_snd_2858_ = v___x_2855_;
goto v___jp_2856_;
}
else
{
lean_object* v___x_2867_; uint8_t v_isShared_2868_; uint8_t v_isSharedCheck_2877_; 
lean_inc_ref(v_funVals_2862_);
lean_inc_ref(v_assignments_2861_);
v_isSharedCheck_2877_ = !lean_is_exclusive(v___x_2855_);
if (v_isSharedCheck_2877_ == 0)
{
lean_object* v_unused_2878_; lean_object* v_unused_2879_; 
v_unused_2878_ = lean_ctor_get(v___x_2855_, 1);
lean_dec(v_unused_2878_);
v_unused_2879_ = lean_ctor_get(v___x_2855_, 0);
lean_dec(v_unused_2879_);
v___x_2867_ = v___x_2855_;
v_isShared_2868_ = v_isSharedCheck_2877_;
goto v_resetjp_2866_;
}
else
{
lean_dec(v___x_2855_);
v___x_2867_ = lean_box(0);
v_isShared_2868_ = v_isSharedCheck_2877_;
goto v_resetjp_2866_;
}
v_resetjp_2866_:
{
lean_object* v_xs_2869_; lean_object* v_v_2870_; lean_object* v_xs_x27_2871_; lean_object* v___x_2872_; lean_object* v___x_2873_; lean_object* v___x_2875_; 
v_xs_2869_ = lean_ensure_exclusive_array(v_funVals_2862_);
v_v_2870_ = lean_array_fget_borrowed(v_xs_2869_, v_currFnIdx_2854_);
v_xs_x27_2871_ = lean_array_fset_exclusive_no_dec(v_xs_2869_, v_currFnIdx_2854_, v___x_2863_);
v___x_2872_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_widening(v_env_2853_, v_v_2847_, v_v_2870_);
lean_dec_ref(v_env_2853_);
v___x_2873_ = lean_array_fset(v_xs_x27_2871_, v_currFnIdx_2854_, v___x_2872_);
if (v_isShared_2868_ == 0)
{
lean_ctor_set(v___x_2867_, 1, v___x_2873_);
v___x_2875_ = v___x_2867_;
goto v_reusejp_2874_;
}
else
{
lean_object* v_reuseFailAlloc_2876_; 
v_reuseFailAlloc_2876_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2876_, 0, v_assignments_2861_);
lean_ctor_set(v_reuseFailAlloc_2876_, 1, v___x_2873_);
v___x_2875_ = v_reuseFailAlloc_2876_;
goto v_reusejp_2874_;
}
v_reusejp_2874_:
{
v_fst_2857_ = v___x_2863_;
v_snd_2858_ = v___x_2875_;
goto v___jp_2856_;
}
}
}
v___jp_2856_:
{
lean_object* v___x_2859_; lean_object* v___x_2860_; 
v___x_2859_ = lean_st_ref_put(v_a_2849_, v_snd_2858_);
v___x_2860_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2860_, 0, v_fst_2857_);
return v___x_2860_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_updateCurrFnSummary___redArg___boxed(lean_object* v_v_2880_, lean_object* v_a_2881_, lean_object* v_a_2882_, lean_object* v_a_2883_, lean_object* v_a_2884_){
_start:
{
lean_object* v_res_2885_; 
v_res_2885_ = l_Lean_Compiler_LCNF_UnreachableBranches_updateCurrFnSummary___redArg(v_v_2880_, v_a_2881_, v_a_2882_, v_a_2883_);
lean_dec(v_a_2883_);
lean_dec(v_a_2882_);
lean_dec_ref(v_a_2881_);
return v_res_2885_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_updateCurrFnSummary(lean_object* v_v_2886_, lean_object* v_a_2887_, lean_object* v_a_2888_, lean_object* v_a_2889_, lean_object* v_a_2890_, lean_object* v_a_2891_, lean_object* v_a_2892_){
_start:
{
lean_object* v___x_2894_; 
v___x_2894_ = l_Lean_Compiler_LCNF_UnreachableBranches_updateCurrFnSummary___redArg(v_v_2886_, v_a_2887_, v_a_2888_, v_a_2892_);
return v___x_2894_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_updateCurrFnSummary___boxed(lean_object* v_v_2895_, lean_object* v_a_2896_, lean_object* v_a_2897_, lean_object* v_a_2898_, lean_object* v_a_2899_, lean_object* v_a_2900_, lean_object* v_a_2901_, lean_object* v_a_2902_){
_start:
{
lean_object* v_res_2903_; 
v_res_2903_ = l_Lean_Compiler_LCNF_UnreachableBranches_updateCurrFnSummary(v_v_2895_, v_a_2896_, v_a_2897_, v_a_2898_, v_a_2899_, v_a_2900_, v_a_2901_);
lean_dec(v_a_2901_);
lean_dec_ref(v_a_2900_);
lean_dec(v_a_2899_);
lean_dec_ref(v_a_2898_);
lean_dec(v_a_2897_);
lean_dec_ref(v_a_2896_);
return v_res_2903_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__1___redArg(lean_object* v_a_2904_, uint8_t v_b_2905_, lean_object* v___y_2906_, lean_object* v___y_2907_, lean_object* v___y_2908_){
_start:
{
lean_object* v_array_2910_; lean_object* v_start_2911_; lean_object* v_stop_2912_; lean_object* v___x_2914_; uint8_t v_isShared_2915_; uint8_t v_isSharedCheck_2949_; 
v_array_2910_ = lean_ctor_get(v_a_2904_, 0);
v_start_2911_ = lean_ctor_get(v_a_2904_, 1);
v_stop_2912_ = lean_ctor_get(v_a_2904_, 2);
v_isSharedCheck_2949_ = !lean_is_exclusive(v_a_2904_);
if (v_isSharedCheck_2949_ == 0)
{
v___x_2914_ = v_a_2904_;
v_isShared_2915_ = v_isSharedCheck_2949_;
goto v_resetjp_2913_;
}
else
{
lean_inc(v_stop_2912_);
lean_inc(v_start_2911_);
lean_inc(v_array_2910_);
lean_dec(v_a_2904_);
v___x_2914_ = lean_box(0);
v_isShared_2915_ = v_isSharedCheck_2949_;
goto v_resetjp_2913_;
}
v_resetjp_2913_:
{
uint8_t v___x_2916_; 
v___x_2916_ = lean_nat_dec_lt(v_start_2911_, v_stop_2912_);
if (v___x_2916_ == 0)
{
lean_object* v___x_2917_; lean_object* v___x_2918_; 
lean_del_object(v___x_2914_);
lean_dec(v_stop_2912_);
lean_dec(v_start_2911_);
lean_dec_ref(v_array_2910_);
v___x_2917_ = lean_box(v_b_2905_);
v___x_2918_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2918_, 0, v___x_2917_);
return v___x_2918_;
}
else
{
lean_object* v___x_2919_; lean_object* v_fvarId_2920_; lean_object* v___x_2921_; lean_object* v___x_2922_; lean_object* v___x_2924_; 
v___x_2919_ = lean_array_fget_borrowed(v_array_2910_, v_start_2911_);
v_fvarId_2920_ = lean_ctor_get(v___x_2919_, 0);
lean_inc(v_fvarId_2920_);
v___x_2921_ = lean_unsigned_to_nat(1u);
v___x_2922_ = lean_nat_add(v_start_2911_, v___x_2921_);
lean_dec(v_start_2911_);
if (v_isShared_2915_ == 0)
{
lean_ctor_set(v___x_2914_, 1, v___x_2922_);
v___x_2924_ = v___x_2914_;
goto v_reusejp_2923_;
}
else
{
lean_object* v_reuseFailAlloc_2948_; 
v_reuseFailAlloc_2948_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2948_, 0, v_array_2910_);
lean_ctor_set(v_reuseFailAlloc_2948_, 1, v___x_2922_);
lean_ctor_set(v_reuseFailAlloc_2948_, 2, v_stop_2912_);
v___x_2924_ = v_reuseFailAlloc_2948_;
goto v_reusejp_2923_;
}
v_reusejp_2923_:
{
lean_object* v___x_2925_; 
v___x_2925_ = l_Lean_Compiler_LCNF_UnreachableBranches_findVarValue___redArg(v_fvarId_2920_, v___y_2906_, v___y_2907_);
if (lean_ptr_tag(v___x_2925_) == 0)
{
lean_object* v_a_2926_; lean_object* v___x_2927_; uint8_t v___x_2928_; lean_object* v___x_2929_; lean_object* v___x_2930_; 
v_a_2926_ = lean_ctor_get(v___x_2925_, 0);
lean_inc(v_a_2926_);
lean_dec_ref_known(v___x_2925_, 1);
v___x_2927_ = lean_box(0);
v___x_2928_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_beq(v_a_2926_, v___x_2927_);
lean_dec(v_a_2926_);
v___x_2929_ = lean_box(1);
v___x_2930_ = l_Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment___redArg(v_fvarId_2920_, v___x_2929_, v___y_2906_, v___y_2907_, v___y_2908_);
if (lean_ptr_tag(v___x_2930_) == 0)
{
lean_dec_ref_known(v___x_2930_, 1);
v_a_2904_ = v___x_2924_;
v_b_2905_ = v___x_2928_;
goto _start;
}
else
{
lean_object* v_a_2932_; lean_object* v___x_2934_; uint8_t v_isShared_2935_; uint8_t v_isSharedCheck_2939_; 
lean_dec_ref(v___x_2924_);
v_a_2932_ = lean_ctor_get(v___x_2930_, 0);
v_isSharedCheck_2939_ = !lean_is_exclusive(v___x_2930_);
if (v_isSharedCheck_2939_ == 0)
{
v___x_2934_ = v___x_2930_;
v_isShared_2935_ = v_isSharedCheck_2939_;
goto v_resetjp_2933_;
}
else
{
lean_inc(v_a_2932_);
lean_dec(v___x_2930_);
v___x_2934_ = lean_box(0);
v_isShared_2935_ = v_isSharedCheck_2939_;
goto v_resetjp_2933_;
}
v_resetjp_2933_:
{
lean_object* v___x_2937_; 
if (v_isShared_2935_ == 0)
{
v___x_2937_ = v___x_2934_;
goto v_reusejp_2936_;
}
else
{
lean_object* v_reuseFailAlloc_2938_; 
v_reuseFailAlloc_2938_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2938_, 0, v_a_2932_);
v___x_2937_ = v_reuseFailAlloc_2938_;
goto v_reusejp_2936_;
}
v_reusejp_2936_:
{
return v___x_2937_;
}
}
}
}
else
{
lean_object* v_a_2940_; lean_object* v___x_2942_; uint8_t v_isShared_2943_; uint8_t v_isSharedCheck_2947_; 
lean_dec_ref(v___x_2924_);
lean_dec(v_fvarId_2920_);
v_a_2940_ = lean_ctor_get(v___x_2925_, 0);
v_isSharedCheck_2947_ = !lean_is_exclusive(v___x_2925_);
if (v_isSharedCheck_2947_ == 0)
{
v___x_2942_ = v___x_2925_;
v_isShared_2943_ = v_isSharedCheck_2947_;
goto v_resetjp_2941_;
}
else
{
lean_inc(v_a_2940_);
lean_dec(v___x_2925_);
v___x_2942_ = lean_box(0);
v_isShared_2943_ = v_isSharedCheck_2947_;
goto v_resetjp_2941_;
}
v_resetjp_2941_:
{
lean_object* v___x_2945_; 
if (v_isShared_2943_ == 0)
{
v___x_2945_ = v___x_2942_;
goto v_reusejp_2944_;
}
else
{
lean_object* v_reuseFailAlloc_2946_; 
v_reuseFailAlloc_2946_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2946_, 0, v_a_2940_);
v___x_2945_ = v_reuseFailAlloc_2946_;
goto v_reusejp_2944_;
}
v_reusejp_2944_:
{
return v___x_2945_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__1___redArg___boxed(lean_object* v_a_2950_, lean_object* v_b_2951_, lean_object* v___y_2952_, lean_object* v___y_2953_, lean_object* v___y_2954_, lean_object* v___y_2955_){
_start:
{
uint8_t v_b_boxed_2956_; lean_object* v_res_2957_; 
v_b_boxed_2956_ = lean_unbox(v_b_2951_);
v_res_2957_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__1___redArg(v_a_2950_, v_b_boxed_2956_, v___y_2952_, v___y_2953_, v___y_2954_);
lean_dec(v___y_2954_);
lean_dec(v___y_2953_);
lean_dec_ref(v___y_2952_);
return v_res_2957_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__0___redArg___lam__0(lean_object* v_fvarId_2958_, lean_object* v___x_2959_, lean_object* v_x_2960_){
_start:
{
lean_object* v___x_2961_; 
v___x_2961_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0___redArg(v_x_2960_, v_fvarId_2958_, v___x_2959_);
return v___x_2961_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__0___redArg(lean_object* v___x_2962_, lean_object* v_as_2963_, size_t v_sz_2964_, size_t v_i_2965_, lean_object* v_b_2966_, lean_object* v___y_2967_, lean_object* v___y_2968_){
_start:
{
lean_object* v_a_2971_; uint8_t v___x_2975_; 
v___x_2975_ = lean_usize_dec_lt(v_i_2965_, v_sz_2964_);
if (v___x_2975_ == 0)
{
lean_object* v___x_2976_; 
v___x_2976_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2976_, 0, v_b_2966_);
return v___x_2976_;
}
else
{
lean_object* v_snd_2977_; lean_object* v_fst_2978_; lean_object* v___x_2980_; uint8_t v_isShared_2981_; uint8_t v_isSharedCheck_3044_; 
v_snd_2977_ = lean_ctor_get(v_b_2966_, 1);
v_fst_2978_ = lean_ctor_get(v_b_2966_, 0);
v_isSharedCheck_3044_ = !lean_is_exclusive(v_b_2966_);
if (v_isSharedCheck_3044_ == 0)
{
v___x_2980_ = v_b_2966_;
v_isShared_2981_ = v_isSharedCheck_3044_;
goto v_resetjp_2979_;
}
else
{
lean_inc(v_snd_2977_);
lean_inc(v_fst_2978_);
lean_dec(v_b_2966_);
v___x_2980_ = lean_box(0);
v_isShared_2981_ = v_isSharedCheck_3044_;
goto v_resetjp_2979_;
}
v_resetjp_2979_:
{
lean_object* v_array_2982_; lean_object* v_start_2983_; lean_object* v_stop_2984_; uint8_t v___x_2985_; 
v_array_2982_ = lean_ctor_get(v_snd_2977_, 0);
v_start_2983_ = lean_ctor_get(v_snd_2977_, 1);
v_stop_2984_ = lean_ctor_get(v_snd_2977_, 2);
v___x_2985_ = lean_nat_dec_lt(v_start_2983_, v_stop_2984_);
if (v___x_2985_ == 0)
{
lean_object* v___x_2987_; 
if (v_isShared_2981_ == 0)
{
v___x_2987_ = v___x_2980_;
goto v_reusejp_2986_;
}
else
{
lean_object* v_reuseFailAlloc_2989_; 
v_reuseFailAlloc_2989_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2989_, 0, v_fst_2978_);
lean_ctor_set(v_reuseFailAlloc_2989_, 1, v_snd_2977_);
v___x_2987_ = v_reuseFailAlloc_2989_;
goto v_reusejp_2986_;
}
v_reusejp_2986_:
{
lean_object* v___x_2988_; 
v___x_2988_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2988_, 0, v___x_2987_);
return v___x_2988_;
}
}
else
{
lean_object* v___x_2991_; uint8_t v_isShared_2992_; uint8_t v_isSharedCheck_3040_; 
lean_inc(v_stop_2984_);
lean_inc(v_start_2983_);
lean_inc_ref(v_array_2982_);
v_isSharedCheck_3040_ = !lean_is_exclusive(v_snd_2977_);
if (v_isSharedCheck_3040_ == 0)
{
lean_object* v_unused_3041_; lean_object* v_unused_3042_; lean_object* v_unused_3043_; 
v_unused_3041_ = lean_ctor_get(v_snd_2977_, 2);
lean_dec(v_unused_3041_);
v_unused_3042_ = lean_ctor_get(v_snd_2977_, 1);
lean_dec(v_unused_3042_);
v_unused_3043_ = lean_ctor_get(v_snd_2977_, 0);
lean_dec(v_unused_3043_);
v___x_2991_ = v_snd_2977_;
v_isShared_2992_ = v_isSharedCheck_3040_;
goto v_resetjp_2990_;
}
else
{
lean_dec(v_snd_2977_);
v___x_2991_ = lean_box(0);
v_isShared_2992_ = v_isSharedCheck_3040_;
goto v_resetjp_2990_;
}
v_resetjp_2990_:
{
lean_object* v_a_2993_; lean_object* v_fvarId_2994_; lean_object* v___x_2995_; lean_object* v___x_2996_; lean_object* v___x_2997_; lean_object* v___x_2999_; 
v_a_2993_ = lean_array_uget_borrowed(v_as_2963_, v_i_2965_);
v_fvarId_2994_ = lean_ctor_get(v_a_2993_, 0);
v___x_2995_ = lean_array_fget(v_array_2982_, v_start_2983_);
v___x_2996_ = lean_unsigned_to_nat(1u);
v___x_2997_ = lean_nat_add(v_start_2983_, v___x_2996_);
lean_dec(v_start_2983_);
if (v_isShared_2992_ == 0)
{
lean_ctor_set(v___x_2991_, 1, v___x_2997_);
v___x_2999_ = v___x_2991_;
goto v_reusejp_2998_;
}
else
{
lean_object* v_reuseFailAlloc_3039_; 
v_reuseFailAlloc_3039_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3039_, 0, v_array_2982_);
lean_ctor_set(v_reuseFailAlloc_3039_, 1, v___x_2997_);
lean_ctor_set(v_reuseFailAlloc_3039_, 2, v_stop_2984_);
v___x_2999_ = v_reuseFailAlloc_3039_;
goto v_reusejp_2998_;
}
v_reusejp_2998_:
{
lean_object* v___x_3000_; 
v___x_3000_ = l_Lean_Compiler_LCNF_UnreachableBranches_findVarValue___redArg(v_fvarId_2994_, v___y_2967_, v___y_2968_);
if (lean_ptr_tag(v___x_3000_) == 0)
{
lean_object* v_a_3001_; lean_object* v___x_3002_; 
v_a_3001_ = lean_ctor_get(v___x_3000_, 0);
lean_inc(v_a_3001_);
lean_dec_ref_known(v___x_3000_, 1);
v___x_3002_ = l_Lean_Compiler_LCNF_UnreachableBranches_findArgValue___redArg(v___x_2995_, v___y_2967_, v___y_2968_);
lean_dec(v___x_2995_);
if (lean_ptr_tag(v___x_3002_) == 0)
{
lean_object* v_a_3003_; lean_object* v___x_3004_; uint8_t v___x_3005_; 
v_a_3003_ = lean_ctor_get(v___x_3002_, 0);
lean_inc(v_a_3003_);
lean_dec_ref_known(v___x_3002_, 1);
lean_inc(v_a_3001_);
v___x_3004_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_widening(v___x_2962_, v_a_3001_, v_a_3003_);
v___x_3005_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_beq(v___x_3004_, v_a_3001_);
lean_dec(v_a_3001_);
if (v___x_3005_ == 0)
{
lean_object* v___f_3006_; lean_object* v___x_3007_; 
lean_dec(v_fst_2978_);
lean_inc(v_fvarId_2994_);
v___f_3006_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__0___redArg___lam__0), 3, 2);
lean_closure_set(v___f_3006_, 0, v_fvarId_2994_);
lean_closure_set(v___f_3006_, 1, v___x_3004_);
v___x_3007_ = l_Lean_Compiler_LCNF_UnreachableBranches_modifyAssignment___redArg(v___f_3006_, v___y_2967_, v___y_2968_);
if (lean_ptr_tag(v___x_3007_) == 0)
{
lean_object* v___x_3008_; lean_object* v___x_3010_; 
lean_dec_ref_known(v___x_3007_, 1);
v___x_3008_ = lean_box(v___x_2985_);
if (v_isShared_2981_ == 0)
{
lean_ctor_set(v___x_2980_, 1, v___x_2999_);
lean_ctor_set(v___x_2980_, 0, v___x_3008_);
v___x_3010_ = v___x_2980_;
goto v_reusejp_3009_;
}
else
{
lean_object* v_reuseFailAlloc_3011_; 
v_reuseFailAlloc_3011_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3011_, 0, v___x_3008_);
lean_ctor_set(v_reuseFailAlloc_3011_, 1, v___x_2999_);
v___x_3010_ = v_reuseFailAlloc_3011_;
goto v_reusejp_3009_;
}
v_reusejp_3009_:
{
v_a_2971_ = v___x_3010_;
goto v___jp_2970_;
}
}
else
{
lean_object* v_a_3012_; lean_object* v___x_3014_; uint8_t v_isShared_3015_; uint8_t v_isSharedCheck_3019_; 
lean_dec_ref(v___x_2999_);
lean_del_object(v___x_2980_);
v_a_3012_ = lean_ctor_get(v___x_3007_, 0);
v_isSharedCheck_3019_ = !lean_is_exclusive(v___x_3007_);
if (v_isSharedCheck_3019_ == 0)
{
v___x_3014_ = v___x_3007_;
v_isShared_3015_ = v_isSharedCheck_3019_;
goto v_resetjp_3013_;
}
else
{
lean_inc(v_a_3012_);
lean_dec(v___x_3007_);
v___x_3014_ = lean_box(0);
v_isShared_3015_ = v_isSharedCheck_3019_;
goto v_resetjp_3013_;
}
v_resetjp_3013_:
{
lean_object* v___x_3017_; 
if (v_isShared_3015_ == 0)
{
v___x_3017_ = v___x_3014_;
goto v_reusejp_3016_;
}
else
{
lean_object* v_reuseFailAlloc_3018_; 
v_reuseFailAlloc_3018_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3018_, 0, v_a_3012_);
v___x_3017_ = v_reuseFailAlloc_3018_;
goto v_reusejp_3016_;
}
v_reusejp_3016_:
{
return v___x_3017_;
}
}
}
}
else
{
lean_object* v___x_3021_; 
lean_dec(v___x_3004_);
if (v_isShared_2981_ == 0)
{
lean_ctor_set(v___x_2980_, 1, v___x_2999_);
v___x_3021_ = v___x_2980_;
goto v_reusejp_3020_;
}
else
{
lean_object* v_reuseFailAlloc_3022_; 
v_reuseFailAlloc_3022_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3022_, 0, v_fst_2978_);
lean_ctor_set(v_reuseFailAlloc_3022_, 1, v___x_2999_);
v___x_3021_ = v_reuseFailAlloc_3022_;
goto v_reusejp_3020_;
}
v_reusejp_3020_:
{
v_a_2971_ = v___x_3021_;
goto v___jp_2970_;
}
}
}
else
{
lean_object* v_a_3023_; lean_object* v___x_3025_; uint8_t v_isShared_3026_; uint8_t v_isSharedCheck_3030_; 
lean_dec(v_a_3001_);
lean_dec_ref(v___x_2999_);
lean_del_object(v___x_2980_);
lean_dec(v_fst_2978_);
v_a_3023_ = lean_ctor_get(v___x_3002_, 0);
v_isSharedCheck_3030_ = !lean_is_exclusive(v___x_3002_);
if (v_isSharedCheck_3030_ == 0)
{
v___x_3025_ = v___x_3002_;
v_isShared_3026_ = v_isSharedCheck_3030_;
goto v_resetjp_3024_;
}
else
{
lean_inc(v_a_3023_);
lean_dec(v___x_3002_);
v___x_3025_ = lean_box(0);
v_isShared_3026_ = v_isSharedCheck_3030_;
goto v_resetjp_3024_;
}
v_resetjp_3024_:
{
lean_object* v___x_3028_; 
if (v_isShared_3026_ == 0)
{
v___x_3028_ = v___x_3025_;
goto v_reusejp_3027_;
}
else
{
lean_object* v_reuseFailAlloc_3029_; 
v_reuseFailAlloc_3029_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3029_, 0, v_a_3023_);
v___x_3028_ = v_reuseFailAlloc_3029_;
goto v_reusejp_3027_;
}
v_reusejp_3027_:
{
return v___x_3028_;
}
}
}
}
else
{
lean_object* v_a_3031_; lean_object* v___x_3033_; uint8_t v_isShared_3034_; uint8_t v_isSharedCheck_3038_; 
lean_dec_ref(v___x_2999_);
lean_dec(v___x_2995_);
lean_del_object(v___x_2980_);
lean_dec(v_fst_2978_);
v_a_3031_ = lean_ctor_get(v___x_3000_, 0);
v_isSharedCheck_3038_ = !lean_is_exclusive(v___x_3000_);
if (v_isSharedCheck_3038_ == 0)
{
v___x_3033_ = v___x_3000_;
v_isShared_3034_ = v_isSharedCheck_3038_;
goto v_resetjp_3032_;
}
else
{
lean_inc(v_a_3031_);
lean_dec(v___x_3000_);
v___x_3033_ = lean_box(0);
v_isShared_3034_ = v_isSharedCheck_3038_;
goto v_resetjp_3032_;
}
v_resetjp_3032_:
{
lean_object* v___x_3036_; 
if (v_isShared_3034_ == 0)
{
v___x_3036_ = v___x_3033_;
goto v_reusejp_3035_;
}
else
{
lean_object* v_reuseFailAlloc_3037_; 
v_reuseFailAlloc_3037_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3037_, 0, v_a_3031_);
v___x_3036_ = v_reuseFailAlloc_3037_;
goto v_reusejp_3035_;
}
v_reusejp_3035_:
{
return v___x_3036_;
}
}
}
}
}
}
}
}
v___jp_2970_:
{
size_t v___x_2972_; size_t v___x_2973_; 
v___x_2972_ = ((size_t)1ULL);
v___x_2973_ = lean_usize_add(v_i_2965_, v___x_2972_);
v_i_2965_ = v___x_2973_;
v_b_2966_ = v_a_2971_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__0___redArg___boxed(lean_object* v___x_3045_, lean_object* v_as_3046_, lean_object* v_sz_3047_, lean_object* v_i_3048_, lean_object* v_b_3049_, lean_object* v___y_3050_, lean_object* v___y_3051_, lean_object* v___y_3052_){
_start:
{
size_t v_sz_boxed_3053_; size_t v_i_boxed_3054_; lean_object* v_res_3055_; 
v_sz_boxed_3053_ = lean_unbox_usize(v_sz_3047_);
lean_dec(v_sz_3047_);
v_i_boxed_3054_ = lean_unbox_usize(v_i_3048_);
lean_dec(v_i_3048_);
v_res_3055_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__0___redArg(v___x_3045_, v_as_3046_, v_sz_boxed_3053_, v_i_boxed_3054_, v_b_3049_, v___y_3050_, v___y_3051_);
lean_dec(v___y_3051_);
lean_dec_ref(v___y_3050_);
lean_dec_ref(v_as_3046_);
lean_dec_ref(v___x_3045_);
return v_res_3055_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment(lean_object* v_params_3056_, lean_object* v_args_3057_, lean_object* v_a_3058_, lean_object* v_a_3059_, lean_object* v_a_3060_, lean_object* v_a_3061_, lean_object* v_a_3062_, lean_object* v_a_3063_){
_start:
{
uint8_t v_ret_3065_; lean_object* v___x_3066_; lean_object* v_env_3067_; lean_object* v___x_3068_; lean_object* v___x_3069_; lean_object* v___x_3070_; lean_object* v___x_3071_; lean_object* v___x_3072_; size_t v_sz_3073_; size_t v___x_3074_; lean_object* v___x_3075_; 
v_ret_3065_ = 0;
v___x_3066_ = lean_st_ref_get(v_a_3063_);
v_env_3067_ = lean_ctor_get(v___x_3066_, 0);
lean_inc_ref(v_env_3067_);
lean_dec(v___x_3066_);
v___x_3068_ = lean_unsigned_to_nat(0u);
v___x_3069_ = lean_array_get_size(v_args_3057_);
v___x_3070_ = l_Array_toSubarray___redArg(v_args_3057_, v___x_3068_, v___x_3069_);
v___x_3071_ = lean_box(v_ret_3065_);
v___x_3072_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3072_, 0, v___x_3071_);
lean_ctor_set(v___x_3072_, 1, v___x_3070_);
v_sz_3073_ = lean_array_size(v_params_3056_);
v___x_3074_ = ((size_t)0ULL);
v___x_3075_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__0___redArg(v_env_3067_, v_params_3056_, v_sz_3073_, v___x_3074_, v___x_3072_, v_a_3058_, v_a_3059_);
lean_dec_ref(v_env_3067_);
if (lean_ptr_tag(v___x_3075_) == 0)
{
lean_object* v_a_3076_; lean_object* v___x_3078_; uint8_t v_isShared_3079_; uint8_t v_isSharedCheck_3093_; 
v_a_3076_ = lean_ctor_get(v___x_3075_, 0);
v_isSharedCheck_3093_ = !lean_is_exclusive(v___x_3075_);
if (v_isSharedCheck_3093_ == 0)
{
v___x_3078_ = v___x_3075_;
v_isShared_3079_ = v_isSharedCheck_3093_;
goto v_resetjp_3077_;
}
else
{
lean_inc(v_a_3076_);
lean_dec(v___x_3075_);
v___x_3078_ = lean_box(0);
v_isShared_3079_ = v_isSharedCheck_3093_;
goto v_resetjp_3077_;
}
v_resetjp_3077_:
{
lean_object* v_fst_3080_; lean_object* v_lower_3082_; lean_object* v_upper_3083_; lean_object* v___x_3087_; uint8_t v___x_3088_; 
v_fst_3080_ = lean_ctor_get(v_a_3076_, 0);
lean_inc(v_fst_3080_);
lean_dec(v_a_3076_);
v___x_3087_ = lean_array_get_size(v_params_3056_);
v___x_3088_ = lean_nat_dec_eq(v___x_3087_, v___x_3069_);
if (v___x_3088_ == 0)
{
uint8_t v___x_3089_; 
lean_del_object(v___x_3078_);
v___x_3089_ = lean_nat_dec_le(v___x_3069_, v___x_3068_);
if (v___x_3089_ == 0)
{
v_lower_3082_ = v___x_3069_;
v_upper_3083_ = v___x_3087_;
goto v___jp_3081_;
}
else
{
v_lower_3082_ = v___x_3068_;
v_upper_3083_ = v___x_3087_;
goto v___jp_3081_;
}
}
else
{
lean_object* v___x_3091_; 
lean_dec_ref(v_params_3056_);
if (v_isShared_3079_ == 0)
{
lean_ctor_set(v___x_3078_, 0, v_fst_3080_);
v___x_3091_ = v___x_3078_;
goto v_reusejp_3090_;
}
else
{
lean_object* v_reuseFailAlloc_3092_; 
v_reuseFailAlloc_3092_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3092_, 0, v_fst_3080_);
v___x_3091_ = v_reuseFailAlloc_3092_;
goto v_reusejp_3090_;
}
v_reusejp_3090_:
{
return v___x_3091_;
}
}
v___jp_3081_:
{
lean_object* v___x_3084_; uint8_t v___x_3085_; lean_object* v___x_3086_; 
v___x_3084_ = l_Array_toSubarray___redArg(v_params_3056_, v_lower_3082_, v_upper_3083_);
v___x_3085_ = lean_unbox(v_fst_3080_);
lean_dec(v_fst_3080_);
v___x_3086_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__1___redArg(v___x_3084_, v___x_3085_, v_a_3058_, v_a_3059_, v_a_3063_);
return v___x_3086_;
}
}
}
else
{
lean_object* v_a_3094_; lean_object* v___x_3096_; uint8_t v_isShared_3097_; uint8_t v_isSharedCheck_3101_; 
lean_dec_ref(v_params_3056_);
v_a_3094_ = lean_ctor_get(v___x_3075_, 0);
v_isSharedCheck_3101_ = !lean_is_exclusive(v___x_3075_);
if (v_isSharedCheck_3101_ == 0)
{
v___x_3096_ = v___x_3075_;
v_isShared_3097_ = v_isSharedCheck_3101_;
goto v_resetjp_3095_;
}
else
{
lean_inc(v_a_3094_);
lean_dec(v___x_3075_);
v___x_3096_ = lean_box(0);
v_isShared_3097_ = v_isSharedCheck_3101_;
goto v_resetjp_3095_;
}
v_resetjp_3095_:
{
lean_object* v___x_3099_; 
if (v_isShared_3097_ == 0)
{
v___x_3099_ = v___x_3096_;
goto v_reusejp_3098_;
}
else
{
lean_object* v_reuseFailAlloc_3100_; 
v_reuseFailAlloc_3100_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3100_, 0, v_a_3094_);
v___x_3099_ = v_reuseFailAlloc_3100_;
goto v_reusejp_3098_;
}
v_reusejp_3098_:
{
return v___x_3099_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment___boxed(lean_object* v_params_3102_, lean_object* v_args_3103_, lean_object* v_a_3104_, lean_object* v_a_3105_, lean_object* v_a_3106_, lean_object* v_a_3107_, lean_object* v_a_3108_, lean_object* v_a_3109_, lean_object* v_a_3110_){
_start:
{
lean_object* v_res_3111_; 
v_res_3111_ = l_Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment(v_params_3102_, v_args_3103_, v_a_3104_, v_a_3105_, v_a_3106_, v_a_3107_, v_a_3108_, v_a_3109_);
lean_dec(v_a_3109_);
lean_dec_ref(v_a_3108_);
lean_dec(v_a_3107_);
lean_dec_ref(v_a_3106_);
lean_dec(v_a_3105_);
lean_dec_ref(v_a_3104_);
return v_res_3111_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__0(lean_object* v___x_3112_, lean_object* v_as_3113_, size_t v_sz_3114_, size_t v_i_3115_, lean_object* v_b_3116_, lean_object* v___y_3117_, lean_object* v___y_3118_, lean_object* v___y_3119_, lean_object* v___y_3120_, lean_object* v___y_3121_, lean_object* v___y_3122_){
_start:
{
lean_object* v___x_3124_; 
v___x_3124_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__0___redArg(v___x_3112_, v_as_3113_, v_sz_3114_, v_i_3115_, v_b_3116_, v___y_3117_, v___y_3118_);
return v___x_3124_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__0___boxed(lean_object* v___x_3125_, lean_object* v_as_3126_, lean_object* v_sz_3127_, lean_object* v_i_3128_, lean_object* v_b_3129_, lean_object* v___y_3130_, lean_object* v___y_3131_, lean_object* v___y_3132_, lean_object* v___y_3133_, lean_object* v___y_3134_, lean_object* v___y_3135_, lean_object* v___y_3136_){
_start:
{
size_t v_sz_boxed_3137_; size_t v_i_boxed_3138_; lean_object* v_res_3139_; 
v_sz_boxed_3137_ = lean_unbox_usize(v_sz_3127_);
lean_dec(v_sz_3127_);
v_i_boxed_3138_ = lean_unbox_usize(v_i_3128_);
lean_dec(v_i_3128_);
v_res_3139_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__0(v___x_3125_, v_as_3126_, v_sz_boxed_3137_, v_i_boxed_3138_, v_b_3129_, v___y_3130_, v___y_3131_, v___y_3132_, v___y_3133_, v___y_3134_, v___y_3135_);
lean_dec(v___y_3135_);
lean_dec_ref(v___y_3134_);
lean_dec(v___y_3133_);
lean_dec_ref(v___y_3132_);
lean_dec(v___y_3131_);
lean_dec_ref(v___y_3130_);
lean_dec_ref(v_as_3126_);
lean_dec_ref(v___x_3125_);
return v_res_3139_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__1(lean_object* v_inst_3140_, lean_object* v_R_3141_, lean_object* v_a_3142_, uint8_t v_b_3143_, lean_object* v_c_3144_, lean_object* v___y_3145_, lean_object* v___y_3146_, lean_object* v___y_3147_, lean_object* v___y_3148_, lean_object* v___y_3149_, lean_object* v___y_3150_){
_start:
{
lean_object* v___x_3152_; 
v___x_3152_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__1___redArg(v_a_3142_, v_b_3143_, v___y_3145_, v___y_3146_, v___y_3150_);
return v___x_3152_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__1___boxed(lean_object* v_inst_3153_, lean_object* v_R_3154_, lean_object* v_a_3155_, lean_object* v_b_3156_, lean_object* v_c_3157_, lean_object* v___y_3158_, lean_object* v___y_3159_, lean_object* v___y_3160_, lean_object* v___y_3161_, lean_object* v___y_3162_, lean_object* v___y_3163_, lean_object* v___y_3164_){
_start:
{
uint8_t v_b_boxed_3165_; lean_object* v_res_3166_; 
v_b_boxed_3165_ = lean_unbox(v_b_3156_);
v_res_3166_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__1(v_inst_3153_, v_R_3154_, v_a_3155_, v_b_boxed_3165_, v_c_3157_, v___y_3158_, v___y_3159_, v___y_3160_, v___y_3161_, v___y_3162_, v___y_3163_);
lean_dec(v___y_3163_);
lean_dec_ref(v___y_3162_);
lean_dec(v___y_3161_);
lean_dec_ref(v___y_3160_);
lean_dec(v___y_3159_);
lean_dec_ref(v___y_3158_);
return v_res_3166_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsTop_spec__0___redArg(lean_object* v_as_3167_, size_t v_sz_3168_, size_t v_i_3169_, uint8_t v_b_3170_, lean_object* v___y_3171_, lean_object* v___y_3172_){
_start:
{
uint8_t v_a_3175_; uint8_t v___x_3179_; 
v___x_3179_ = lean_usize_dec_lt(v_i_3169_, v_sz_3168_);
if (v___x_3179_ == 0)
{
lean_object* v___x_3180_; lean_object* v___x_3181_; 
v___x_3180_ = lean_box(v_b_3170_);
v___x_3181_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3181_, 0, v___x_3180_);
return v___x_3181_;
}
else
{
lean_object* v_a_3182_; lean_object* v_fvarId_3183_; lean_object* v___x_3184_; 
v_a_3182_ = lean_array_uget_borrowed(v_as_3167_, v_i_3169_);
v_fvarId_3183_ = lean_ctor_get(v_a_3182_, 0);
v___x_3184_ = l_Lean_Compiler_LCNF_UnreachableBranches_findVarValue___redArg(v_fvarId_3183_, v___y_3171_, v___y_3172_);
if (lean_ptr_tag(v___x_3184_) == 0)
{
lean_object* v_a_3185_; lean_object* v___x_3186_; uint8_t v___x_3187_; 
v_a_3185_ = lean_ctor_get(v___x_3184_, 0);
lean_inc(v_a_3185_);
lean_dec_ref_known(v___x_3184_, 1);
v___x_3186_ = lean_box(1);
v___x_3187_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_beq(v___x_3186_, v_a_3185_);
lean_dec(v_a_3185_);
if (v___x_3187_ == 0)
{
lean_object* v___f_3188_; lean_object* v___x_3189_; 
lean_inc(v_fvarId_3183_);
v___f_3188_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__0___redArg___lam__0), 3, 2);
lean_closure_set(v___f_3188_, 0, v_fvarId_3183_);
lean_closure_set(v___f_3188_, 1, v___x_3186_);
v___x_3189_ = l_Lean_Compiler_LCNF_UnreachableBranches_modifyAssignment___redArg(v___f_3188_, v___y_3171_, v___y_3172_);
if (lean_ptr_tag(v___x_3189_) == 0)
{
lean_dec_ref_known(v___x_3189_, 1);
v_a_3175_ = v___x_3179_;
goto v___jp_3174_;
}
else
{
lean_object* v_a_3190_; lean_object* v___x_3192_; uint8_t v_isShared_3193_; uint8_t v_isSharedCheck_3197_; 
v_a_3190_ = lean_ctor_get(v___x_3189_, 0);
v_isSharedCheck_3197_ = !lean_is_exclusive(v___x_3189_);
if (v_isSharedCheck_3197_ == 0)
{
v___x_3192_ = v___x_3189_;
v_isShared_3193_ = v_isSharedCheck_3197_;
goto v_resetjp_3191_;
}
else
{
lean_inc(v_a_3190_);
lean_dec(v___x_3189_);
v___x_3192_ = lean_box(0);
v_isShared_3193_ = v_isSharedCheck_3197_;
goto v_resetjp_3191_;
}
v_resetjp_3191_:
{
lean_object* v___x_3195_; 
if (v_isShared_3193_ == 0)
{
v___x_3195_ = v___x_3192_;
goto v_reusejp_3194_;
}
else
{
lean_object* v_reuseFailAlloc_3196_; 
v_reuseFailAlloc_3196_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3196_, 0, v_a_3190_);
v___x_3195_ = v_reuseFailAlloc_3196_;
goto v_reusejp_3194_;
}
v_reusejp_3194_:
{
return v___x_3195_;
}
}
}
}
else
{
v_a_3175_ = v_b_3170_;
goto v___jp_3174_;
}
}
else
{
lean_object* v_a_3198_; lean_object* v___x_3200_; uint8_t v_isShared_3201_; uint8_t v_isSharedCheck_3205_; 
v_a_3198_ = lean_ctor_get(v___x_3184_, 0);
v_isSharedCheck_3205_ = !lean_is_exclusive(v___x_3184_);
if (v_isSharedCheck_3205_ == 0)
{
v___x_3200_ = v___x_3184_;
v_isShared_3201_ = v_isSharedCheck_3205_;
goto v_resetjp_3199_;
}
else
{
lean_inc(v_a_3198_);
lean_dec(v___x_3184_);
v___x_3200_ = lean_box(0);
v_isShared_3201_ = v_isSharedCheck_3205_;
goto v_resetjp_3199_;
}
v_resetjp_3199_:
{
lean_object* v___x_3203_; 
if (v_isShared_3201_ == 0)
{
v___x_3203_ = v___x_3200_;
goto v_reusejp_3202_;
}
else
{
lean_object* v_reuseFailAlloc_3204_; 
v_reuseFailAlloc_3204_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3204_, 0, v_a_3198_);
v___x_3203_ = v_reuseFailAlloc_3204_;
goto v_reusejp_3202_;
}
v_reusejp_3202_:
{
return v___x_3203_;
}
}
}
}
v___jp_3174_:
{
size_t v___x_3176_; size_t v___x_3177_; 
v___x_3176_ = ((size_t)1ULL);
v___x_3177_ = lean_usize_add(v_i_3169_, v___x_3176_);
v_i_3169_ = v___x_3177_;
v_b_3170_ = v_a_3175_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsTop_spec__0___redArg___boxed(lean_object* v_as_3206_, lean_object* v_sz_3207_, lean_object* v_i_3208_, lean_object* v_b_3209_, lean_object* v___y_3210_, lean_object* v___y_3211_, lean_object* v___y_3212_){
_start:
{
size_t v_sz_boxed_3213_; size_t v_i_boxed_3214_; uint8_t v_b_boxed_3215_; lean_object* v_res_3216_; 
v_sz_boxed_3213_ = lean_unbox_usize(v_sz_3207_);
lean_dec(v_sz_3207_);
v_i_boxed_3214_ = lean_unbox_usize(v_i_3208_);
lean_dec(v_i_3208_);
v_b_boxed_3215_ = lean_unbox(v_b_3209_);
v_res_3216_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsTop_spec__0___redArg(v_as_3206_, v_sz_boxed_3213_, v_i_boxed_3214_, v_b_boxed_3215_, v___y_3210_, v___y_3211_);
lean_dec(v___y_3211_);
lean_dec_ref(v___y_3210_);
lean_dec_ref(v_as_3206_);
return v_res_3216_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsTop(lean_object* v_params_3217_, lean_object* v_a_3218_, lean_object* v_a_3219_, lean_object* v_a_3220_, lean_object* v_a_3221_, lean_object* v_a_3222_, lean_object* v_a_3223_){
_start:
{
uint8_t v_ret_3225_; size_t v_sz_3226_; size_t v___x_3227_; lean_object* v___x_3228_; 
v_ret_3225_ = 0;
v_sz_3226_ = lean_array_size(v_params_3217_);
v___x_3227_ = ((size_t)0ULL);
v___x_3228_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsTop_spec__0___redArg(v_params_3217_, v_sz_3226_, v___x_3227_, v_ret_3225_, v_a_3218_, v_a_3219_);
return v___x_3228_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsTop___boxed(lean_object* v_params_3229_, lean_object* v_a_3230_, lean_object* v_a_3231_, lean_object* v_a_3232_, lean_object* v_a_3233_, lean_object* v_a_3234_, lean_object* v_a_3235_, lean_object* v_a_3236_){
_start:
{
lean_object* v_res_3237_; 
v_res_3237_ = l_Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsTop(v_params_3229_, v_a_3230_, v_a_3231_, v_a_3232_, v_a_3233_, v_a_3234_, v_a_3235_);
lean_dec(v_a_3235_);
lean_dec_ref(v_a_3234_);
lean_dec(v_a_3233_);
lean_dec_ref(v_a_3232_);
lean_dec(v_a_3231_);
lean_dec_ref(v_a_3230_);
lean_dec_ref(v_params_3229_);
return v_res_3237_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsTop_spec__0(lean_object* v_as_3238_, size_t v_sz_3239_, size_t v_i_3240_, uint8_t v_b_3241_, lean_object* v___y_3242_, lean_object* v___y_3243_, lean_object* v___y_3244_, lean_object* v___y_3245_, lean_object* v___y_3246_, lean_object* v___y_3247_){
_start:
{
lean_object* v___x_3249_; 
v___x_3249_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsTop_spec__0___redArg(v_as_3238_, v_sz_3239_, v_i_3240_, v_b_3241_, v___y_3242_, v___y_3243_);
return v___x_3249_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsTop_spec__0___boxed(lean_object* v_as_3250_, lean_object* v_sz_3251_, lean_object* v_i_3252_, lean_object* v_b_3253_, lean_object* v___y_3254_, lean_object* v___y_3255_, lean_object* v___y_3256_, lean_object* v___y_3257_, lean_object* v___y_3258_, lean_object* v___y_3259_, lean_object* v___y_3260_){
_start:
{
size_t v_sz_boxed_3261_; size_t v_i_boxed_3262_; uint8_t v_b_boxed_3263_; lean_object* v_res_3264_; 
v_sz_boxed_3261_ = lean_unbox_usize(v_sz_3251_);
lean_dec(v_sz_3251_);
v_i_boxed_3262_ = lean_unbox_usize(v_i_3252_);
lean_dec(v_i_3252_);
v_b_boxed_3263_ = lean_unbox(v_b_3253_);
v_res_3264_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsTop_spec__0(v_as_3250_, v_sz_boxed_3261_, v_i_boxed_3262_, v_b_boxed_3263_, v___y_3254_, v___y_3255_, v___y_3256_, v___y_3257_, v___y_3258_, v___y_3259_);
lean_dec(v___y_3259_);
lean_dec_ref(v___y_3258_);
lean_dec(v___y_3257_);
lean_dec_ref(v___y_3256_);
lean_dec(v___y_3255_);
lean_dec_ref(v___y_3254_);
lean_dec_ref(v_as_3250_);
return v_res_3264_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams_spec__0___redArg(lean_object* v_as_3265_, size_t v_i_3266_, size_t v_stop_3267_, lean_object* v_b_3268_, lean_object* v___y_3269_, lean_object* v___y_3270_){
_start:
{
uint8_t v___x_3272_; 
v___x_3272_ = lean_usize_dec_eq(v_i_3266_, v_stop_3267_);
if (v___x_3272_ == 0)
{
lean_object* v___x_3273_; lean_object* v_fvarId_3274_; lean_object* v___x_3275_; 
v___x_3273_ = lean_array_uget_borrowed(v_as_3265_, v_i_3266_);
v_fvarId_3274_ = lean_ctor_get(v___x_3273_, 0);
lean_inc(v_fvarId_3274_);
v___x_3275_ = l_Lean_Compiler_LCNF_UnreachableBranches_resetVarAssignment___redArg(v_fvarId_3274_, v___y_3269_, v___y_3270_);
if (lean_ptr_tag(v___x_3275_) == 0)
{
lean_object* v_a_3276_; size_t v___x_3277_; size_t v___x_3278_; 
v_a_3276_ = lean_ctor_get(v___x_3275_, 0);
lean_inc(v_a_3276_);
lean_dec_ref_known(v___x_3275_, 1);
v___x_3277_ = ((size_t)1ULL);
v___x_3278_ = lean_usize_add(v_i_3266_, v___x_3277_);
v_i_3266_ = v___x_3278_;
v_b_3268_ = v_a_3276_;
goto _start;
}
else
{
return v___x_3275_;
}
}
else
{
lean_object* v___x_3280_; 
v___x_3280_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3280_, 0, v_b_3268_);
return v___x_3280_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams_spec__0___redArg___boxed(lean_object* v_as_3281_, lean_object* v_i_3282_, lean_object* v_stop_3283_, lean_object* v_b_3284_, lean_object* v___y_3285_, lean_object* v___y_3286_, lean_object* v___y_3287_){
_start:
{
size_t v_i_boxed_3288_; size_t v_stop_boxed_3289_; lean_object* v_res_3290_; 
v_i_boxed_3288_ = lean_unbox_usize(v_i_3282_);
lean_dec(v_i_3282_);
v_stop_boxed_3289_ = lean_unbox_usize(v_stop_3283_);
lean_dec(v_stop_3283_);
v_res_3290_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams_spec__0___redArg(v_as_3281_, v_i_boxed_3288_, v_stop_boxed_3289_, v_b_3284_, v___y_3285_, v___y_3286_);
lean_dec(v___y_3286_);
lean_dec_ref(v___y_3285_);
lean_dec_ref(v_as_3281_);
return v_res_3290_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams(lean_object* v_x_3291_, lean_object* v_a_3292_, lean_object* v_a_3293_, lean_object* v_a_3294_, lean_object* v_a_3295_, lean_object* v_a_3296_, lean_object* v_a_3297_){
_start:
{
lean_object* v_decl_3300_; lean_object* v_k_3301_; lean_object* v___y_3302_; lean_object* v___y_3303_; lean_object* v___y_3304_; lean_object* v___y_3305_; lean_object* v___y_3306_; lean_object* v___y_3307_; 
switch(lean_ptr_tag(v_x_3291_))
{
case 0:
{
lean_object* v_k_3318_; 
v_k_3318_ = lean_ctor_get(v_x_3291_, 1);
lean_inc_ref(v_k_3318_);
lean_dec_ref_known(v_x_3291_, 2);
v_x_3291_ = v_k_3318_;
goto _start;
}
case 3:
{
lean_object* v___x_3320_; lean_object* v___x_3321_; 
lean_dec_ref_known(v_x_3291_, 2);
v___x_3320_ = lean_box(0);
v___x_3321_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3321_, 0, v___x_3320_);
return v___x_3321_;
}
case 4:
{
lean_object* v_cases_3322_; lean_object* v___x_3324_; uint8_t v_isShared_3325_; uint8_t v_isSharedCheck_3337_; 
v_cases_3322_ = lean_ctor_get(v_x_3291_, 0);
v_isSharedCheck_3337_ = !lean_is_exclusive(v_x_3291_);
if (v_isSharedCheck_3337_ == 0)
{
v___x_3324_ = v_x_3291_;
v_isShared_3325_ = v_isSharedCheck_3337_;
goto v_resetjp_3323_;
}
else
{
lean_inc(v_cases_3322_);
lean_dec(v_x_3291_);
v___x_3324_ = lean_box(0);
v_isShared_3325_ = v_isSharedCheck_3337_;
goto v_resetjp_3323_;
}
v_resetjp_3323_:
{
lean_object* v_alts_3326_; lean_object* v___x_3327_; lean_object* v___x_3328_; lean_object* v___x_3329_; uint8_t v___x_3330_; 
v_alts_3326_ = lean_ctor_get(v_cases_3322_, 3);
lean_inc_ref(v_alts_3326_);
lean_dec_ref(v_cases_3322_);
v___x_3327_ = lean_unsigned_to_nat(0u);
v___x_3328_ = lean_array_get_size(v_alts_3326_);
v___x_3329_ = lean_box(0);
v___x_3330_ = lean_nat_dec_lt(v___x_3327_, v___x_3328_);
if (v___x_3330_ == 0)
{
lean_object* v___x_3332_; 
lean_dec_ref(v_alts_3326_);
if (v_isShared_3325_ == 0)
{
lean_ctor_set_tag(v___x_3324_, 0);
lean_ctor_set(v___x_3324_, 0, v___x_3329_);
v___x_3332_ = v___x_3324_;
goto v_reusejp_3331_;
}
else
{
lean_object* v_reuseFailAlloc_3333_; 
v_reuseFailAlloc_3333_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3333_, 0, v___x_3329_);
v___x_3332_ = v_reuseFailAlloc_3333_;
goto v_reusejp_3331_;
}
v_reusejp_3331_:
{
return v___x_3332_;
}
}
else
{
size_t v___x_3334_; size_t v___x_3335_; lean_object* v___x_3336_; 
lean_del_object(v___x_3324_);
v___x_3334_ = ((size_t)0ULL);
v___x_3335_ = lean_usize_of_nat(v___x_3328_);
v___x_3336_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams_spec__1(v_alts_3326_, v___x_3334_, v___x_3335_, v___x_3329_, v_a_3292_, v_a_3293_, v_a_3294_, v_a_3295_, v_a_3296_, v_a_3297_);
lean_dec_ref(v_alts_3326_);
return v___x_3336_;
}
}
}
case 5:
{
lean_object* v___x_3339_; uint8_t v_isShared_3340_; uint8_t v_isSharedCheck_3345_; 
v_isSharedCheck_3345_ = !lean_is_exclusive(v_x_3291_);
if (v_isSharedCheck_3345_ == 0)
{
lean_object* v_unused_3346_; 
v_unused_3346_ = lean_ctor_get(v_x_3291_, 0);
lean_dec(v_unused_3346_);
v___x_3339_ = v_x_3291_;
v_isShared_3340_ = v_isSharedCheck_3345_;
goto v_resetjp_3338_;
}
else
{
lean_dec(v_x_3291_);
v___x_3339_ = lean_box(0);
v_isShared_3340_ = v_isSharedCheck_3345_;
goto v_resetjp_3338_;
}
v_resetjp_3338_:
{
lean_object* v___x_3341_; lean_object* v___x_3343_; 
v___x_3341_ = lean_box(0);
if (v_isShared_3340_ == 0)
{
lean_ctor_set_tag(v___x_3339_, 0);
lean_ctor_set(v___x_3339_, 0, v___x_3341_);
v___x_3343_ = v___x_3339_;
goto v_reusejp_3342_;
}
else
{
lean_object* v_reuseFailAlloc_3344_; 
v_reuseFailAlloc_3344_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3344_, 0, v___x_3341_);
v___x_3343_ = v_reuseFailAlloc_3344_;
goto v_reusejp_3342_;
}
v_reusejp_3342_:
{
return v___x_3343_;
}
}
}
case 6:
{
lean_object* v___x_3348_; uint8_t v_isShared_3349_; uint8_t v_isSharedCheck_3354_; 
v_isSharedCheck_3354_ = !lean_is_exclusive(v_x_3291_);
if (v_isSharedCheck_3354_ == 0)
{
lean_object* v_unused_3355_; 
v_unused_3355_ = lean_ctor_get(v_x_3291_, 0);
lean_dec(v_unused_3355_);
v___x_3348_ = v_x_3291_;
v_isShared_3349_ = v_isSharedCheck_3354_;
goto v_resetjp_3347_;
}
else
{
lean_dec(v_x_3291_);
v___x_3348_ = lean_box(0);
v_isShared_3349_ = v_isSharedCheck_3354_;
goto v_resetjp_3347_;
}
v_resetjp_3347_:
{
lean_object* v___x_3350_; lean_object* v___x_3352_; 
v___x_3350_ = lean_box(0);
if (v_isShared_3349_ == 0)
{
lean_ctor_set_tag(v___x_3348_, 0);
lean_ctor_set(v___x_3348_, 0, v___x_3350_);
v___x_3352_ = v___x_3348_;
goto v_reusejp_3351_;
}
else
{
lean_object* v_reuseFailAlloc_3353_; 
v_reuseFailAlloc_3353_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3353_, 0, v___x_3350_);
v___x_3352_ = v_reuseFailAlloc_3353_;
goto v_reusejp_3351_;
}
v_reusejp_3351_:
{
return v___x_3352_;
}
}
}
default: 
{
lean_object* v_decl_3356_; lean_object* v_k_3357_; 
v_decl_3356_ = lean_ctor_get(v_x_3291_, 0);
lean_inc_ref(v_decl_3356_);
v_k_3357_ = lean_ctor_get(v_x_3291_, 1);
lean_inc_ref(v_k_3357_);
lean_dec_ref(v_x_3291_);
v_decl_3300_ = v_decl_3356_;
v_k_3301_ = v_k_3357_;
v___y_3302_ = v_a_3292_;
v___y_3303_ = v_a_3293_;
v___y_3304_ = v_a_3294_;
v___y_3305_ = v_a_3295_;
v___y_3306_ = v_a_3296_;
v___y_3307_ = v_a_3297_;
goto v___jp_3299_;
}
}
v___jp_3299_:
{
lean_object* v_params_3308_; lean_object* v___x_3309_; lean_object* v___x_3310_; uint8_t v___x_3311_; 
v_params_3308_ = lean_ctor_get(v_decl_3300_, 2);
lean_inc_ref(v_params_3308_);
lean_dec_ref(v_decl_3300_);
v___x_3309_ = lean_unsigned_to_nat(0u);
v___x_3310_ = lean_array_get_size(v_params_3308_);
v___x_3311_ = lean_nat_dec_lt(v___x_3309_, v___x_3310_);
if (v___x_3311_ == 0)
{
lean_dec_ref(v_params_3308_);
v_x_3291_ = v_k_3301_;
v_a_3292_ = v___y_3302_;
v_a_3293_ = v___y_3303_;
v_a_3294_ = v___y_3304_;
v_a_3295_ = v___y_3305_;
v_a_3296_ = v___y_3306_;
v_a_3297_ = v___y_3307_;
goto _start;
}
else
{
lean_object* v___x_3313_; size_t v___x_3314_; size_t v___x_3315_; lean_object* v___x_3316_; 
v___x_3313_ = lean_box(0);
v___x_3314_ = ((size_t)0ULL);
v___x_3315_ = lean_usize_of_nat(v___x_3310_);
v___x_3316_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams_spec__0___redArg(v_params_3308_, v___x_3314_, v___x_3315_, v___x_3313_, v___y_3302_, v___y_3303_);
lean_dec_ref(v_params_3308_);
if (lean_ptr_tag(v___x_3316_) == 0)
{
lean_dec_ref_known(v___x_3316_, 1);
v_x_3291_ = v_k_3301_;
v_a_3292_ = v___y_3302_;
v_a_3293_ = v___y_3303_;
v_a_3294_ = v___y_3304_;
v_a_3295_ = v___y_3305_;
v_a_3296_ = v___y_3306_;
v_a_3297_ = v___y_3307_;
goto _start;
}
else
{
lean_dec_ref(v_k_3301_);
return v___x_3316_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams_spec__1(lean_object* v_as_3358_, size_t v_i_3359_, size_t v_stop_3360_, lean_object* v_b_3361_, lean_object* v___y_3362_, lean_object* v___y_3363_, lean_object* v___y_3364_, lean_object* v___y_3365_, lean_object* v___y_3366_, lean_object* v___y_3367_){
_start:
{
lean_object* v___y_3370_; uint8_t v___x_3376_; 
v___x_3376_ = lean_usize_dec_eq(v_i_3359_, v_stop_3360_);
if (v___x_3376_ == 0)
{
lean_object* v___x_3377_; 
v___x_3377_ = lean_array_uget_borrowed(v_as_3358_, v_i_3359_);
switch(lean_obj_tag(v___x_3377_))
{
case 0:
{
lean_object* v_code_3378_; 
v_code_3378_ = lean_ctor_get(v___x_3377_, 2);
lean_inc_ref(v_code_3378_);
v___y_3370_ = v_code_3378_;
goto v___jp_3369_;
}
case 1:
{
lean_object* v_code_3379_; 
v_code_3379_ = lean_ctor_get(v___x_3377_, 1);
lean_inc_ref(v_code_3379_);
v___y_3370_ = v_code_3379_;
goto v___jp_3369_;
}
default: 
{
lean_object* v_code_3380_; 
v_code_3380_ = lean_ctor_get(v___x_3377_, 0);
lean_inc_ref(v_code_3380_);
v___y_3370_ = v_code_3380_;
goto v___jp_3369_;
}
}
}
else
{
lean_object* v___x_3381_; 
v___x_3381_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3381_, 0, v_b_3361_);
return v___x_3381_;
}
v___jp_3369_:
{
lean_object* v___x_3371_; 
v___x_3371_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams(v___y_3370_, v___y_3362_, v___y_3363_, v___y_3364_, v___y_3365_, v___y_3366_, v___y_3367_);
if (lean_ptr_tag(v___x_3371_) == 0)
{
lean_object* v_a_3372_; size_t v___x_3373_; size_t v___x_3374_; 
v_a_3372_ = lean_ctor_get(v___x_3371_, 0);
lean_inc(v_a_3372_);
lean_dec_ref_known(v___x_3371_, 1);
v___x_3373_ = ((size_t)1ULL);
v___x_3374_ = lean_usize_add(v_i_3359_, v___x_3373_);
v_i_3359_ = v___x_3374_;
v_b_3361_ = v_a_3372_;
goto _start;
}
else
{
return v___x_3371_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams_spec__1___boxed(lean_object* v_as_3382_, lean_object* v_i_3383_, lean_object* v_stop_3384_, lean_object* v_b_3385_, lean_object* v___y_3386_, lean_object* v___y_3387_, lean_object* v___y_3388_, lean_object* v___y_3389_, lean_object* v___y_3390_, lean_object* v___y_3391_, lean_object* v___y_3392_){
_start:
{
size_t v_i_boxed_3393_; size_t v_stop_boxed_3394_; lean_object* v_res_3395_; 
v_i_boxed_3393_ = lean_unbox_usize(v_i_3383_);
lean_dec(v_i_3383_);
v_stop_boxed_3394_ = lean_unbox_usize(v_stop_3384_);
lean_dec(v_stop_3384_);
v_res_3395_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams_spec__1(v_as_3382_, v_i_boxed_3393_, v_stop_boxed_3394_, v_b_3385_, v___y_3386_, v___y_3387_, v___y_3388_, v___y_3389_, v___y_3390_, v___y_3391_);
lean_dec(v___y_3391_);
lean_dec_ref(v___y_3390_);
lean_dec(v___y_3389_);
lean_dec_ref(v___y_3388_);
lean_dec(v___y_3387_);
lean_dec_ref(v___y_3386_);
lean_dec_ref(v_as_3382_);
return v_res_3395_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams___boxed(lean_object* v_x_3396_, lean_object* v_a_3397_, lean_object* v_a_3398_, lean_object* v_a_3399_, lean_object* v_a_3400_, lean_object* v_a_3401_, lean_object* v_a_3402_, lean_object* v_a_3403_){
_start:
{
lean_object* v_res_3404_; 
v_res_3404_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams(v_x_3396_, v_a_3397_, v_a_3398_, v_a_3399_, v_a_3400_, v_a_3401_, v_a_3402_);
lean_dec(v_a_3402_);
lean_dec_ref(v_a_3401_);
lean_dec(v_a_3400_);
lean_dec_ref(v_a_3399_);
lean_dec(v_a_3398_);
lean_dec_ref(v_a_3397_);
return v_res_3404_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams_spec__0(lean_object* v_as_3405_, size_t v_i_3406_, size_t v_stop_3407_, lean_object* v_b_3408_, lean_object* v___y_3409_, lean_object* v___y_3410_, lean_object* v___y_3411_, lean_object* v___y_3412_, lean_object* v___y_3413_, lean_object* v___y_3414_){
_start:
{
lean_object* v___x_3416_; 
v___x_3416_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams_spec__0___redArg(v_as_3405_, v_i_3406_, v_stop_3407_, v_b_3408_, v___y_3409_, v___y_3410_);
return v___x_3416_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams_spec__0___boxed(lean_object* v_as_3417_, lean_object* v_i_3418_, lean_object* v_stop_3419_, lean_object* v_b_3420_, lean_object* v___y_3421_, lean_object* v___y_3422_, lean_object* v___y_3423_, lean_object* v___y_3424_, lean_object* v___y_3425_, lean_object* v___y_3426_, lean_object* v___y_3427_){
_start:
{
size_t v_i_boxed_3428_; size_t v_stop_boxed_3429_; lean_object* v_res_3430_; 
v_i_boxed_3428_ = lean_unbox_usize(v_i_3418_);
lean_dec(v_i_3418_);
v_stop_boxed_3429_ = lean_unbox_usize(v_stop_3419_);
lean_dec(v_stop_3419_);
v_res_3430_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams_spec__0(v_as_3417_, v_i_boxed_3428_, v_stop_boxed_3429_, v_b_3420_, v___y_3421_, v___y_3422_, v___y_3423_, v___y_3424_, v___y_3425_, v___y_3426_);
lean_dec(v___y_3426_);
lean_dec_ref(v___y_3425_);
lean_dec(v___y_3424_);
lean_dec_ref(v___y_3423_);
lean_dec(v___y_3422_);
lean_dec_ref(v___y_3421_);
lean_dec_ref(v_as_3417_);
return v_res_3430_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__0___redArg(lean_object* v_a_3431_, lean_object* v_b_3432_){
_start:
{
lean_object* v_array_3433_; lean_object* v_start_3434_; lean_object* v_stop_3435_; lean_object* v___x_3437_; uint8_t v_isShared_3438_; uint8_t v_isSharedCheck_3448_; 
v_array_3433_ = lean_ctor_get(v_a_3431_, 0);
v_start_3434_ = lean_ctor_get(v_a_3431_, 1);
v_stop_3435_ = lean_ctor_get(v_a_3431_, 2);
v_isSharedCheck_3448_ = !lean_is_exclusive(v_a_3431_);
if (v_isSharedCheck_3448_ == 0)
{
v___x_3437_ = v_a_3431_;
v_isShared_3438_ = v_isSharedCheck_3448_;
goto v_resetjp_3436_;
}
else
{
lean_inc(v_stop_3435_);
lean_inc(v_start_3434_);
lean_inc(v_array_3433_);
lean_dec(v_a_3431_);
v___x_3437_ = lean_box(0);
v_isShared_3438_ = v_isSharedCheck_3448_;
goto v_resetjp_3436_;
}
v_resetjp_3436_:
{
uint8_t v___x_3439_; 
v___x_3439_ = lean_nat_dec_lt(v_start_3434_, v_stop_3435_);
if (v___x_3439_ == 0)
{
lean_del_object(v___x_3437_);
lean_dec(v_stop_3435_);
lean_dec(v_start_3434_);
lean_dec_ref(v_array_3433_);
return v_b_3432_;
}
else
{
lean_object* v___x_3440_; lean_object* v___x_3441_; lean_object* v___x_3443_; 
v___x_3440_ = lean_unsigned_to_nat(1u);
v___x_3441_ = lean_nat_add(v_start_3434_, v___x_3440_);
lean_inc_ref(v_array_3433_);
if (v_isShared_3438_ == 0)
{
lean_ctor_set(v___x_3437_, 1, v___x_3441_);
v___x_3443_ = v___x_3437_;
goto v_reusejp_3442_;
}
else
{
lean_object* v_reuseFailAlloc_3447_; 
v_reuseFailAlloc_3447_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3447_, 0, v_array_3433_);
lean_ctor_set(v_reuseFailAlloc_3447_, 1, v___x_3441_);
lean_ctor_set(v_reuseFailAlloc_3447_, 2, v_stop_3435_);
v___x_3443_ = v_reuseFailAlloc_3447_;
goto v_reusejp_3442_;
}
v_reusejp_3442_:
{
lean_object* v___x_3444_; lean_object* v___x_3445_; 
v___x_3444_ = lean_array_fget(v_array_3433_, v_start_3434_);
lean_dec(v_start_3434_);
lean_dec_ref(v_array_3433_);
v___x_3445_ = lean_array_push(v_b_3432_, v___x_3444_);
v_a_3431_ = v___x_3443_;
v_b_3432_ = v___x_3445_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__1___redArg(size_t v_sz_3449_, size_t v_i_3450_, lean_object* v_bs_3451_, lean_object* v___y_3452_, lean_object* v___y_3453_){
_start:
{
uint8_t v___x_3455_; 
v___x_3455_ = lean_usize_dec_lt(v_i_3450_, v_sz_3449_);
if (v___x_3455_ == 0)
{
lean_object* v___x_3456_; 
v___x_3456_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3456_, 0, v_bs_3451_);
return v___x_3456_;
}
else
{
lean_object* v_v_3457_; lean_object* v___x_3458_; lean_object* v_bs_x27_3459_; lean_object* v___x_3460_; 
v_v_3457_ = lean_array_uget(v_bs_3451_, v_i_3450_);
v___x_3458_ = lean_unsigned_to_nat(0u);
v_bs_x27_3459_ = lean_array_uset(v_bs_3451_, v_i_3450_, v___x_3458_);
v___x_3460_ = l_Lean_Compiler_LCNF_UnreachableBranches_findArgValue___redArg(v_v_3457_, v___y_3452_, v___y_3453_);
lean_dec(v_v_3457_);
if (lean_ptr_tag(v___x_3460_) == 0)
{
lean_object* v_a_3461_; size_t v___x_3462_; size_t v___x_3463_; lean_object* v___x_3464_; 
v_a_3461_ = lean_ctor_get(v___x_3460_, 0);
lean_inc(v_a_3461_);
lean_dec_ref_known(v___x_3460_, 1);
v___x_3462_ = ((size_t)1ULL);
v___x_3463_ = lean_usize_add(v_i_3450_, v___x_3462_);
v___x_3464_ = lean_array_uset(v_bs_x27_3459_, v_i_3450_, v_a_3461_);
v_i_3450_ = v___x_3463_;
v_bs_3451_ = v___x_3464_;
goto _start;
}
else
{
lean_object* v_a_3466_; lean_object* v___x_3468_; uint8_t v_isShared_3469_; uint8_t v_isSharedCheck_3473_; 
lean_dec_ref(v_bs_x27_3459_);
v_a_3466_ = lean_ctor_get(v___x_3460_, 0);
v_isSharedCheck_3473_ = !lean_is_exclusive(v___x_3460_);
if (v_isSharedCheck_3473_ == 0)
{
v___x_3468_ = v___x_3460_;
v_isShared_3469_ = v_isSharedCheck_3473_;
goto v_resetjp_3467_;
}
else
{
lean_inc(v_a_3466_);
lean_dec(v___x_3460_);
v___x_3468_ = lean_box(0);
v_isShared_3469_ = v_isSharedCheck_3473_;
goto v_resetjp_3467_;
}
v_resetjp_3467_:
{
lean_object* v___x_3471_; 
if (v_isShared_3469_ == 0)
{
v___x_3471_ = v___x_3468_;
goto v_reusejp_3470_;
}
else
{
lean_object* v_reuseFailAlloc_3472_; 
v_reuseFailAlloc_3472_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3472_, 0, v_a_3466_);
v___x_3471_ = v_reuseFailAlloc_3472_;
goto v_reusejp_3470_;
}
v_reusejp_3470_:
{
return v___x_3471_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__1___redArg___boxed(lean_object* v_sz_3474_, lean_object* v_i_3475_, lean_object* v_bs_3476_, lean_object* v___y_3477_, lean_object* v___y_3478_, lean_object* v___y_3479_){
_start:
{
size_t v_sz_boxed_3480_; size_t v_i_boxed_3481_; lean_object* v_res_3482_; 
v_sz_boxed_3480_ = lean_unbox_usize(v_sz_3474_);
lean_dec(v_sz_3474_);
v_i_boxed_3481_ = lean_unbox_usize(v_i_3475_);
lean_dec(v_i_3475_);
v_res_3482_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__1___redArg(v_sz_boxed_3480_, v_i_boxed_3481_, v_bs_3476_, v___y_3477_, v___y_3478_);
lean_dec(v___y_3478_);
lean_dec_ref(v___y_3477_);
return v_res_3482_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__7___redArg(lean_object* v_as_3483_, size_t v_i_3484_, size_t v_stop_3485_, lean_object* v_b_3486_, lean_object* v___y_3487_, lean_object* v___y_3488_, lean_object* v___y_3489_){
_start:
{
uint8_t v___x_3491_; 
v___x_3491_ = lean_usize_dec_eq(v_i_3484_, v_stop_3485_);
if (v___x_3491_ == 0)
{
lean_object* v___x_3492_; lean_object* v_fvarId_3493_; lean_object* v___x_3494_; lean_object* v___x_3495_; 
v___x_3492_ = lean_array_uget_borrowed(v_as_3483_, v_i_3484_);
v_fvarId_3493_ = lean_ctor_get(v___x_3492_, 0);
v___x_3494_ = lean_box(1);
lean_inc(v_fvarId_3493_);
v___x_3495_ = l_Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment___redArg(v_fvarId_3493_, v___x_3494_, v___y_3487_, v___y_3488_, v___y_3489_);
if (lean_ptr_tag(v___x_3495_) == 0)
{
lean_object* v_a_3496_; size_t v___x_3497_; size_t v___x_3498_; 
v_a_3496_ = lean_ctor_get(v___x_3495_, 0);
lean_inc(v_a_3496_);
lean_dec_ref_known(v___x_3495_, 1);
v___x_3497_ = ((size_t)1ULL);
v___x_3498_ = lean_usize_add(v_i_3484_, v___x_3497_);
v_i_3484_ = v___x_3498_;
v_b_3486_ = v_a_3496_;
goto _start;
}
else
{
return v___x_3495_;
}
}
else
{
lean_object* v___x_3500_; 
v___x_3500_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3500_, 0, v_b_3486_);
return v___x_3500_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__7___redArg___boxed(lean_object* v_as_3501_, lean_object* v_i_3502_, lean_object* v_stop_3503_, lean_object* v_b_3504_, lean_object* v___y_3505_, lean_object* v___y_3506_, lean_object* v___y_3507_, lean_object* v___y_3508_){
_start:
{
size_t v_i_boxed_3509_; size_t v_stop_boxed_3510_; lean_object* v_res_3511_; 
v_i_boxed_3509_ = lean_unbox_usize(v_i_3502_);
lean_dec(v_i_3502_);
v_stop_boxed_3510_ = lean_unbox_usize(v_stop_3503_);
lean_dec(v_stop_3503_);
v_res_3511_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__7___redArg(v_as_3501_, v_i_boxed_3509_, v_stop_boxed_3510_, v_b_3504_, v___y_3505_, v___y_3506_, v___y_3507_);
lean_dec(v___y_3507_);
lean_dec(v___y_3506_);
lean_dec_ref(v___y_3505_);
lean_dec_ref(v_as_3501_);
return v_res_3511_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__6___redArg(lean_object* v_as_3512_, size_t v_i_3513_, size_t v_stop_3514_, lean_object* v_b_3515_, lean_object* v___y_3516_, lean_object* v___y_3517_, lean_object* v___y_3518_){
_start:
{
uint8_t v___x_3520_; 
v___x_3520_ = lean_usize_dec_eq(v_i_3513_, v_stop_3514_);
if (v___x_3520_ == 0)
{
lean_object* v___x_3521_; lean_object* v_fst_3522_; lean_object* v_snd_3523_; lean_object* v_fvarId_3524_; lean_object* v___x_3525_; 
v___x_3521_ = lean_array_uget_borrowed(v_as_3512_, v_i_3513_);
v_fst_3522_ = lean_ctor_get(v___x_3521_, 0);
v_snd_3523_ = lean_ctor_get(v___x_3521_, 1);
v_fvarId_3524_ = lean_ctor_get(v_fst_3522_, 0);
lean_inc(v_snd_3523_);
lean_inc(v_fvarId_3524_);
v___x_3525_ = l_Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment___redArg(v_fvarId_3524_, v_snd_3523_, v___y_3516_, v___y_3517_, v___y_3518_);
if (lean_ptr_tag(v___x_3525_) == 0)
{
lean_object* v_a_3526_; size_t v___x_3527_; size_t v___x_3528_; 
v_a_3526_ = lean_ctor_get(v___x_3525_, 0);
lean_inc(v_a_3526_);
lean_dec_ref_known(v___x_3525_, 1);
v___x_3527_ = ((size_t)1ULL);
v___x_3528_ = lean_usize_add(v_i_3513_, v___x_3527_);
v_i_3513_ = v___x_3528_;
v_b_3515_ = v_a_3526_;
goto _start;
}
else
{
return v___x_3525_;
}
}
else
{
lean_object* v___x_3530_; 
v___x_3530_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3530_, 0, v_b_3515_);
return v___x_3530_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__6___redArg___boxed(lean_object* v_as_3531_, lean_object* v_i_3532_, lean_object* v_stop_3533_, lean_object* v_b_3534_, lean_object* v___y_3535_, lean_object* v___y_3536_, lean_object* v___y_3537_, lean_object* v___y_3538_){
_start:
{
size_t v_i_boxed_3539_; size_t v_stop_boxed_3540_; lean_object* v_res_3541_; 
v_i_boxed_3539_ = lean_unbox_usize(v_i_3532_);
lean_dec(v_i_3532_);
v_stop_boxed_3540_ = lean_unbox_usize(v_stop_3533_);
lean_dec(v_stop_3533_);
v_res_3541_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__6___redArg(v_as_3531_, v_i_boxed_3539_, v_stop_boxed_3540_, v_b_3534_, v___y_3535_, v___y_3536_, v___y_3537_);
lean_dec(v___y_3537_);
lean_dec(v___y_3536_);
lean_dec_ref(v___y_3535_);
lean_dec_ref(v_as_3531_);
return v_res_3541_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__2(lean_object* v_as_3544_, size_t v_i_3545_, size_t v_stop_3546_, lean_object* v_b_3547_, lean_object* v___y_3548_, lean_object* v___y_3549_, lean_object* v___y_3550_, lean_object* v___y_3551_, lean_object* v___y_3552_, lean_object* v___y_3553_){
_start:
{
uint8_t v___x_3555_; 
v___x_3555_ = lean_usize_dec_eq(v_i_3545_, v_stop_3546_);
if (v___x_3555_ == 0)
{
lean_object* v___x_3556_; lean_object* v___x_3557_; 
v___x_3556_ = lean_array_uget_borrowed(v_as_3544_, v_i_3545_);
v___x_3557_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_handleFunArg(v___x_3556_, v___y_3548_, v___y_3549_, v___y_3550_, v___y_3551_, v___y_3552_, v___y_3553_);
if (lean_ptr_tag(v___x_3557_) == 0)
{
lean_object* v_a_3558_; size_t v___x_3559_; size_t v___x_3560_; 
v_a_3558_ = lean_ctor_get(v___x_3557_, 0);
lean_inc(v_a_3558_);
lean_dec_ref_known(v___x_3557_, 1);
v___x_3559_ = ((size_t)1ULL);
v___x_3560_ = lean_usize_add(v_i_3545_, v___x_3559_);
v_i_3545_ = v___x_3560_;
v_b_3547_ = v_a_3558_;
goto _start;
}
else
{
return v___x_3557_;
}
}
else
{
lean_object* v___x_3562_; 
v___x_3562_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3562_, 0, v_b_3547_);
return v___x_3562_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue(lean_object* v_letVal_3563_, lean_object* v_a_3564_, lean_object* v_a_3565_, lean_object* v_a_3566_, lean_object* v_a_3567_, lean_object* v_a_3568_, lean_object* v_a_3569_){
_start:
{
switch(lean_obj_tag(v_letVal_3563_))
{
case 0:
{
lean_object* v_value_3577_; lean_object* v___x_3579_; uint8_t v_isShared_3580_; uint8_t v_isSharedCheck_3585_; 
v_value_3577_ = lean_ctor_get(v_letVal_3563_, 0);
v_isSharedCheck_3585_ = !lean_is_exclusive(v_letVal_3563_);
if (v_isSharedCheck_3585_ == 0)
{
v___x_3579_ = v_letVal_3563_;
v_isShared_3580_ = v_isSharedCheck_3585_;
goto v_resetjp_3578_;
}
else
{
lean_inc(v_value_3577_);
lean_dec(v_letVal_3563_);
v___x_3579_ = lean_box(0);
v_isShared_3580_ = v_isSharedCheck_3585_;
goto v_resetjp_3578_;
}
v_resetjp_3578_:
{
lean_object* v___x_3581_; lean_object* v___x_3583_; 
v___x_3581_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_ofLCNFLit(v_value_3577_);
lean_dec_ref(v_value_3577_);
if (v_isShared_3580_ == 0)
{
lean_ctor_set(v___x_3579_, 0, v___x_3581_);
v___x_3583_ = v___x_3579_;
goto v_reusejp_3582_;
}
else
{
lean_object* v_reuseFailAlloc_3584_; 
v_reuseFailAlloc_3584_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3584_, 0, v___x_3581_);
v___x_3583_ = v_reuseFailAlloc_3584_;
goto v_reusejp_3582_;
}
v_reusejp_3582_:
{
return v___x_3583_;
}
}
}
case 1:
{
lean_object* v___x_3586_; lean_object* v___x_3587_; 
v___x_3586_ = lean_box(1);
v___x_3587_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3587_, 0, v___x_3586_);
return v___x_3587_;
}
case 2:
{
lean_object* v_idx_3588_; lean_object* v_struct_3589_; lean_object* v___x_3590_; lean_object* v_env_3591_; lean_object* v___x_3592_; 
v_idx_3588_ = lean_ctor_get(v_letVal_3563_, 1);
lean_inc(v_idx_3588_);
v_struct_3589_ = lean_ctor_get(v_letVal_3563_, 2);
lean_inc(v_struct_3589_);
lean_dec_ref_known(v_letVal_3563_, 3);
v___x_3590_ = lean_st_ref_get(v_a_3569_);
v_env_3591_ = lean_ctor_get(v___x_3590_, 0);
lean_inc_ref(v_env_3591_);
lean_dec(v___x_3590_);
v___x_3592_ = l_Lean_Compiler_LCNF_UnreachableBranches_findVarValue___redArg(v_struct_3589_, v_a_3564_, v_a_3565_);
lean_dec(v_struct_3589_);
if (lean_ptr_tag(v___x_3592_) == 0)
{
lean_object* v_a_3593_; lean_object* v___x_3595_; uint8_t v_isShared_3596_; uint8_t v_isSharedCheck_3601_; 
v_a_3593_ = lean_ctor_get(v___x_3592_, 0);
v_isSharedCheck_3601_ = !lean_is_exclusive(v___x_3592_);
if (v_isSharedCheck_3601_ == 0)
{
v___x_3595_ = v___x_3592_;
v_isShared_3596_ = v_isSharedCheck_3601_;
goto v_resetjp_3594_;
}
else
{
lean_inc(v_a_3593_);
lean_dec(v___x_3592_);
v___x_3595_ = lean_box(0);
v_isShared_3596_ = v_isSharedCheck_3601_;
goto v_resetjp_3594_;
}
v_resetjp_3594_:
{
lean_object* v___x_3597_; lean_object* v___x_3599_; 
v___x_3597_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_proj(v_env_3591_, v_a_3593_, v_idx_3588_);
lean_dec(v_idx_3588_);
lean_dec(v_a_3593_);
lean_dec_ref(v_env_3591_);
if (v_isShared_3596_ == 0)
{
lean_ctor_set(v___x_3595_, 0, v___x_3597_);
v___x_3599_ = v___x_3595_;
goto v_reusejp_3598_;
}
else
{
lean_object* v_reuseFailAlloc_3600_; 
v_reuseFailAlloc_3600_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3600_, 0, v___x_3597_);
v___x_3599_ = v_reuseFailAlloc_3600_;
goto v_reusejp_3598_;
}
v_reusejp_3598_:
{
return v___x_3599_;
}
}
}
else
{
lean_dec_ref(v_env_3591_);
lean_dec(v_idx_3588_);
return v___x_3592_;
}
}
case 3:
{
lean_object* v_declName_3602_; lean_object* v_args_3603_; lean_object* v___x_3604_; lean_object* v_env_3605_; lean_object* v___x_3606_; lean_object* v_numFields_3608_; lean_object* v_lower_3609_; lean_object* v_upper_3610_; lean_object* v___x_3638_; uint8_t v___x_3706_; 
v_declName_3602_ = lean_ctor_get(v_letVal_3563_, 0);
lean_inc(v_declName_3602_);
v_args_3603_ = lean_ctor_get(v_letVal_3563_, 2);
lean_inc_ref(v_args_3603_);
lean_dec_ref_known(v_letVal_3563_, 3);
v___x_3604_ = lean_st_ref_get(v_a_3569_);
v_env_3605_ = lean_ctor_get(v___x_3604_, 0);
lean_inc_ref(v_env_3605_);
lean_dec(v___x_3604_);
v___x_3606_ = lean_unsigned_to_nat(0u);
v___x_3638_ = lean_array_get_size(v_args_3603_);
v___x_3706_ = lean_nat_dec_lt(v___x_3606_, v___x_3638_);
if (v___x_3706_ == 0)
{
goto v___jp_3639_;
}
else
{
lean_object* v___x_3707_; size_t v___x_3708_; size_t v___x_3709_; lean_object* v___x_3710_; 
v___x_3707_ = lean_box(0);
v___x_3708_ = ((size_t)0ULL);
v___x_3709_ = lean_usize_of_nat(v___x_3638_);
v___x_3710_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__2(v_args_3603_, v___x_3708_, v___x_3709_, v___x_3707_, v_a_3564_, v_a_3565_, v_a_3566_, v_a_3567_, v_a_3568_, v_a_3569_);
if (lean_ptr_tag(v___x_3710_) == 0)
{
lean_dec_ref_known(v___x_3710_, 1);
goto v___jp_3639_;
}
else
{
lean_object* v_a_3711_; lean_object* v___x_3713_; uint8_t v_isShared_3714_; uint8_t v_isSharedCheck_3718_; 
lean_dec_ref(v_env_3605_);
lean_dec_ref(v_args_3603_);
lean_dec(v_declName_3602_);
v_a_3711_ = lean_ctor_get(v___x_3710_, 0);
v_isSharedCheck_3718_ = !lean_is_exclusive(v___x_3710_);
if (v_isSharedCheck_3718_ == 0)
{
v___x_3713_ = v___x_3710_;
v_isShared_3714_ = v_isSharedCheck_3718_;
goto v_resetjp_3712_;
}
else
{
lean_inc(v_a_3711_);
lean_dec(v___x_3710_);
v___x_3713_ = lean_box(0);
v_isShared_3714_ = v_isSharedCheck_3718_;
goto v_resetjp_3712_;
}
v_resetjp_3712_:
{
lean_object* v___x_3716_; 
if (v_isShared_3714_ == 0)
{
v___x_3716_ = v___x_3713_;
goto v_reusejp_3715_;
}
else
{
lean_object* v_reuseFailAlloc_3717_; 
v_reuseFailAlloc_3717_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3717_, 0, v_a_3711_);
v___x_3716_ = v_reuseFailAlloc_3717_;
goto v_reusejp_3715_;
}
v_reusejp_3715_:
{
return v___x_3716_;
}
}
}
}
v___jp_3607_:
{
lean_object* v___x_3611_; lean_object* v___x_3612_; lean_object* v___x_3613_; lean_object* v___x_3614_; uint8_t v___x_3615_; 
v___x_3611_ = l_Array_toSubarray___redArg(v_args_3603_, v_lower_3609_, v_upper_3610_);
v___x_3612_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue___closed__0));
v___x_3613_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__0___redArg(v___x_3611_, v___x_3612_);
v___x_3614_ = lean_array_get_size(v___x_3613_);
v___x_3615_ = lean_nat_dec_eq(v_numFields_3608_, v___x_3614_);
lean_dec(v_numFields_3608_);
if (v___x_3615_ == 0)
{
lean_object* v___x_3616_; lean_object* v___x_3617_; 
lean_dec_ref(v___x_3613_);
lean_dec(v_declName_3602_);
v___x_3616_ = lean_box(1);
v___x_3617_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3617_, 0, v___x_3616_);
return v___x_3617_;
}
else
{
size_t v_sz_3618_; size_t v___x_3619_; lean_object* v___x_3620_; 
v_sz_3618_ = lean_array_size(v___x_3613_);
v___x_3619_ = ((size_t)0ULL);
v___x_3620_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__1___redArg(v_sz_3618_, v___x_3619_, v___x_3613_, v_a_3564_, v_a_3565_);
if (lean_ptr_tag(v___x_3620_) == 0)
{
lean_object* v_a_3621_; lean_object* v___x_3623_; uint8_t v_isShared_3624_; uint8_t v_isSharedCheck_3629_; 
v_a_3621_ = lean_ctor_get(v___x_3620_, 0);
v_isSharedCheck_3629_ = !lean_is_exclusive(v___x_3620_);
if (v_isSharedCheck_3629_ == 0)
{
v___x_3623_ = v___x_3620_;
v_isShared_3624_ = v_isSharedCheck_3629_;
goto v_resetjp_3622_;
}
else
{
lean_inc(v_a_3621_);
lean_dec(v___x_3620_);
v___x_3623_ = lean_box(0);
v_isShared_3624_ = v_isSharedCheck_3629_;
goto v_resetjp_3622_;
}
v_resetjp_3622_:
{
lean_object* v___x_3625_; lean_object* v___x_3627_; 
v___x_3625_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3625_, 0, v_declName_3602_);
lean_ctor_set(v___x_3625_, 1, v_a_3621_);
if (v_isShared_3624_ == 0)
{
lean_ctor_set(v___x_3623_, 0, v___x_3625_);
v___x_3627_ = v___x_3623_;
goto v_reusejp_3626_;
}
else
{
lean_object* v_reuseFailAlloc_3628_; 
v_reuseFailAlloc_3628_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3628_, 0, v___x_3625_);
v___x_3627_ = v_reuseFailAlloc_3628_;
goto v_reusejp_3626_;
}
v_reusejp_3626_:
{
return v___x_3627_;
}
}
}
else
{
lean_object* v_a_3630_; lean_object* v___x_3632_; uint8_t v_isShared_3633_; uint8_t v_isSharedCheck_3637_; 
lean_dec(v_declName_3602_);
v_a_3630_ = lean_ctor_get(v___x_3620_, 0);
v_isSharedCheck_3637_ = !lean_is_exclusive(v___x_3620_);
if (v_isSharedCheck_3637_ == 0)
{
v___x_3632_ = v___x_3620_;
v_isShared_3633_ = v_isSharedCheck_3637_;
goto v_resetjp_3631_;
}
else
{
lean_inc(v_a_3630_);
lean_dec(v___x_3620_);
v___x_3632_ = lean_box(0);
v_isShared_3633_ = v_isSharedCheck_3637_;
goto v_resetjp_3631_;
}
v_resetjp_3631_:
{
lean_object* v___x_3635_; 
if (v_isShared_3633_ == 0)
{
v___x_3635_ = v___x_3632_;
goto v_reusejp_3634_;
}
else
{
lean_object* v_reuseFailAlloc_3636_; 
v_reuseFailAlloc_3636_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3636_, 0, v_a_3630_);
v___x_3635_ = v_reuseFailAlloc_3636_;
goto v_reusejp_3634_;
}
v_reusejp_3634_:
{
return v___x_3635_;
}
}
}
}
}
v___jp_3639_:
{
lean_object* v___x_3640_; 
v___x_3640_ = l_Lean_Compiler_LCNF_getPhase___redArg(v_a_3566_);
if (lean_ptr_tag(v___x_3640_) == 0)
{
lean_object* v_a_3641_; uint8_t v___x_3642_; lean_object* v___x_3643_; 
v_a_3641_ = lean_ctor_get(v___x_3640_, 0);
lean_inc(v_a_3641_);
lean_dec_ref_known(v___x_3640_, 1);
v___x_3642_ = lean_unbox(v_a_3641_);
lean_dec(v_a_3641_);
lean_inc(v_declName_3602_);
v___x_3643_ = l_Lean_Compiler_LCNF_getDeclAt_x3f(v_declName_3602_, v___x_3642_, v_a_3568_, v_a_3569_);
if (lean_ptr_tag(v___x_3643_) == 0)
{
lean_object* v_a_3644_; lean_object* v___x_3646_; uint8_t v_isShared_3647_; uint8_t v_isSharedCheck_3689_; 
v_a_3644_ = lean_ctor_get(v___x_3643_, 0);
v_isSharedCheck_3689_ = !lean_is_exclusive(v___x_3643_);
if (v_isSharedCheck_3689_ == 0)
{
v___x_3646_ = v___x_3643_;
v_isShared_3647_ = v_isSharedCheck_3689_;
goto v_resetjp_3645_;
}
else
{
lean_inc(v_a_3644_);
lean_dec(v___x_3643_);
v___x_3646_ = lean_box(0);
v_isShared_3647_ = v_isSharedCheck_3689_;
goto v_resetjp_3645_;
}
v_resetjp_3645_:
{
if (lean_obj_tag(v_a_3644_) == 1)
{
lean_object* v_val_3648_; lean_object* v___x_3649_; uint8_t v___x_3650_; 
lean_dec_ref(v_args_3603_);
v_val_3648_ = lean_ctor_get(v_a_3644_, 0);
lean_inc(v_val_3648_);
lean_dec_ref_known(v_a_3644_, 1);
v___x_3649_ = l_Lean_Compiler_LCNF_Decl_getArity___redArg(v_val_3648_);
lean_dec(v_val_3648_);
v___x_3650_ = lean_nat_dec_eq(v___x_3649_, v___x_3638_);
lean_dec(v___x_3649_);
if (v___x_3650_ == 0)
{
lean_object* v___x_3651_; lean_object* v___x_3653_; 
lean_dec_ref(v_env_3605_);
lean_dec(v_declName_3602_);
v___x_3651_ = lean_box(1);
if (v_isShared_3647_ == 0)
{
lean_ctor_set(v___x_3646_, 0, v___x_3651_);
v___x_3653_ = v___x_3646_;
goto v_reusejp_3652_;
}
else
{
lean_object* v_reuseFailAlloc_3654_; 
v_reuseFailAlloc_3654_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3654_, 0, v___x_3651_);
v___x_3653_ = v_reuseFailAlloc_3654_;
goto v_reusejp_3652_;
}
v_reusejp_3652_:
{
return v___x_3653_;
}
}
else
{
lean_object* v___x_3655_; 
lean_inc(v_declName_3602_);
v___x_3655_ = l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f(v_env_3605_, v_declName_3602_);
lean_dec_ref(v_env_3605_);
if (!lean_is_scalar(v___x_3655_))
{
lean_object* v_val_3678_; lean_object* v___x_3680_; 
lean_dec(v_declName_3602_);
v_val_3678_ = lean_ctor_get(v___x_3655_, 0);
lean_inc(v_val_3678_);
lean_dec_ref_known(v___x_3655_, 1);
if (v_isShared_3647_ == 0)
{
lean_ctor_set(v___x_3646_, 0, v_val_3678_);
v___x_3680_ = v___x_3646_;
goto v_reusejp_3679_;
}
else
{
lean_object* v_reuseFailAlloc_3681_; 
v_reuseFailAlloc_3681_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3681_, 0, v_val_3678_);
v___x_3680_ = v_reuseFailAlloc_3681_;
goto v_reusejp_3679_;
}
v_reusejp_3679_:
{
return v___x_3680_;
}
}
else
{
lean_object* v___x_3656_; 
lean_del_object(v___x_3646_);
v___x_3656_ = l_Lean_Compiler_LCNF_UnreachableBranches_findFunVal_x3f___redArg(v_declName_3602_, v_a_3564_, v_a_3565_);
lean_dec(v_declName_3602_);
if (lean_ptr_tag(v___x_3656_) == 0)
{
lean_object* v_a_3657_; lean_object* v___x_3659_; uint8_t v_isShared_3660_; uint8_t v_isSharedCheck_3669_; 
v_a_3657_ = lean_ctor_get(v___x_3656_, 0);
v_isSharedCheck_3669_ = !lean_is_exclusive(v___x_3656_);
if (v_isSharedCheck_3669_ == 0)
{
v___x_3659_ = v___x_3656_;
v_isShared_3660_ = v_isSharedCheck_3669_;
goto v_resetjp_3658_;
}
else
{
lean_inc(v_a_3657_);
lean_dec(v___x_3656_);
v___x_3659_ = lean_box(0);
v_isShared_3660_ = v_isSharedCheck_3669_;
goto v_resetjp_3658_;
}
v_resetjp_3658_:
{
if (!lean_is_scalar(v_a_3657_))
{
lean_object* v_val_3665_; lean_object* v___x_3667_; 
v_val_3665_ = lean_ctor_get(v_a_3657_, 0);
lean_inc(v_val_3665_);
lean_dec_ref_known(v_a_3657_, 1);
if (v_isShared_3660_ == 0)
{
lean_ctor_set(v___x_3659_, 0, v_val_3665_);
v___x_3667_ = v___x_3659_;
goto v_reusejp_3666_;
}
else
{
lean_object* v_reuseFailAlloc_3668_; 
v_reuseFailAlloc_3668_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3668_, 0, v_val_3665_);
v___x_3667_ = v_reuseFailAlloc_3668_;
goto v_reusejp_3666_;
}
v_reusejp_3666_:
{
return v___x_3667_;
}
}
else
{
lean_object* v___x_3661_; lean_object* v___x_3663_; 
v___x_3661_ = lean_box(1);
if (v_isShared_3660_ == 0)
{
lean_ctor_set(v___x_3659_, 0, v___x_3661_);
v___x_3663_ = v___x_3659_;
goto v_reusejp_3662_;
}
else
{
lean_object* v_reuseFailAlloc_3664_; 
v_reuseFailAlloc_3664_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3664_, 0, v___x_3661_);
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
lean_object* v_a_3670_; lean_object* v___x_3672_; uint8_t v_isShared_3673_; uint8_t v_isSharedCheck_3677_; 
v_a_3670_ = lean_ctor_get(v___x_3656_, 0);
v_isSharedCheck_3677_ = !lean_is_exclusive(v___x_3656_);
if (v_isSharedCheck_3677_ == 0)
{
v___x_3672_ = v___x_3656_;
v_isShared_3673_ = v_isSharedCheck_3677_;
goto v_resetjp_3671_;
}
else
{
lean_inc(v_a_3670_);
lean_dec(v___x_3656_);
v___x_3672_ = lean_box(0);
v_isShared_3673_ = v_isSharedCheck_3677_;
goto v_resetjp_3671_;
}
v_resetjp_3671_:
{
lean_object* v___x_3675_; 
if (v_isShared_3673_ == 0)
{
v___x_3675_ = v___x_3672_;
goto v_reusejp_3674_;
}
else
{
lean_object* v_reuseFailAlloc_3676_; 
v_reuseFailAlloc_3676_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3676_, 0, v_a_3670_);
v___x_3675_ = v_reuseFailAlloc_3676_;
goto v_reusejp_3674_;
}
v_reusejp_3674_:
{
return v___x_3675_;
}
}
}
}
}
}
else
{
uint8_t v___x_3682_; lean_object* v___x_3683_; 
lean_del_object(v___x_3646_);
lean_dec(v_a_3644_);
v___x_3682_ = 0;
v___x_3683_ = l_Lean_Environment_find_x3f(v_env_3605_, v_declName_3602_, v___x_3682_);
lean_dec_ref(v_env_3605_);
if (lean_obj_tag(v___x_3683_) == 1)
{
lean_object* v_val_3684_; 
v_val_3684_ = lean_ctor_get(v___x_3683_, 0);
lean_inc(v_val_3684_);
lean_dec_ref_known(v___x_3683_, 1);
if (lean_obj_tag(v_val_3684_) == 6)
{
lean_object* v_val_3685_; lean_object* v_numParams_3686_; lean_object* v_numFields_3687_; uint8_t v___x_3688_; 
v_val_3685_ = lean_ctor_get(v_val_3684_, 0);
lean_inc_ref(v_val_3685_);
lean_dec_ref_known(v_val_3684_, 1);
v_numParams_3686_ = lean_ctor_get(v_val_3685_, 3);
lean_inc(v_numParams_3686_);
v_numFields_3687_ = lean_ctor_get(v_val_3685_, 4);
lean_inc(v_numFields_3687_);
lean_dec_ref(v_val_3685_);
v___x_3688_ = lean_nat_dec_le(v_numParams_3686_, v___x_3606_);
if (v___x_3688_ == 0)
{
v_numFields_3608_ = v_numFields_3687_;
v_lower_3609_ = v_numParams_3686_;
v_upper_3610_ = v___x_3638_;
goto v___jp_3607_;
}
else
{
lean_dec(v_numParams_3686_);
v_numFields_3608_ = v_numFields_3687_;
v_lower_3609_ = v___x_3606_;
v_upper_3610_ = v___x_3638_;
goto v___jp_3607_;
}
}
else
{
lean_dec(v_val_3684_);
lean_dec_ref(v_args_3603_);
lean_dec(v_declName_3602_);
goto v___jp_3571_;
}
}
else
{
lean_dec(v___x_3683_);
lean_dec_ref(v_args_3603_);
lean_dec(v_declName_3602_);
goto v___jp_3571_;
}
}
}
}
else
{
lean_object* v_a_3690_; lean_object* v___x_3692_; uint8_t v_isShared_3693_; uint8_t v_isSharedCheck_3697_; 
lean_dec_ref(v_env_3605_);
lean_dec_ref(v_args_3603_);
lean_dec(v_declName_3602_);
v_a_3690_ = lean_ctor_get(v___x_3643_, 0);
v_isSharedCheck_3697_ = !lean_is_exclusive(v___x_3643_);
if (v_isSharedCheck_3697_ == 0)
{
v___x_3692_ = v___x_3643_;
v_isShared_3693_ = v_isSharedCheck_3697_;
goto v_resetjp_3691_;
}
else
{
lean_inc(v_a_3690_);
lean_dec(v___x_3643_);
v___x_3692_ = lean_box(0);
v_isShared_3693_ = v_isSharedCheck_3697_;
goto v_resetjp_3691_;
}
v_resetjp_3691_:
{
lean_object* v___x_3695_; 
if (v_isShared_3693_ == 0)
{
v___x_3695_ = v___x_3692_;
goto v_reusejp_3694_;
}
else
{
lean_object* v_reuseFailAlloc_3696_; 
v_reuseFailAlloc_3696_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3696_, 0, v_a_3690_);
v___x_3695_ = v_reuseFailAlloc_3696_;
goto v_reusejp_3694_;
}
v_reusejp_3694_:
{
return v___x_3695_;
}
}
}
}
else
{
lean_object* v_a_3698_; lean_object* v___x_3700_; uint8_t v_isShared_3701_; uint8_t v_isSharedCheck_3705_; 
lean_dec_ref(v_env_3605_);
lean_dec_ref(v_args_3603_);
lean_dec(v_declName_3602_);
v_a_3698_ = lean_ctor_get(v___x_3640_, 0);
v_isSharedCheck_3705_ = !lean_is_exclusive(v___x_3640_);
if (v_isSharedCheck_3705_ == 0)
{
v___x_3700_ = v___x_3640_;
v_isShared_3701_ = v_isSharedCheck_3705_;
goto v_resetjp_3699_;
}
else
{
lean_inc(v_a_3698_);
lean_dec(v___x_3640_);
v___x_3700_ = lean_box(0);
v_isShared_3701_ = v_isSharedCheck_3705_;
goto v_resetjp_3699_;
}
v_resetjp_3699_:
{
lean_object* v___x_3703_; 
if (v_isShared_3701_ == 0)
{
v___x_3703_ = v___x_3700_;
goto v_reusejp_3702_;
}
else
{
lean_object* v_reuseFailAlloc_3704_; 
v_reuseFailAlloc_3704_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3704_, 0, v_a_3698_);
v___x_3703_ = v_reuseFailAlloc_3704_;
goto v_reusejp_3702_;
}
v_reusejp_3702_:
{
return v___x_3703_;
}
}
}
}
}
default: 
{
lean_object* v_args_3719_; lean_object* v___x_3720_; lean_object* v___x_3721_; uint8_t v___x_3722_; 
v_args_3719_ = lean_ctor_get(v_letVal_3563_, 1);
lean_inc_ref(v_args_3719_);
lean_dec_ref_known(v_letVal_3563_, 2);
v___x_3720_ = lean_unsigned_to_nat(0u);
v___x_3721_ = lean_array_get_size(v_args_3719_);
v___x_3722_ = lean_nat_dec_lt(v___x_3720_, v___x_3721_);
if (v___x_3722_ == 0)
{
lean_dec_ref(v_args_3719_);
goto v___jp_3574_;
}
else
{
lean_object* v___x_3723_; size_t v___x_3724_; size_t v___x_3725_; lean_object* v___x_3726_; 
v___x_3723_ = lean_box(0);
v___x_3724_ = ((size_t)0ULL);
v___x_3725_ = lean_usize_of_nat(v___x_3721_);
v___x_3726_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__2(v_args_3719_, v___x_3724_, v___x_3725_, v___x_3723_, v_a_3564_, v_a_3565_, v_a_3566_, v_a_3567_, v_a_3568_, v_a_3569_);
lean_dec_ref(v_args_3719_);
if (lean_ptr_tag(v___x_3726_) == 0)
{
lean_dec_ref_known(v___x_3726_, 1);
goto v___jp_3574_;
}
else
{
lean_object* v_a_3727_; lean_object* v___x_3729_; uint8_t v_isShared_3730_; uint8_t v_isSharedCheck_3734_; 
v_a_3727_ = lean_ctor_get(v___x_3726_, 0);
v_isSharedCheck_3734_ = !lean_is_exclusive(v___x_3726_);
if (v_isSharedCheck_3734_ == 0)
{
v___x_3729_ = v___x_3726_;
v_isShared_3730_ = v_isSharedCheck_3734_;
goto v_resetjp_3728_;
}
else
{
lean_inc(v_a_3727_);
lean_dec(v___x_3726_);
v___x_3729_ = lean_box(0);
v_isShared_3730_ = v_isSharedCheck_3734_;
goto v_resetjp_3728_;
}
v_resetjp_3728_:
{
lean_object* v___x_3732_; 
if (v_isShared_3730_ == 0)
{
v___x_3732_ = v___x_3729_;
goto v_reusejp_3731_;
}
else
{
lean_object* v_reuseFailAlloc_3733_; 
v_reuseFailAlloc_3733_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3733_, 0, v_a_3727_);
v___x_3732_ = v_reuseFailAlloc_3733_;
goto v_reusejp_3731_;
}
v_reusejp_3731_:
{
return v___x_3732_;
}
}
}
}
}
}
v___jp_3571_:
{
lean_object* v___x_3572_; lean_object* v___x_3573_; 
v___x_3572_ = lean_box(1);
v___x_3573_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3573_, 0, v___x_3572_);
return v___x_3573_;
}
v___jp_3574_:
{
lean_object* v___x_3575_; lean_object* v___x_3576_; 
v___x_3575_ = lean_box(1);
v___x_3576_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3576_, 0, v___x_3575_);
return v___x_3576_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpFunCall(lean_object* v_funDecl_3735_, lean_object* v_args_3736_, lean_object* v_a_3737_, lean_object* v_a_3738_, lean_object* v_a_3739_, lean_object* v_a_3740_, lean_object* v_a_3741_, lean_object* v_a_3742_){
_start:
{
lean_object* v_params_3744_; lean_object* v_value_3745_; lean_object* v___x_3746_; 
v_params_3744_ = lean_ctor_get(v_funDecl_3735_, 2);
lean_inc_ref(v_params_3744_);
v_value_3745_ = lean_ctor_get(v_funDecl_3735_, 4);
lean_inc_ref(v_value_3745_);
lean_dec_ref(v_funDecl_3735_);
v___x_3746_ = l_Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment(v_params_3744_, v_args_3736_, v_a_3737_, v_a_3738_, v_a_3739_, v_a_3740_, v_a_3741_, v_a_3742_);
if (lean_ptr_tag(v___x_3746_) == 0)
{
lean_object* v_a_3747_; lean_object* v___x_3749_; uint8_t v_isShared_3750_; uint8_t v_isSharedCheck_3758_; 
v_a_3747_ = lean_ctor_get(v___x_3746_, 0);
v_isSharedCheck_3758_ = !lean_is_exclusive(v___x_3746_);
if (v_isSharedCheck_3758_ == 0)
{
v___x_3749_ = v___x_3746_;
v_isShared_3750_ = v_isSharedCheck_3758_;
goto v_resetjp_3748_;
}
else
{
lean_inc(v_a_3747_);
lean_dec(v___x_3746_);
v___x_3749_ = lean_box(0);
v_isShared_3750_ = v_isSharedCheck_3758_;
goto v_resetjp_3748_;
}
v_resetjp_3748_:
{
uint8_t v___x_3751_; 
v___x_3751_ = lean_unbox(v_a_3747_);
lean_dec(v_a_3747_);
if (v___x_3751_ == 0)
{
lean_object* v___x_3752_; lean_object* v___x_3754_; 
lean_dec_ref(v_value_3745_);
v___x_3752_ = lean_box(0);
if (v_isShared_3750_ == 0)
{
lean_ctor_set(v___x_3749_, 0, v___x_3752_);
v___x_3754_ = v___x_3749_;
goto v_reusejp_3753_;
}
else
{
lean_object* v_reuseFailAlloc_3755_; 
v_reuseFailAlloc_3755_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3755_, 0, v___x_3752_);
v___x_3754_ = v_reuseFailAlloc_3755_;
goto v_reusejp_3753_;
}
v_reusejp_3753_:
{
return v___x_3754_;
}
}
else
{
lean_object* v___x_3756_; 
lean_del_object(v___x_3749_);
lean_inc_ref(v_value_3745_);
v___x_3756_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams(v_value_3745_, v_a_3737_, v_a_3738_, v_a_3739_, v_a_3740_, v_a_3741_, v_a_3742_);
if (lean_ptr_tag(v___x_3756_) == 0)
{
lean_object* v___x_3757_; 
lean_dec_ref_known(v___x_3756_, 1);
v___x_3757_ = l_Lean_Compiler_LCNF_UnreachableBranches_interpCode(v_value_3745_, v_a_3737_, v_a_3738_, v_a_3739_, v_a_3740_, v_a_3741_, v_a_3742_);
return v___x_3757_;
}
else
{
lean_dec_ref(v_value_3745_);
return v___x_3756_;
}
}
}
}
else
{
lean_object* v_a_3759_; lean_object* v___x_3761_; uint8_t v_isShared_3762_; uint8_t v_isSharedCheck_3766_; 
lean_dec_ref(v_value_3745_);
v_a_3759_ = lean_ctor_get(v___x_3746_, 0);
v_isSharedCheck_3766_ = !lean_is_exclusive(v___x_3746_);
if (v_isSharedCheck_3766_ == 0)
{
v___x_3761_ = v___x_3746_;
v_isShared_3762_ = v_isSharedCheck_3766_;
goto v_resetjp_3760_;
}
else
{
lean_inc(v_a_3759_);
lean_dec(v___x_3746_);
v___x_3761_ = lean_box(0);
v_isShared_3762_ = v_isSharedCheck_3766_;
goto v_resetjp_3760_;
}
v_resetjp_3760_:
{
lean_object* v___x_3764_; 
if (v_isShared_3762_ == 0)
{
v___x_3764_ = v___x_3761_;
goto v_reusejp_3763_;
}
else
{
lean_object* v_reuseFailAlloc_3765_; 
v_reuseFailAlloc_3765_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3765_, 0, v_a_3759_);
v___x_3764_ = v_reuseFailAlloc_3765_;
goto v_reusejp_3763_;
}
v_reusejp_3763_:
{
return v___x_3764_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__8(lean_object* v_a_3767_, lean_object* v_as_3768_, size_t v_sz_3769_, size_t v_i_3770_, lean_object* v_b_3771_, lean_object* v___y_3772_, lean_object* v___y_3773_, lean_object* v___y_3774_, lean_object* v___y_3775_, lean_object* v___y_3776_, lean_object* v___y_3777_){
_start:
{
lean_object* v_a_3780_; uint8_t v___x_3784_; 
v___x_3784_ = lean_usize_dec_lt(v_i_3770_, v_sz_3769_);
if (v___x_3784_ == 0)
{
lean_object* v___x_3785_; 
v___x_3785_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3785_, 0, v_b_3771_);
return v___x_3785_;
}
else
{
lean_object* v___x_3786_; lean_object* v_a_3787_; 
v___x_3786_ = lean_box(0);
v_a_3787_ = lean_array_uget_borrowed(v_as_3768_, v_i_3770_);
if (lean_obj_tag(v_a_3787_) == 0)
{
lean_object* v_ctorName_3788_; lean_object* v_params_3789_; lean_object* v_code_3790_; lean_object* v___y_3792_; lean_object* v___y_3793_; lean_object* v___y_3794_; lean_object* v___y_3795_; lean_object* v___y_3796_; lean_object* v___y_3797_; lean_object* v___x_3799_; 
v_ctorName_3788_ = lean_ctor_get(v_a_3787_, 0);
v_params_3789_ = lean_ctor_get(v_a_3787_, 1);
v_code_3790_ = lean_ctor_get(v_a_3787_, 2);
v___x_3799_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_getCtorArgs(v_a_3767_, v_ctorName_3788_);
if (lean_obj_tag(v___x_3799_) == 1)
{
lean_object* v_val_3800_; lean_object* v___x_3801_; lean_object* v___x_3802_; lean_object* v___x_3803_; uint8_t v___x_3804_; 
v_val_3800_ = lean_ctor_get(v___x_3799_, 0);
lean_inc(v_val_3800_);
lean_dec_ref_known(v___x_3799_, 1);
v___x_3801_ = l_Array_zip___redArg(v_params_3789_, v_val_3800_);
lean_dec(v_val_3800_);
v___x_3802_ = lean_unsigned_to_nat(0u);
v___x_3803_ = lean_array_get_size(v___x_3801_);
v___x_3804_ = lean_nat_dec_lt(v___x_3802_, v___x_3803_);
if (v___x_3804_ == 0)
{
lean_dec_ref(v___x_3801_);
v___y_3792_ = v___y_3772_;
v___y_3793_ = v___y_3773_;
v___y_3794_ = v___y_3774_;
v___y_3795_ = v___y_3775_;
v___y_3796_ = v___y_3776_;
v___y_3797_ = v___y_3777_;
goto v___jp_3791_;
}
else
{
size_t v___x_3805_; size_t v___x_3806_; lean_object* v___x_3807_; 
v___x_3805_ = ((size_t)0ULL);
v___x_3806_ = lean_usize_of_nat(v___x_3803_);
v___x_3807_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__6___redArg(v___x_3801_, v___x_3805_, v___x_3806_, v___x_3786_, v___y_3772_, v___y_3773_, v___y_3777_);
lean_dec_ref(v___x_3801_);
if (lean_ptr_tag(v___x_3807_) == 0)
{
lean_dec_ref_known(v___x_3807_, 1);
v___y_3792_ = v___y_3772_;
v___y_3793_ = v___y_3773_;
v___y_3794_ = v___y_3774_;
v___y_3795_ = v___y_3775_;
v___y_3796_ = v___y_3776_;
v___y_3797_ = v___y_3777_;
goto v___jp_3791_;
}
else
{
return v___x_3807_;
}
}
}
else
{
lean_object* v___x_3808_; lean_object* v___x_3809_; uint8_t v___x_3810_; 
lean_dec(v___x_3799_);
v___x_3808_ = lean_unsigned_to_nat(0u);
v___x_3809_ = lean_array_get_size(v_params_3789_);
v___x_3810_ = lean_nat_dec_lt(v___x_3808_, v___x_3809_);
if (v___x_3810_ == 0)
{
v___y_3792_ = v___y_3772_;
v___y_3793_ = v___y_3773_;
v___y_3794_ = v___y_3774_;
v___y_3795_ = v___y_3775_;
v___y_3796_ = v___y_3776_;
v___y_3797_ = v___y_3777_;
goto v___jp_3791_;
}
else
{
size_t v___x_3811_; size_t v___x_3812_; lean_object* v___x_3813_; 
v___x_3811_ = ((size_t)0ULL);
v___x_3812_ = lean_usize_of_nat(v___x_3809_);
v___x_3813_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__7___redArg(v_params_3789_, v___x_3811_, v___x_3812_, v___x_3786_, v___y_3772_, v___y_3773_, v___y_3777_);
if (lean_ptr_tag(v___x_3813_) == 0)
{
lean_dec_ref_known(v___x_3813_, 1);
v___y_3792_ = v___y_3772_;
v___y_3793_ = v___y_3773_;
v___y_3794_ = v___y_3774_;
v___y_3795_ = v___y_3775_;
v___y_3796_ = v___y_3776_;
v___y_3797_ = v___y_3777_;
goto v___jp_3791_;
}
else
{
return v___x_3813_;
}
}
}
v___jp_3791_:
{
lean_object* v___x_3798_; 
lean_inc_ref(v_code_3790_);
v___x_3798_ = l_Lean_Compiler_LCNF_UnreachableBranches_interpCode(v_code_3790_, v___y_3792_, v___y_3793_, v___y_3794_, v___y_3795_, v___y_3796_, v___y_3797_);
if (lean_ptr_tag(v___x_3798_) == 0)
{
lean_dec_ref_known(v___x_3798_, 1);
v_a_3780_ = v___x_3786_;
goto v___jp_3779_;
}
else
{
return v___x_3798_;
}
}
}
else
{
lean_object* v_code_3814_; lean_object* v___x_3815_; 
v_code_3814_ = lean_ctor_get(v_a_3787_, 0);
lean_inc_ref(v_code_3814_);
v___x_3815_ = l_Lean_Compiler_LCNF_UnreachableBranches_interpCode(v_code_3814_, v___y_3772_, v___y_3773_, v___y_3774_, v___y_3775_, v___y_3776_, v___y_3777_);
if (lean_ptr_tag(v___x_3815_) == 0)
{
lean_dec_ref_known(v___x_3815_, 1);
v_a_3780_ = v___x_3786_;
goto v___jp_3779_;
}
else
{
return v___x_3815_;
}
}
}
v___jp_3779_:
{
size_t v___x_3781_; size_t v___x_3782_; 
v___x_3781_ = ((size_t)1ULL);
v___x_3782_ = lean_usize_add(v_i_3770_, v___x_3781_);
v_i_3770_ = v___x_3782_;
v_b_3771_ = v_a_3780_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_interpCode(lean_object* v_x_3816_, lean_object* v_a_3817_, lean_object* v_a_3818_, lean_object* v_a_3819_, lean_object* v_a_3820_, lean_object* v_a_3821_, lean_object* v_a_3822_){
_start:
{
lean_object* v_decl_3825_; lean_object* v_k_3826_; lean_object* v___y_3827_; lean_object* v___y_3828_; lean_object* v___y_3829_; lean_object* v___y_3830_; lean_object* v___y_3831_; lean_object* v___y_3832_; 
switch(lean_ptr_tag(v_x_3816_))
{
case 0:
{
lean_object* v_decl_3836_; lean_object* v_k_3837_; lean_object* v_fvarId_3838_; lean_object* v_value_3839_; lean_object* v___x_3840_; 
v_decl_3836_ = lean_ctor_get(v_x_3816_, 0);
lean_inc_ref(v_decl_3836_);
v_k_3837_ = lean_ctor_get(v_x_3816_, 1);
lean_inc_ref(v_k_3837_);
lean_dec_ref_known(v_x_3816_, 2);
v_fvarId_3838_ = lean_ctor_get(v_decl_3836_, 0);
lean_inc(v_fvarId_3838_);
v_value_3839_ = lean_ctor_get(v_decl_3836_, 3);
lean_inc_n(v_value_3839_, 2);
lean_dec_ref(v_decl_3836_);
v___x_3840_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue(v_value_3839_, v_a_3817_, v_a_3818_, v_a_3819_, v_a_3820_, v_a_3821_, v_a_3822_);
if (lean_ptr_tag(v___x_3840_) == 0)
{
lean_object* v_a_3841_; lean_object* v___x_3842_; 
v_a_3841_ = lean_ctor_get(v___x_3840_, 0);
lean_inc(v_a_3841_);
lean_dec_ref_known(v___x_3840_, 1);
v___x_3842_ = l_Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment___redArg(v_fvarId_3838_, v_a_3841_, v_a_3817_, v_a_3818_, v_a_3822_);
if (lean_ptr_tag(v___x_3842_) == 0)
{
lean_dec_ref_known(v___x_3842_, 1);
if (lean_obj_tag(v_value_3839_) == 4)
{
lean_object* v_fvarId_3843_; lean_object* v_args_3844_; uint8_t v___x_3845_; lean_object* v___x_3846_; 
v_fvarId_3843_ = lean_ctor_get(v_value_3839_, 0);
lean_inc(v_fvarId_3843_);
v_args_3844_ = lean_ctor_get(v_value_3839_, 1);
lean_inc_ref(v_args_3844_);
lean_dec_ref_known(v_value_3839_, 2);
v___x_3845_ = 0;
v___x_3846_ = l_Lean_Compiler_LCNF_findFunDecl_x3f___redArg(v___x_3845_, v_fvarId_3843_, v_a_3820_);
lean_dec(v_fvarId_3843_);
if (lean_ptr_tag(v___x_3846_) == 0)
{
lean_object* v_a_3847_; 
v_a_3847_ = lean_ctor_get(v___x_3846_, 0);
lean_inc(v_a_3847_);
lean_dec_ref_known(v___x_3846_, 1);
if (lean_obj_tag(v_a_3847_) == 1)
{
lean_object* v_val_3848_; lean_object* v___x_3849_; 
v_val_3848_ = lean_ctor_get(v_a_3847_, 0);
lean_inc(v_val_3848_);
lean_dec_ref_known(v_a_3847_, 1);
v___x_3849_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpFunCall(v_val_3848_, v_args_3844_, v_a_3817_, v_a_3818_, v_a_3819_, v_a_3820_, v_a_3821_, v_a_3822_);
if (lean_ptr_tag(v___x_3849_) == 0)
{
lean_dec_ref_known(v___x_3849_, 1);
v_x_3816_ = v_k_3837_;
goto _start;
}
else
{
lean_dec_ref(v_k_3837_);
return v___x_3849_;
}
}
else
{
lean_dec(v_a_3847_);
lean_dec_ref(v_args_3844_);
v_x_3816_ = v_k_3837_;
goto _start;
}
}
else
{
lean_object* v_a_3852_; lean_object* v___x_3854_; uint8_t v_isShared_3855_; uint8_t v_isSharedCheck_3859_; 
lean_dec_ref(v_args_3844_);
lean_dec_ref(v_k_3837_);
v_a_3852_ = lean_ctor_get(v___x_3846_, 0);
v_isSharedCheck_3859_ = !lean_is_exclusive(v___x_3846_);
if (v_isSharedCheck_3859_ == 0)
{
v___x_3854_ = v___x_3846_;
v_isShared_3855_ = v_isSharedCheck_3859_;
goto v_resetjp_3853_;
}
else
{
lean_inc(v_a_3852_);
lean_dec(v___x_3846_);
v___x_3854_ = lean_box(0);
v_isShared_3855_ = v_isSharedCheck_3859_;
goto v_resetjp_3853_;
}
v_resetjp_3853_:
{
lean_object* v___x_3857_; 
if (v_isShared_3855_ == 0)
{
v___x_3857_ = v___x_3854_;
goto v_reusejp_3856_;
}
else
{
lean_object* v_reuseFailAlloc_3858_; 
v_reuseFailAlloc_3858_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3858_, 0, v_a_3852_);
v___x_3857_ = v_reuseFailAlloc_3858_;
goto v_reusejp_3856_;
}
v_reusejp_3856_:
{
return v___x_3857_;
}
}
}
}
else
{
lean_dec(v_value_3839_);
v_x_3816_ = v_k_3837_;
goto _start;
}
}
else
{
lean_dec(v_value_3839_);
lean_dec_ref(v_k_3837_);
return v___x_3842_;
}
}
else
{
lean_object* v_a_3861_; lean_object* v___x_3863_; uint8_t v_isShared_3864_; uint8_t v_isSharedCheck_3868_; 
lean_dec(v_value_3839_);
lean_dec(v_fvarId_3838_);
lean_dec_ref(v_k_3837_);
v_a_3861_ = lean_ctor_get(v___x_3840_, 0);
v_isSharedCheck_3868_ = !lean_is_exclusive(v___x_3840_);
if (v_isSharedCheck_3868_ == 0)
{
v___x_3863_ = v___x_3840_;
v_isShared_3864_ = v_isSharedCheck_3868_;
goto v_resetjp_3862_;
}
else
{
lean_inc(v_a_3861_);
lean_dec(v___x_3840_);
v___x_3863_ = lean_box(0);
v_isShared_3864_ = v_isSharedCheck_3868_;
goto v_resetjp_3862_;
}
v_resetjp_3862_:
{
lean_object* v___x_3866_; 
if (v_isShared_3864_ == 0)
{
v___x_3866_ = v___x_3863_;
goto v_reusejp_3865_;
}
else
{
lean_object* v_reuseFailAlloc_3867_; 
v_reuseFailAlloc_3867_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3867_, 0, v_a_3861_);
v___x_3866_ = v_reuseFailAlloc_3867_;
goto v_reusejp_3865_;
}
v_reusejp_3865_:
{
return v___x_3866_;
}
}
}
}
case 3:
{
lean_object* v_fvarId_3869_; lean_object* v_args_3870_; uint8_t v___x_3871_; lean_object* v___x_3872_; 
v_fvarId_3869_ = lean_ctor_get(v_x_3816_, 0);
lean_inc(v_fvarId_3869_);
v_args_3870_ = lean_ctor_get(v_x_3816_, 1);
lean_inc_ref(v_args_3870_);
lean_dec_ref_known(v_x_3816_, 2);
v___x_3871_ = 0;
v___x_3872_ = l_Lean_Compiler_LCNF_getFunDecl(v___x_3871_, v_fvarId_3869_, v_a_3819_, v_a_3820_, v_a_3821_, v_a_3822_);
if (lean_ptr_tag(v___x_3872_) == 0)
{
lean_object* v_a_3873_; lean_object* v___x_3874_; lean_object* v___x_3875_; uint8_t v___x_3876_; 
v_a_3873_ = lean_ctor_get(v___x_3872_, 0);
lean_inc(v_a_3873_);
lean_dec_ref_known(v___x_3872_, 1);
v___x_3874_ = lean_unsigned_to_nat(0u);
v___x_3875_ = lean_array_get_size(v_args_3870_);
v___x_3876_ = lean_nat_dec_lt(v___x_3874_, v___x_3875_);
if (v___x_3876_ == 0)
{
lean_object* v___x_3877_; 
v___x_3877_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpFunCall(v_a_3873_, v_args_3870_, v_a_3817_, v_a_3818_, v_a_3819_, v_a_3820_, v_a_3821_, v_a_3822_);
return v___x_3877_;
}
else
{
lean_object* v___x_3878_; size_t v___x_3879_; size_t v___x_3880_; lean_object* v___x_3881_; 
v___x_3878_ = lean_box(0);
v___x_3879_ = ((size_t)0ULL);
v___x_3880_ = lean_usize_of_nat(v___x_3875_);
v___x_3881_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__2(v_args_3870_, v___x_3879_, v___x_3880_, v___x_3878_, v_a_3817_, v_a_3818_, v_a_3819_, v_a_3820_, v_a_3821_, v_a_3822_);
if (lean_ptr_tag(v___x_3881_) == 0)
{
lean_object* v___x_3882_; 
lean_dec_ref_known(v___x_3881_, 1);
v___x_3882_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpFunCall(v_a_3873_, v_args_3870_, v_a_3817_, v_a_3818_, v_a_3819_, v_a_3820_, v_a_3821_, v_a_3822_);
return v___x_3882_;
}
else
{
lean_dec(v_a_3873_);
lean_dec_ref(v_args_3870_);
return v___x_3881_;
}
}
}
else
{
lean_object* v_a_3883_; lean_object* v___x_3885_; uint8_t v_isShared_3886_; uint8_t v_isSharedCheck_3890_; 
lean_dec_ref(v_args_3870_);
v_a_3883_ = lean_ctor_get(v___x_3872_, 0);
v_isSharedCheck_3890_ = !lean_is_exclusive(v___x_3872_);
if (v_isSharedCheck_3890_ == 0)
{
v___x_3885_ = v___x_3872_;
v_isShared_3886_ = v_isSharedCheck_3890_;
goto v_resetjp_3884_;
}
else
{
lean_inc(v_a_3883_);
lean_dec(v___x_3872_);
v___x_3885_ = lean_box(0);
v_isShared_3886_ = v_isSharedCheck_3890_;
goto v_resetjp_3884_;
}
v_resetjp_3884_:
{
lean_object* v___x_3888_; 
if (v_isShared_3886_ == 0)
{
v___x_3888_ = v___x_3885_;
goto v_reusejp_3887_;
}
else
{
lean_object* v_reuseFailAlloc_3889_; 
v_reuseFailAlloc_3889_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3889_, 0, v_a_3883_);
v___x_3888_ = v_reuseFailAlloc_3889_;
goto v_reusejp_3887_;
}
v_reusejp_3887_:
{
return v___x_3888_;
}
}
}
}
case 4:
{
lean_object* v_cases_3891_; lean_object* v_discr_3892_; lean_object* v_alts_3893_; lean_object* v___x_3894_; 
v_cases_3891_ = lean_ctor_get(v_x_3816_, 0);
lean_inc_ref(v_cases_3891_);
lean_dec_ref_known(v_x_3816_, 1);
v_discr_3892_ = lean_ctor_get(v_cases_3891_, 2);
lean_inc(v_discr_3892_);
v_alts_3893_ = lean_ctor_get(v_cases_3891_, 3);
lean_inc_ref(v_alts_3893_);
lean_dec_ref(v_cases_3891_);
v___x_3894_ = l_Lean_Compiler_LCNF_UnreachableBranches_findVarValue___redArg(v_discr_3892_, v_a_3817_, v_a_3818_);
lean_dec(v_discr_3892_);
if (lean_ptr_tag(v___x_3894_) == 0)
{
lean_object* v_a_3895_; lean_object* v___x_3896_; size_t v_sz_3897_; size_t v___x_3898_; lean_object* v___x_3899_; 
v_a_3895_ = lean_ctor_get(v___x_3894_, 0);
lean_inc(v_a_3895_);
lean_dec_ref_known(v___x_3894_, 1);
v___x_3896_ = lean_box(0);
v_sz_3897_ = lean_array_size(v_alts_3893_);
v___x_3898_ = ((size_t)0ULL);
v___x_3899_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__8(v_a_3895_, v_alts_3893_, v_sz_3897_, v___x_3898_, v___x_3896_, v_a_3817_, v_a_3818_, v_a_3819_, v_a_3820_, v_a_3821_, v_a_3822_);
lean_dec_ref(v_alts_3893_);
lean_dec(v_a_3895_);
if (lean_ptr_tag(v___x_3899_) == 0)
{
lean_object* v___x_3901_; uint8_t v_isShared_3902_; uint8_t v_isSharedCheck_3906_; 
v_isSharedCheck_3906_ = !lean_is_exclusive(v___x_3899_);
if (v_isSharedCheck_3906_ == 0)
{
lean_object* v_unused_3907_; 
v_unused_3907_ = lean_ctor_get(v___x_3899_, 0);
lean_dec(v_unused_3907_);
v___x_3901_ = v___x_3899_;
v_isShared_3902_ = v_isSharedCheck_3906_;
goto v_resetjp_3900_;
}
else
{
lean_dec(v___x_3899_);
v___x_3901_ = lean_box(0);
v_isShared_3902_ = v_isSharedCheck_3906_;
goto v_resetjp_3900_;
}
v_resetjp_3900_:
{
lean_object* v___x_3904_; 
if (v_isShared_3902_ == 0)
{
lean_ctor_set(v___x_3901_, 0, v___x_3896_);
v___x_3904_ = v___x_3901_;
goto v_reusejp_3903_;
}
else
{
lean_object* v_reuseFailAlloc_3905_; 
v_reuseFailAlloc_3905_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3905_, 0, v___x_3896_);
v___x_3904_ = v_reuseFailAlloc_3905_;
goto v_reusejp_3903_;
}
v_reusejp_3903_:
{
return v___x_3904_;
}
}
}
else
{
return v___x_3899_;
}
}
else
{
lean_object* v_a_3908_; lean_object* v___x_3910_; uint8_t v_isShared_3911_; uint8_t v_isSharedCheck_3915_; 
lean_dec_ref(v_alts_3893_);
v_a_3908_ = lean_ctor_get(v___x_3894_, 0);
v_isSharedCheck_3915_ = !lean_is_exclusive(v___x_3894_);
if (v_isSharedCheck_3915_ == 0)
{
v___x_3910_ = v___x_3894_;
v_isShared_3911_ = v_isSharedCheck_3915_;
goto v_resetjp_3909_;
}
else
{
lean_inc(v_a_3908_);
lean_dec(v___x_3894_);
v___x_3910_ = lean_box(0);
v_isShared_3911_ = v_isSharedCheck_3915_;
goto v_resetjp_3909_;
}
v_resetjp_3909_:
{
lean_object* v___x_3913_; 
if (v_isShared_3911_ == 0)
{
v___x_3913_ = v___x_3910_;
goto v_reusejp_3912_;
}
else
{
lean_object* v_reuseFailAlloc_3914_; 
v_reuseFailAlloc_3914_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3914_, 0, v_a_3908_);
v___x_3913_ = v_reuseFailAlloc_3914_;
goto v_reusejp_3912_;
}
v_reusejp_3912_:
{
return v___x_3913_;
}
}
}
}
case 5:
{
lean_object* v_fvarId_3916_; lean_object* v___x_3917_; 
v_fvarId_3916_ = lean_ctor_get(v_x_3816_, 0);
lean_inc(v_fvarId_3916_);
lean_dec_ref_known(v_x_3816_, 1);
v___x_3917_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_handleFunVar(v_fvarId_3916_, v_a_3817_, v_a_3818_, v_a_3819_, v_a_3820_, v_a_3821_, v_a_3822_);
if (lean_ptr_tag(v___x_3917_) == 0)
{
lean_object* v___x_3918_; 
lean_dec_ref_known(v___x_3917_, 1);
v___x_3918_ = l_Lean_Compiler_LCNF_UnreachableBranches_findVarValue___redArg(v_fvarId_3916_, v_a_3817_, v_a_3818_);
lean_dec(v_fvarId_3916_);
if (lean_ptr_tag(v___x_3918_) == 0)
{
lean_object* v_a_3919_; lean_object* v___x_3920_; 
v_a_3919_ = lean_ctor_get(v___x_3918_, 0);
lean_inc(v_a_3919_);
lean_dec_ref_known(v___x_3918_, 1);
v___x_3920_ = l_Lean_Compiler_LCNF_UnreachableBranches_updateCurrFnSummary___redArg(v_a_3919_, v_a_3817_, v_a_3818_, v_a_3822_);
return v___x_3920_;
}
else
{
lean_object* v_a_3921_; lean_object* v___x_3923_; uint8_t v_isShared_3924_; uint8_t v_isSharedCheck_3928_; 
v_a_3921_ = lean_ctor_get(v___x_3918_, 0);
v_isSharedCheck_3928_ = !lean_is_exclusive(v___x_3918_);
if (v_isSharedCheck_3928_ == 0)
{
v___x_3923_ = v___x_3918_;
v_isShared_3924_ = v_isSharedCheck_3928_;
goto v_resetjp_3922_;
}
else
{
lean_inc(v_a_3921_);
lean_dec(v___x_3918_);
v___x_3923_ = lean_box(0);
v_isShared_3924_ = v_isSharedCheck_3928_;
goto v_resetjp_3922_;
}
v_resetjp_3922_:
{
lean_object* v___x_3926_; 
if (v_isShared_3924_ == 0)
{
v___x_3926_ = v___x_3923_;
goto v_reusejp_3925_;
}
else
{
lean_object* v_reuseFailAlloc_3927_; 
v_reuseFailAlloc_3927_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3927_, 0, v_a_3921_);
v___x_3926_ = v_reuseFailAlloc_3927_;
goto v_reusejp_3925_;
}
v_reusejp_3925_:
{
return v___x_3926_;
}
}
}
}
else
{
lean_dec(v_fvarId_3916_);
return v___x_3917_;
}
}
case 6:
{
lean_object* v___x_3930_; uint8_t v_isShared_3931_; uint8_t v_isSharedCheck_3936_; 
v_isSharedCheck_3936_ = !lean_is_exclusive(v_x_3816_);
if (v_isSharedCheck_3936_ == 0)
{
lean_object* v_unused_3937_; 
v_unused_3937_ = lean_ctor_get(v_x_3816_, 0);
lean_dec(v_unused_3937_);
v___x_3930_ = v_x_3816_;
v_isShared_3931_ = v_isSharedCheck_3936_;
goto v_resetjp_3929_;
}
else
{
lean_dec(v_x_3816_);
v___x_3930_ = lean_box(0);
v_isShared_3931_ = v_isSharedCheck_3936_;
goto v_resetjp_3929_;
}
v_resetjp_3929_:
{
lean_object* v___x_3932_; lean_object* v___x_3934_; 
v___x_3932_ = lean_box(0);
if (v_isShared_3931_ == 0)
{
lean_ctor_set_tag(v___x_3930_, 0);
lean_ctor_set(v___x_3930_, 0, v___x_3932_);
v___x_3934_ = v___x_3930_;
goto v_reusejp_3933_;
}
else
{
lean_object* v_reuseFailAlloc_3935_; 
v_reuseFailAlloc_3935_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3935_, 0, v___x_3932_);
v___x_3934_ = v_reuseFailAlloc_3935_;
goto v_reusejp_3933_;
}
v_reusejp_3933_:
{
return v___x_3934_;
}
}
}
default: 
{
lean_object* v_decl_3938_; lean_object* v_k_3939_; 
v_decl_3938_ = lean_ctor_get(v_x_3816_, 0);
lean_inc_ref(v_decl_3938_);
v_k_3939_ = lean_ctor_get(v_x_3816_, 1);
lean_inc_ref(v_k_3939_);
lean_dec_ref(v_x_3816_);
v_decl_3825_ = v_decl_3938_;
v_k_3826_ = v_k_3939_;
v___y_3827_ = v_a_3817_;
v___y_3828_ = v_a_3818_;
v___y_3829_ = v_a_3819_;
v___y_3830_ = v_a_3820_;
v___y_3831_ = v_a_3821_;
v___y_3832_ = v_a_3822_;
goto v___jp_3824_;
}
}
v___jp_3824_:
{
lean_object* v_value_3833_; lean_object* v___x_3834_; 
v_value_3833_ = lean_ctor_get(v_decl_3825_, 4);
lean_inc_ref(v_value_3833_);
lean_dec_ref(v_decl_3825_);
v___x_3834_ = l_Lean_Compiler_LCNF_UnreachableBranches_interpCode(v_value_3833_, v___y_3827_, v___y_3828_, v___y_3829_, v___y_3830_, v___y_3831_, v___y_3832_);
if (lean_ptr_tag(v___x_3834_) == 0)
{
lean_dec_ref_known(v___x_3834_, 1);
v_x_3816_ = v_k_3826_;
v_a_3817_ = v___y_3827_;
v_a_3818_ = v___y_3828_;
v_a_3819_ = v___y_3829_;
v_a_3820_ = v___y_3830_;
v_a_3821_ = v___y_3831_;
v_a_3822_ = v___y_3832_;
goto _start;
}
else
{
lean_dec_ref(v_k_3826_);
return v___x_3834_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_handleFunVar(lean_object* v_var_3940_, lean_object* v_a_3941_, lean_object* v_a_3942_, lean_object* v_a_3943_, lean_object* v_a_3944_, lean_object* v_a_3945_, lean_object* v_a_3946_){
_start:
{
uint8_t v___x_3948_; lean_object* v___x_3949_; 
v___x_3948_ = 0;
v___x_3949_ = l_Lean_Compiler_LCNF_findFunDecl_x3f___redArg(v___x_3948_, v_var_3940_, v_a_3944_);
if (lean_ptr_tag(v___x_3949_) == 0)
{
lean_object* v_a_3950_; lean_object* v___x_3952_; uint8_t v_isShared_3953_; uint8_t v_isSharedCheck_3982_; 
v_a_3950_ = lean_ctor_get(v___x_3949_, 0);
v_isSharedCheck_3982_ = !lean_is_exclusive(v___x_3949_);
if (v_isSharedCheck_3982_ == 0)
{
v___x_3952_ = v___x_3949_;
v_isShared_3953_ = v_isSharedCheck_3982_;
goto v_resetjp_3951_;
}
else
{
lean_inc(v_a_3950_);
lean_dec(v___x_3949_);
v___x_3952_ = lean_box(0);
v_isShared_3953_ = v_isSharedCheck_3982_;
goto v_resetjp_3951_;
}
v_resetjp_3951_:
{
if (lean_obj_tag(v_a_3950_) == 1)
{
lean_object* v_val_3954_; lean_object* v_params_3955_; lean_object* v_value_3956_; lean_object* v___x_3957_; 
lean_del_object(v___x_3952_);
v_val_3954_ = lean_ctor_get(v_a_3950_, 0);
lean_inc(v_val_3954_);
lean_dec_ref_known(v_a_3950_, 1);
v_params_3955_ = lean_ctor_get(v_val_3954_, 2);
lean_inc_ref(v_params_3955_);
v_value_3956_ = lean_ctor_get(v_val_3954_, 4);
lean_inc_ref(v_value_3956_);
lean_dec(v_val_3954_);
v___x_3957_ = l_Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsTop(v_params_3955_, v_a_3941_, v_a_3942_, v_a_3943_, v_a_3944_, v_a_3945_, v_a_3946_);
lean_dec_ref(v_params_3955_);
if (lean_ptr_tag(v___x_3957_) == 0)
{
lean_object* v_a_3958_; lean_object* v___x_3960_; uint8_t v_isShared_3961_; uint8_t v_isSharedCheck_3969_; 
v_a_3958_ = lean_ctor_get(v___x_3957_, 0);
v_isSharedCheck_3969_ = !lean_is_exclusive(v___x_3957_);
if (v_isSharedCheck_3969_ == 0)
{
v___x_3960_ = v___x_3957_;
v_isShared_3961_ = v_isSharedCheck_3969_;
goto v_resetjp_3959_;
}
else
{
lean_inc(v_a_3958_);
lean_dec(v___x_3957_);
v___x_3960_ = lean_box(0);
v_isShared_3961_ = v_isSharedCheck_3969_;
goto v_resetjp_3959_;
}
v_resetjp_3959_:
{
uint8_t v___x_3962_; 
v___x_3962_ = lean_unbox(v_a_3958_);
lean_dec(v_a_3958_);
if (v___x_3962_ == 0)
{
lean_object* v___x_3963_; lean_object* v___x_3965_; 
lean_dec_ref(v_value_3956_);
v___x_3963_ = lean_box(0);
if (v_isShared_3961_ == 0)
{
lean_ctor_set(v___x_3960_, 0, v___x_3963_);
v___x_3965_ = v___x_3960_;
goto v_reusejp_3964_;
}
else
{
lean_object* v_reuseFailAlloc_3966_; 
v_reuseFailAlloc_3966_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3966_, 0, v___x_3963_);
v___x_3965_ = v_reuseFailAlloc_3966_;
goto v_reusejp_3964_;
}
v_reusejp_3964_:
{
return v___x_3965_;
}
}
else
{
lean_object* v___x_3967_; 
lean_del_object(v___x_3960_);
lean_inc_ref(v_value_3956_);
v___x_3967_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams(v_value_3956_, v_a_3941_, v_a_3942_, v_a_3943_, v_a_3944_, v_a_3945_, v_a_3946_);
if (lean_ptr_tag(v___x_3967_) == 0)
{
lean_object* v___x_3968_; 
lean_dec_ref_known(v___x_3967_, 1);
v___x_3968_ = l_Lean_Compiler_LCNF_UnreachableBranches_interpCode(v_value_3956_, v_a_3941_, v_a_3942_, v_a_3943_, v_a_3944_, v_a_3945_, v_a_3946_);
return v___x_3968_;
}
else
{
lean_dec_ref(v_value_3956_);
return v___x_3967_;
}
}
}
}
else
{
lean_object* v_a_3970_; lean_object* v___x_3972_; uint8_t v_isShared_3973_; uint8_t v_isSharedCheck_3977_; 
lean_dec_ref(v_value_3956_);
v_a_3970_ = lean_ctor_get(v___x_3957_, 0);
v_isSharedCheck_3977_ = !lean_is_exclusive(v___x_3957_);
if (v_isSharedCheck_3977_ == 0)
{
v___x_3972_ = v___x_3957_;
v_isShared_3973_ = v_isSharedCheck_3977_;
goto v_resetjp_3971_;
}
else
{
lean_inc(v_a_3970_);
lean_dec(v___x_3957_);
v___x_3972_ = lean_box(0);
v_isShared_3973_ = v_isSharedCheck_3977_;
goto v_resetjp_3971_;
}
v_resetjp_3971_:
{
lean_object* v___x_3975_; 
if (v_isShared_3973_ == 0)
{
v___x_3975_ = v___x_3972_;
goto v_reusejp_3974_;
}
else
{
lean_object* v_reuseFailAlloc_3976_; 
v_reuseFailAlloc_3976_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3976_, 0, v_a_3970_);
v___x_3975_ = v_reuseFailAlloc_3976_;
goto v_reusejp_3974_;
}
v_reusejp_3974_:
{
return v___x_3975_;
}
}
}
}
else
{
lean_object* v___x_3978_; lean_object* v___x_3980_; 
lean_dec(v_a_3950_);
v___x_3978_ = lean_box(0);
if (v_isShared_3953_ == 0)
{
lean_ctor_set(v___x_3952_, 0, v___x_3978_);
v___x_3980_ = v___x_3952_;
goto v_reusejp_3979_;
}
else
{
lean_object* v_reuseFailAlloc_3981_; 
v_reuseFailAlloc_3981_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3981_, 0, v___x_3978_);
v___x_3980_ = v_reuseFailAlloc_3981_;
goto v_reusejp_3979_;
}
v_reusejp_3979_:
{
return v___x_3980_;
}
}
}
}
else
{
lean_object* v_a_3983_; lean_object* v___x_3985_; uint8_t v_isShared_3986_; uint8_t v_isSharedCheck_3990_; 
v_a_3983_ = lean_ctor_get(v___x_3949_, 0);
v_isSharedCheck_3990_ = !lean_is_exclusive(v___x_3949_);
if (v_isSharedCheck_3990_ == 0)
{
v___x_3985_ = v___x_3949_;
v_isShared_3986_ = v_isSharedCheck_3990_;
goto v_resetjp_3984_;
}
else
{
lean_inc(v_a_3983_);
lean_dec(v___x_3949_);
v___x_3985_ = lean_box(0);
v_isShared_3986_ = v_isSharedCheck_3990_;
goto v_resetjp_3984_;
}
v_resetjp_3984_:
{
lean_object* v___x_3988_; 
if (v_isShared_3986_ == 0)
{
v___x_3988_ = v___x_3985_;
goto v_reusejp_3987_;
}
else
{
lean_object* v_reuseFailAlloc_3989_; 
v_reuseFailAlloc_3989_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3989_, 0, v_a_3983_);
v___x_3988_ = v_reuseFailAlloc_3989_;
goto v_reusejp_3987_;
}
v_reusejp_3987_:
{
return v___x_3988_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_handleFunArg(lean_object* v_arg_3991_, lean_object* v_a_3992_, lean_object* v_a_3993_, lean_object* v_a_3994_, lean_object* v_a_3995_, lean_object* v_a_3996_, lean_object* v_a_3997_){
_start:
{
if (lean_obj_tag(v_arg_3991_) == 1)
{
lean_object* v_fvarId_3999_; lean_object* v___x_4000_; 
v_fvarId_3999_ = lean_ctor_get(v_arg_3991_, 0);
v___x_4000_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_handleFunVar(v_fvarId_3999_, v_a_3992_, v_a_3993_, v_a_3994_, v_a_3995_, v_a_3996_, v_a_3997_);
return v___x_4000_;
}
else
{
lean_object* v___x_4001_; lean_object* v___x_4002_; 
v___x_4001_ = lean_box(0);
v___x_4002_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4002_, 0, v___x_4001_);
return v___x_4002_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_handleFunArg___boxed(lean_object* v_arg_4003_, lean_object* v_a_4004_, lean_object* v_a_4005_, lean_object* v_a_4006_, lean_object* v_a_4007_, lean_object* v_a_4008_, lean_object* v_a_4009_, lean_object* v_a_4010_){
_start:
{
lean_object* v_res_4011_; 
v_res_4011_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_handleFunArg(v_arg_4003_, v_a_4004_, v_a_4005_, v_a_4006_, v_a_4007_, v_a_4008_, v_a_4009_);
lean_dec(v_a_4009_);
lean_dec_ref(v_a_4008_);
lean_dec(v_a_4007_);
lean_dec_ref(v_a_4006_);
lean_dec(v_a_4005_);
lean_dec_ref(v_a_4004_);
lean_dec(v_arg_4003_);
return v_res_4011_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__2___boxed(lean_object* v_as_4012_, lean_object* v_i_4013_, lean_object* v_stop_4014_, lean_object* v_b_4015_, lean_object* v___y_4016_, lean_object* v___y_4017_, lean_object* v___y_4018_, lean_object* v___y_4019_, lean_object* v___y_4020_, lean_object* v___y_4021_, lean_object* v___y_4022_){
_start:
{
size_t v_i_boxed_4023_; size_t v_stop_boxed_4024_; lean_object* v_res_4025_; 
v_i_boxed_4023_ = lean_unbox_usize(v_i_4013_);
lean_dec(v_i_4013_);
v_stop_boxed_4024_ = lean_unbox_usize(v_stop_4014_);
lean_dec(v_stop_4014_);
v_res_4025_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__2(v_as_4012_, v_i_boxed_4023_, v_stop_boxed_4024_, v_b_4015_, v___y_4016_, v___y_4017_, v___y_4018_, v___y_4019_, v___y_4020_, v___y_4021_);
lean_dec(v___y_4021_);
lean_dec_ref(v___y_4020_);
lean_dec(v___y_4019_);
lean_dec_ref(v___y_4018_);
lean_dec(v___y_4017_);
lean_dec_ref(v___y_4016_);
lean_dec_ref(v_as_4012_);
return v_res_4025_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpFunCall___boxed(lean_object* v_funDecl_4026_, lean_object* v_args_4027_, lean_object* v_a_4028_, lean_object* v_a_4029_, lean_object* v_a_4030_, lean_object* v_a_4031_, lean_object* v_a_4032_, lean_object* v_a_4033_, lean_object* v_a_4034_){
_start:
{
lean_object* v_res_4035_; 
v_res_4035_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpFunCall(v_funDecl_4026_, v_args_4027_, v_a_4028_, v_a_4029_, v_a_4030_, v_a_4031_, v_a_4032_, v_a_4033_);
lean_dec(v_a_4033_);
lean_dec_ref(v_a_4032_);
lean_dec(v_a_4031_);
lean_dec_ref(v_a_4030_);
lean_dec(v_a_4029_);
lean_dec_ref(v_a_4028_);
return v_res_4035_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_handleFunVar___boxed(lean_object* v_var_4036_, lean_object* v_a_4037_, lean_object* v_a_4038_, lean_object* v_a_4039_, lean_object* v_a_4040_, lean_object* v_a_4041_, lean_object* v_a_4042_, lean_object* v_a_4043_){
_start:
{
lean_object* v_res_4044_; 
v_res_4044_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_handleFunVar(v_var_4036_, v_a_4037_, v_a_4038_, v_a_4039_, v_a_4040_, v_a_4041_, v_a_4042_);
lean_dec(v_a_4042_);
lean_dec_ref(v_a_4041_);
lean_dec(v_a_4040_);
lean_dec_ref(v_a_4039_);
lean_dec(v_a_4038_);
lean_dec_ref(v_a_4037_);
lean_dec(v_var_4036_);
return v_res_4044_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__8___boxed(lean_object* v_a_4045_, lean_object* v_as_4046_, lean_object* v_sz_4047_, lean_object* v_i_4048_, lean_object* v_b_4049_, lean_object* v___y_4050_, lean_object* v___y_4051_, lean_object* v___y_4052_, lean_object* v___y_4053_, lean_object* v___y_4054_, lean_object* v___y_4055_, lean_object* v___y_4056_){
_start:
{
size_t v_sz_boxed_4057_; size_t v_i_boxed_4058_; lean_object* v_res_4059_; 
v_sz_boxed_4057_ = lean_unbox_usize(v_sz_4047_);
lean_dec(v_sz_4047_);
v_i_boxed_4058_ = lean_unbox_usize(v_i_4048_);
lean_dec(v_i_4048_);
v_res_4059_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__8(v_a_4045_, v_as_4046_, v_sz_boxed_4057_, v_i_boxed_4058_, v_b_4049_, v___y_4050_, v___y_4051_, v___y_4052_, v___y_4053_, v___y_4054_, v___y_4055_);
lean_dec(v___y_4055_);
lean_dec_ref(v___y_4054_);
lean_dec(v___y_4053_);
lean_dec_ref(v___y_4052_);
lean_dec(v___y_4051_);
lean_dec_ref(v___y_4050_);
lean_dec_ref(v_as_4046_);
lean_dec(v_a_4045_);
return v_res_4059_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_interpCode___boxed(lean_object* v_x_4060_, lean_object* v_a_4061_, lean_object* v_a_4062_, lean_object* v_a_4063_, lean_object* v_a_4064_, lean_object* v_a_4065_, lean_object* v_a_4066_, lean_object* v_a_4067_){
_start:
{
lean_object* v_res_4068_; 
v_res_4068_ = l_Lean_Compiler_LCNF_UnreachableBranches_interpCode(v_x_4060_, v_a_4061_, v_a_4062_, v_a_4063_, v_a_4064_, v_a_4065_, v_a_4066_);
lean_dec(v_a_4066_);
lean_dec_ref(v_a_4065_);
lean_dec(v_a_4064_);
lean_dec_ref(v_a_4063_);
lean_dec(v_a_4062_);
lean_dec_ref(v_a_4061_);
return v_res_4068_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue___boxed(lean_object* v_letVal_4069_, lean_object* v_a_4070_, lean_object* v_a_4071_, lean_object* v_a_4072_, lean_object* v_a_4073_, lean_object* v_a_4074_, lean_object* v_a_4075_, lean_object* v_a_4076_){
_start:
{
lean_object* v_res_4077_; 
v_res_4077_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue(v_letVal_4069_, v_a_4070_, v_a_4071_, v_a_4072_, v_a_4073_, v_a_4074_, v_a_4075_);
lean_dec(v_a_4075_);
lean_dec_ref(v_a_4074_);
lean_dec(v_a_4073_);
lean_dec_ref(v_a_4072_);
lean_dec(v_a_4071_);
lean_dec_ref(v_a_4070_);
return v_res_4077_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__0(lean_object* v_inst_4078_, lean_object* v_R_4079_, lean_object* v_a_4080_, lean_object* v_b_4081_){
_start:
{
lean_object* v___x_4082_; 
v___x_4082_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__0___redArg(v_a_4080_, v_b_4081_);
return v___x_4082_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__1(size_t v_sz_4083_, size_t v_i_4084_, lean_object* v_bs_4085_, lean_object* v___y_4086_, lean_object* v___y_4087_, lean_object* v___y_4088_, lean_object* v___y_4089_, lean_object* v___y_4090_, lean_object* v___y_4091_){
_start:
{
lean_object* v___x_4093_; 
v___x_4093_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__1___redArg(v_sz_4083_, v_i_4084_, v_bs_4085_, v___y_4086_, v___y_4087_);
return v___x_4093_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__1___boxed(lean_object* v_sz_4094_, lean_object* v_i_4095_, lean_object* v_bs_4096_, lean_object* v___y_4097_, lean_object* v___y_4098_, lean_object* v___y_4099_, lean_object* v___y_4100_, lean_object* v___y_4101_, lean_object* v___y_4102_, lean_object* v___y_4103_){
_start:
{
size_t v_sz_boxed_4104_; size_t v_i_boxed_4105_; lean_object* v_res_4106_; 
v_sz_boxed_4104_ = lean_unbox_usize(v_sz_4094_);
lean_dec(v_sz_4094_);
v_i_boxed_4105_ = lean_unbox_usize(v_i_4095_);
lean_dec(v_i_4095_);
v_res_4106_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__1(v_sz_boxed_4104_, v_i_boxed_4105_, v_bs_4096_, v___y_4097_, v___y_4098_, v___y_4099_, v___y_4100_, v___y_4101_, v___y_4102_);
lean_dec(v___y_4102_);
lean_dec_ref(v___y_4101_);
lean_dec(v___y_4100_);
lean_dec_ref(v___y_4099_);
lean_dec(v___y_4098_);
lean_dec_ref(v___y_4097_);
return v_res_4106_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__6(lean_object* v_as_4107_, size_t v_i_4108_, size_t v_stop_4109_, lean_object* v_b_4110_, lean_object* v___y_4111_, lean_object* v___y_4112_, lean_object* v___y_4113_, lean_object* v___y_4114_, lean_object* v___y_4115_, lean_object* v___y_4116_){
_start:
{
lean_object* v___x_4118_; 
v___x_4118_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__6___redArg(v_as_4107_, v_i_4108_, v_stop_4109_, v_b_4110_, v___y_4111_, v___y_4112_, v___y_4116_);
return v___x_4118_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__6___boxed(lean_object* v_as_4119_, lean_object* v_i_4120_, lean_object* v_stop_4121_, lean_object* v_b_4122_, lean_object* v___y_4123_, lean_object* v___y_4124_, lean_object* v___y_4125_, lean_object* v___y_4126_, lean_object* v___y_4127_, lean_object* v___y_4128_, lean_object* v___y_4129_){
_start:
{
size_t v_i_boxed_4130_; size_t v_stop_boxed_4131_; lean_object* v_res_4132_; 
v_i_boxed_4130_ = lean_unbox_usize(v_i_4120_);
lean_dec(v_i_4120_);
v_stop_boxed_4131_ = lean_unbox_usize(v_stop_4121_);
lean_dec(v_stop_4121_);
v_res_4132_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__6(v_as_4119_, v_i_boxed_4130_, v_stop_boxed_4131_, v_b_4122_, v___y_4123_, v___y_4124_, v___y_4125_, v___y_4126_, v___y_4127_, v___y_4128_);
lean_dec(v___y_4128_);
lean_dec_ref(v___y_4127_);
lean_dec(v___y_4126_);
lean_dec_ref(v___y_4125_);
lean_dec(v___y_4124_);
lean_dec_ref(v___y_4123_);
lean_dec_ref(v_as_4119_);
return v_res_4132_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__7(lean_object* v_as_4133_, size_t v_i_4134_, size_t v_stop_4135_, lean_object* v_b_4136_, lean_object* v___y_4137_, lean_object* v___y_4138_, lean_object* v___y_4139_, lean_object* v___y_4140_, lean_object* v___y_4141_, lean_object* v___y_4142_){
_start:
{
lean_object* v___x_4144_; 
v___x_4144_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__7___redArg(v_as_4133_, v_i_4134_, v_stop_4135_, v_b_4136_, v___y_4137_, v___y_4138_, v___y_4142_);
return v___x_4144_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__7___boxed(lean_object* v_as_4145_, lean_object* v_i_4146_, lean_object* v_stop_4147_, lean_object* v_b_4148_, lean_object* v___y_4149_, lean_object* v___y_4150_, lean_object* v___y_4151_, lean_object* v___y_4152_, lean_object* v___y_4153_, lean_object* v___y_4154_, lean_object* v___y_4155_){
_start:
{
size_t v_i_boxed_4156_; size_t v_stop_boxed_4157_; lean_object* v_res_4158_; 
v_i_boxed_4156_ = lean_unbox_usize(v_i_4146_);
lean_dec(v_i_4146_);
v_stop_boxed_4157_ = lean_unbox_usize(v_stop_4147_);
lean_dec(v_stop_4147_);
v_res_4158_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__7(v_as_4145_, v_i_boxed_4156_, v_stop_boxed_4157_, v_b_4148_, v___y_4149_, v___y_4150_, v___y_4151_, v___y_4152_, v___y_4153_, v___y_4154_);
lean_dec(v___y_4154_);
lean_dec_ref(v___y_4153_);
lean_dec(v___y_4152_);
lean_dec_ref(v___y_4151_);
lean_dec(v___y_4150_);
lean_dec_ref(v___y_4149_);
lean_dec_ref(v_as_4145_);
return v_res_4158_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_4159_; lean_object* v___x_4160_; lean_object* v___x_4161_; 
v___x_4159_ = lean_unsigned_to_nat(32u);
v___x_4160_ = lean_mk_empty_array_with_capacity(v___x_4159_);
v___x_4161_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4161_, 0, v___x_4160_);
return v___x_4161_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0___redArg___closed__1(void){
_start:
{
size_t v___x_4162_; lean_object* v___x_4163_; lean_object* v___x_4164_; lean_object* v___x_4165_; lean_object* v___x_4166_; lean_object* v___x_4167_; 
v___x_4162_ = ((size_t)5ULL);
v___x_4163_ = lean_unsigned_to_nat(0u);
v___x_4164_ = lean_unsigned_to_nat(32u);
v___x_4165_ = lean_mk_empty_array_with_capacity(v___x_4164_);
v___x_4166_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0___redArg___closed__0, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0___redArg___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0___redArg___closed__0);
v___x_4167_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_4167_, 0, v___x_4166_);
lean_ctor_set(v___x_4167_, 1, v___x_4165_);
lean_ctor_set(v___x_4167_, 2, v___x_4163_);
lean_ctor_set(v___x_4167_, 3, v___x_4163_);
lean_ctor_set_usize(v___x_4167_, 4, v___x_4162_);
return v___x_4167_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0___redArg(lean_object* v___y_4168_){
_start:
{
lean_object* v___x_4170_; lean_object* v_traceState_4171_; lean_object* v_traces_4172_; lean_object* v___x_4173_; lean_object* v_traceState_4174_; lean_object* v_env_4175_; lean_object* v_nextMacroScope_4176_; lean_object* v_ngen_4177_; lean_object* v_auxDeclNGen_4178_; lean_object* v_cache_4179_; lean_object* v_recordedDeps_4180_; lean_object* v_messages_4181_; lean_object* v_infoState_4182_; lean_object* v_snapshotTasks_4183_; lean_object* v___x_4185_; uint8_t v_isShared_4186_; uint8_t v_isSharedCheck_4202_; 
v___x_4170_ = lean_st_ref_get(v___y_4168_);
v_traceState_4171_ = lean_ctor_get(v___x_4170_, 4);
lean_inc_ref(v_traceState_4171_);
lean_dec(v___x_4170_);
v_traces_4172_ = lean_ctor_get(v_traceState_4171_, 0);
lean_inc_ref(v_traces_4172_);
lean_dec_ref(v_traceState_4171_);
v___x_4173_ = lean_st_ref_take(v___y_4168_);
v_traceState_4174_ = lean_ctor_get(v___x_4173_, 4);
v_env_4175_ = lean_ctor_get(v___x_4173_, 0);
v_nextMacroScope_4176_ = lean_ctor_get(v___x_4173_, 1);
v_ngen_4177_ = lean_ctor_get(v___x_4173_, 2);
v_auxDeclNGen_4178_ = lean_ctor_get(v___x_4173_, 3);
v_cache_4179_ = lean_ctor_get(v___x_4173_, 5);
v_recordedDeps_4180_ = lean_ctor_get(v___x_4173_, 6);
v_messages_4181_ = lean_ctor_get(v___x_4173_, 7);
v_infoState_4182_ = lean_ctor_get(v___x_4173_, 8);
v_snapshotTasks_4183_ = lean_ctor_get(v___x_4173_, 9);
v_isSharedCheck_4202_ = !lean_is_exclusive(v___x_4173_);
if (v_isSharedCheck_4202_ == 0)
{
v___x_4185_ = v___x_4173_;
v_isShared_4186_ = v_isSharedCheck_4202_;
goto v_resetjp_4184_;
}
else
{
lean_inc(v_snapshotTasks_4183_);
lean_inc(v_infoState_4182_);
lean_inc(v_messages_4181_);
lean_inc(v_recordedDeps_4180_);
lean_inc(v_cache_4179_);
lean_inc(v_traceState_4174_);
lean_inc(v_auxDeclNGen_4178_);
lean_inc(v_ngen_4177_);
lean_inc(v_nextMacroScope_4176_);
lean_inc(v_env_4175_);
lean_dec(v___x_4173_);
v___x_4185_ = lean_box(0);
v_isShared_4186_ = v_isSharedCheck_4202_;
goto v_resetjp_4184_;
}
v_resetjp_4184_:
{
uint64_t v_tid_4187_; lean_object* v___x_4189_; uint8_t v_isShared_4190_; uint8_t v_isSharedCheck_4200_; 
v_tid_4187_ = lean_ctor_get_uint64(v_traceState_4174_, sizeof(void*)*1);
v_isSharedCheck_4200_ = !lean_is_exclusive(v_traceState_4174_);
if (v_isSharedCheck_4200_ == 0)
{
lean_object* v_unused_4201_; 
v_unused_4201_ = lean_ctor_get(v_traceState_4174_, 0);
lean_dec(v_unused_4201_);
v___x_4189_ = v_traceState_4174_;
v_isShared_4190_ = v_isSharedCheck_4200_;
goto v_resetjp_4188_;
}
else
{
lean_dec(v_traceState_4174_);
v___x_4189_ = lean_box(0);
v_isShared_4190_ = v_isSharedCheck_4200_;
goto v_resetjp_4188_;
}
v_resetjp_4188_:
{
lean_object* v___x_4191_; lean_object* v___x_4193_; 
v___x_4191_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0___redArg___closed__1);
if (v_isShared_4190_ == 0)
{
lean_ctor_set(v___x_4189_, 0, v___x_4191_);
v___x_4193_ = v___x_4189_;
goto v_reusejp_4192_;
}
else
{
lean_object* v_reuseFailAlloc_4199_; 
v_reuseFailAlloc_4199_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_4199_, 0, v___x_4191_);
lean_ctor_set_uint64(v_reuseFailAlloc_4199_, sizeof(void*)*1, v_tid_4187_);
v___x_4193_ = v_reuseFailAlloc_4199_;
goto v_reusejp_4192_;
}
v_reusejp_4192_:
{
lean_object* v___x_4195_; 
if (v_isShared_4186_ == 0)
{
lean_ctor_set(v___x_4185_, 4, v___x_4193_);
v___x_4195_ = v___x_4185_;
goto v_reusejp_4194_;
}
else
{
lean_object* v_reuseFailAlloc_4198_; 
v_reuseFailAlloc_4198_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4198_, 0, v_env_4175_);
lean_ctor_set(v_reuseFailAlloc_4198_, 1, v_nextMacroScope_4176_);
lean_ctor_set(v_reuseFailAlloc_4198_, 2, v_ngen_4177_);
lean_ctor_set(v_reuseFailAlloc_4198_, 3, v_auxDeclNGen_4178_);
lean_ctor_set(v_reuseFailAlloc_4198_, 4, v___x_4193_);
lean_ctor_set(v_reuseFailAlloc_4198_, 5, v_cache_4179_);
lean_ctor_set(v_reuseFailAlloc_4198_, 6, v_recordedDeps_4180_);
lean_ctor_set(v_reuseFailAlloc_4198_, 7, v_messages_4181_);
lean_ctor_set(v_reuseFailAlloc_4198_, 8, v_infoState_4182_);
lean_ctor_set(v_reuseFailAlloc_4198_, 9, v_snapshotTasks_4183_);
v___x_4195_ = v_reuseFailAlloc_4198_;
goto v_reusejp_4194_;
}
v_reusejp_4194_:
{
lean_object* v___x_4196_; lean_object* v___x_4197_; 
v___x_4196_ = lean_st_ref_put(v___y_4168_, v___x_4195_);
v___x_4197_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4197_, 0, v_traces_4172_);
return v___x_4197_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0___redArg___boxed(lean_object* v___y_4203_, lean_object* v___y_4204_){
_start:
{
lean_object* v_res_4205_; 
v_res_4205_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0___redArg(v___y_4203_);
lean_dec(v___y_4203_);
return v_res_4205_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0(lean_object* v___y_4206_, lean_object* v___y_4207_, lean_object* v___y_4208_, lean_object* v___y_4209_, lean_object* v___y_4210_, lean_object* v___y_4211_){
_start:
{
lean_object* v___x_4213_; 
v___x_4213_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0___redArg(v___y_4211_);
return v___x_4213_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0___boxed(lean_object* v___y_4214_, lean_object* v___y_4215_, lean_object* v___y_4216_, lean_object* v___y_4217_, lean_object* v___y_4218_, lean_object* v___y_4219_, lean_object* v___y_4220_){
_start:
{
lean_object* v_res_4221_; 
v_res_4221_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0(v___y_4214_, v___y_4215_, v___y_4216_, v___y_4217_, v___y_4218_, v___y_4219_);
lean_dec(v___y_4219_);
lean_dec_ref(v___y_4218_);
lean_dec(v___y_4217_);
lean_dec_ref(v___y_4216_);
lean_dec(v___y_4215_);
lean_dec_ref(v___y_4214_);
return v_res_4221_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__1(lean_object* v_opts_4222_, lean_object* v_opt_4223_){
_start:
{
lean_object* v_name_4224_; lean_object* v_defValue_4225_; lean_object* v_map_4226_; lean_object* v___x_4227_; 
v_name_4224_ = lean_ctor_get(v_opt_4223_, 0);
v_defValue_4225_ = lean_ctor_get(v_opt_4223_, 1);
v_map_4226_ = lean_ctor_get(v_opts_4222_, 0);
v___x_4227_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_4226_, v_name_4224_);
if (!lean_is_scalar(v___x_4227_))
{
lean_object* v_val_4229_; 
v_val_4229_ = lean_ctor_get(v___x_4227_, 0);
lean_inc(v_val_4229_);
lean_dec_ref_known(v___x_4227_, 1);
if (lean_obj_tag(v_val_4229_) == 1)
{
uint8_t v_v_4230_; 
v_v_4230_ = lean_ctor_get_uint8(v_val_4229_, 0);
lean_dec_ref_known(v_val_4229_, 0);
return v_v_4230_;
}
else
{
uint8_t v___x_4231_; 
lean_dec(v_val_4229_);
v___x_4231_ = lean_unbox(v_defValue_4225_);
return v___x_4231_;
}
}
else
{
uint8_t v___x_4228_; 
v___x_4228_ = lean_unbox(v_defValue_4225_);
return v___x_4228_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__1___boxed(lean_object* v_opts_4232_, lean_object* v_opt_4233_){
_start:
{
uint8_t v_res_4234_; lean_object* v_r_4235_; 
v_res_4234_ = l_Lean_Option_get___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__1(v_opts_4232_, v_opt_4233_);
lean_dec_ref(v_opt_4233_);
lean_dec_ref(v_opts_4232_);
v_r_4235_ = lean_box(v_res_4234_);
return v_r_4235_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_4237_; lean_object* v___x_4238_; 
v___x_4237_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___lam__0___closed__0));
v___x_4238_ = l_Lean_stringToMessageData(v___x_4237_);
return v___x_4238_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___lam__0(lean_object* v_name_4239_, lean_object* v_x_4240_, lean_object* v___y_4241_, lean_object* v___y_4242_, lean_object* v___y_4243_, lean_object* v___y_4244_, lean_object* v___y_4245_, lean_object* v___y_4246_){
_start:
{
lean_object* v___x_4248_; lean_object* v___x_4249_; lean_object* v___x_4250_; lean_object* v___x_4251_; 
v___x_4248_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___lam__0___closed__1, &l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___lam__0___closed__1_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___lam__0___closed__1);
v___x_4249_ = l_Lean_MessageData_ofName(v_name_4239_);
v___x_4250_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4250_, 0, v___x_4248_);
lean_ctor_set(v___x_4250_, 1, v___x_4249_);
v___x_4251_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4251_, 0, v___x_4250_);
return v___x_4251_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___lam__0___boxed(lean_object* v_name_4252_, lean_object* v_x_4253_, lean_object* v___y_4254_, lean_object* v___y_4255_, lean_object* v___y_4256_, lean_object* v___y_4257_, lean_object* v___y_4258_, lean_object* v___y_4259_, lean_object* v___y_4260_){
_start:
{
lean_object* v_res_4261_; 
v_res_4261_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___lam__0(v_name_4252_, v_x_4253_, v___y_4254_, v___y_4255_, v___y_4256_, v___y_4257_, v___y_4258_, v___y_4259_);
lean_dec(v___y_4259_);
lean_dec_ref(v___y_4258_);
lean_dec(v___y_4257_);
lean_dec_ref(v___y_4256_);
lean_dec(v___y_4255_);
lean_dec_ref(v___y_4254_);
lean_dec_ref(v_x_4253_);
return v_res_4261_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__5(lean_object* v_opts_4262_, lean_object* v_opt_4263_){
_start:
{
lean_object* v_name_4264_; lean_object* v_defValue_4265_; lean_object* v_map_4266_; lean_object* v___x_4267_; 
v_name_4264_ = lean_ctor_get(v_opt_4263_, 0);
v_defValue_4265_ = lean_ctor_get(v_opt_4263_, 1);
v_map_4266_ = lean_ctor_get(v_opts_4262_, 0);
v___x_4267_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_4266_, v_name_4264_);
if (!lean_is_scalar(v___x_4267_))
{
lean_object* v_val_4268_; 
v_val_4268_ = lean_ctor_get(v___x_4267_, 0);
lean_inc(v_val_4268_);
lean_dec_ref_known(v___x_4267_, 1);
if (lean_obj_tag(v_val_4268_) == 3)
{
lean_object* v_v_4269_; 
v_v_4269_ = lean_ctor_get(v_val_4268_, 0);
lean_inc(v_v_4269_);
lean_dec_ref_known(v_val_4268_, 1);
return v_v_4269_;
}
else
{
lean_dec(v_val_4268_);
lean_inc(v_defValue_4265_);
return v_defValue_4265_;
}
}
else
{
lean_inc(v_defValue_4265_);
return v_defValue_4265_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__5___boxed(lean_object* v_opts_4270_, lean_object* v_opt_4271_){
_start:
{
lean_object* v_res_4272_; 
v_res_4272_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__5(v_opts_4270_, v_opt_4271_);
lean_dec_ref(v_opt_4271_);
lean_dec_ref(v_opts_4270_);
return v_res_4272_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__4(lean_object* v_e_4273_){
_start:
{
if (lean_ptr_tag(v_e_4273_) == 0)
{
uint8_t v___x_4274_; 
v___x_4274_ = 2;
return v___x_4274_;
}
else
{
uint8_t v___x_4275_; 
v___x_4275_ = 0;
return v___x_4275_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__4___boxed(lean_object* v_e_4276_){
_start:
{
uint8_t v_res_4277_; lean_object* v_r_4278_; 
v_res_4277_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__4(v_e_4276_);
lean_dec_ref(v_e_4276_);
v_r_4278_ = lean_box(v_res_4277_);
return v_r_4278_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__3___redArg(lean_object* v_x_4279_){
_start:
{
if (lean_ptr_tag(v_x_4279_) == 0)
{
lean_object* v_a_4281_; lean_object* v___x_4283_; uint8_t v_isShared_4284_; uint8_t v_isSharedCheck_4288_; 
v_a_4281_ = lean_ctor_get(v_x_4279_, 0);
v_isSharedCheck_4288_ = !lean_is_exclusive(v_x_4279_);
if (v_isSharedCheck_4288_ == 0)
{
v___x_4283_ = v_x_4279_;
v_isShared_4284_ = v_isSharedCheck_4288_;
goto v_resetjp_4282_;
}
else
{
lean_inc(v_a_4281_);
lean_dec(v_x_4279_);
v___x_4283_ = lean_box(0);
v_isShared_4284_ = v_isSharedCheck_4288_;
goto v_resetjp_4282_;
}
v_resetjp_4282_:
{
lean_object* v___x_4286_; 
if (v_isShared_4284_ == 0)
{
lean_ctor_set_tag(v___x_4283_, 1);
v___x_4286_ = v___x_4283_;
goto v_reusejp_4285_;
}
else
{
lean_object* v_reuseFailAlloc_4287_; 
v_reuseFailAlloc_4287_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4287_, 0, v_a_4281_);
v___x_4286_ = v_reuseFailAlloc_4287_;
goto v_reusejp_4285_;
}
v_reusejp_4285_:
{
return v___x_4286_;
}
}
}
else
{
lean_object* v_a_4289_; lean_object* v___x_4291_; uint8_t v_isShared_4292_; uint8_t v_isSharedCheck_4296_; 
v_a_4289_ = lean_ctor_get(v_x_4279_, 0);
v_isSharedCheck_4296_ = !lean_is_exclusive(v_x_4279_);
if (v_isSharedCheck_4296_ == 0)
{
v___x_4291_ = v_x_4279_;
v_isShared_4292_ = v_isSharedCheck_4296_;
goto v_resetjp_4290_;
}
else
{
lean_inc(v_a_4289_);
lean_dec(v_x_4279_);
v___x_4291_ = lean_box(0);
v_isShared_4292_ = v_isSharedCheck_4296_;
goto v_resetjp_4290_;
}
v_resetjp_4290_:
{
lean_object* v___x_4294_; 
if (v_isShared_4292_ == 0)
{
lean_ctor_set_tag(v___x_4291_, 0);
v___x_4294_ = v___x_4291_;
goto v_reusejp_4293_;
}
else
{
lean_object* v_reuseFailAlloc_4295_; 
v_reuseFailAlloc_4295_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4295_, 0, v_a_4289_);
v___x_4294_ = v_reuseFailAlloc_4295_;
goto v_reusejp_4293_;
}
v_reusejp_4293_:
{
return v___x_4294_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__3___redArg___boxed(lean_object* v_x_4297_, lean_object* v___y_4298_){
_start:
{
lean_object* v_res_4299_; 
v_res_4299_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__3___redArg(v_x_4297_);
return v_res_4299_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2_spec__3(size_t v_sz_4300_, size_t v_i_4301_, lean_object* v_bs_4302_){
_start:
{
uint8_t v___x_4303_; 
v___x_4303_ = lean_usize_dec_lt(v_i_4301_, v_sz_4300_);
if (v___x_4303_ == 0)
{
return v_bs_4302_;
}
else
{
lean_object* v_v_4304_; lean_object* v_msg_4305_; lean_object* v___x_4306_; lean_object* v_bs_x27_4307_; size_t v___x_4308_; size_t v___x_4309_; lean_object* v___x_4310_; 
v_v_4304_ = lean_array_uget_borrowed(v_bs_4302_, v_i_4301_);
v_msg_4305_ = lean_ctor_get(v_v_4304_, 1);
lean_inc_ref(v_msg_4305_);
v___x_4306_ = lean_unsigned_to_nat(0u);
v_bs_x27_4307_ = lean_array_uset(v_bs_4302_, v_i_4301_, v___x_4306_);
v___x_4308_ = ((size_t)1ULL);
v___x_4309_ = lean_usize_add(v_i_4301_, v___x_4308_);
v___x_4310_ = lean_array_uset(v_bs_x27_4307_, v_i_4301_, v_msg_4305_);
v_i_4301_ = v___x_4309_;
v_bs_4302_ = v___x_4310_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2_spec__3___boxed(lean_object* v_sz_4312_, lean_object* v_i_4313_, lean_object* v_bs_4314_){
_start:
{
size_t v_sz_boxed_4315_; size_t v_i_boxed_4316_; lean_object* v_res_4317_; 
v_sz_boxed_4315_ = lean_unbox_usize(v_sz_4312_);
lean_dec(v_sz_4312_);
v_i_boxed_4316_ = lean_unbox_usize(v_i_4313_);
lean_dec(v_i_4313_);
v_res_4317_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2_spec__3(v_sz_boxed_4315_, v_i_boxed_4316_, v_bs_4314_);
return v_res_4317_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_4318_; lean_object* v___x_4319_; 
v___x_4318_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__3___closed__0_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__3___closed__0_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__3___closed__0_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_);
v___x_4319_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4319_, 0, v___x_4318_);
return v___x_4319_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg___closed__1(void){
_start:
{
lean_object* v___x_4320_; lean_object* v___x_4321_; lean_object* v___x_4322_; 
v___x_4320_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg___closed__0, &l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg___closed__0);
v___x_4321_ = lean_unsigned_to_nat(0u);
v___x_4322_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_4322_, 0, v___x_4321_);
lean_ctor_set(v___x_4322_, 1, v___x_4321_);
lean_ctor_set(v___x_4322_, 2, v___x_4321_);
lean_ctor_set(v___x_4322_, 3, v___x_4321_);
lean_ctor_set(v___x_4322_, 4, v___x_4320_);
lean_ctor_set(v___x_4322_, 5, v___x_4320_);
lean_ctor_set(v___x_4322_, 6, v___x_4320_);
lean_ctor_set(v___x_4322_, 7, v___x_4320_);
lean_ctor_set(v___x_4322_, 8, v___x_4320_);
lean_ctor_set(v___x_4322_, 9, v___x_4320_);
lean_ctor_set(v___x_4322_, 10, v___x_4320_);
return v___x_4322_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg(lean_object* v_oldTraces_4323_, lean_object* v_data_4324_, lean_object* v_ref_4325_, lean_object* v_msg_4326_, lean_object* v___y_4327_, lean_object* v___y_4328_, lean_object* v___y_4329_, lean_object* v___y_4330_){
_start:
{
lean_object* v_toCold_4332_; lean_object* v_currRecDepth_4333_; lean_object* v_ref_4334_; uint16_t v_optionFlags_4335_; uint8_t v_suppressElabErrors_4336_; uint8_t v_checkDeprecated_4337_; uint8_t v_isRecordingDeps_4338_; lean_object* v_ref_4339_; lean_object* v___x_4340_; lean_object* v___x_4341_; lean_object* v_traceState_4342_; lean_object* v_traces_4343_; lean_object* v___x_4344_; size_t v_sz_4345_; size_t v___x_4346_; lean_object* v___x_4347_; lean_object* v_msg_4348_; lean_object* v___x_4349_; lean_object* v_env_4350_; lean_object* v___x_4351_; lean_object* v___x_4352_; 
v_toCold_4332_ = lean_ctor_get(v___y_4329_, 0);
v_currRecDepth_4333_ = lean_ctor_get(v___y_4329_, 1);
v_ref_4334_ = lean_ctor_get(v___y_4329_, 2);
v_optionFlags_4335_ = lean_ctor_get_uint16(v___y_4329_, sizeof(void*)*3);
v_suppressElabErrors_4336_ = lean_ctor_get_uint8(v___y_4329_, sizeof(void*)*3 + 2);
v_checkDeprecated_4337_ = lean_ctor_get_uint8(v___y_4329_, sizeof(void*)*3 + 3);
v_isRecordingDeps_4338_ = lean_ctor_get_uint8(v___y_4329_, sizeof(void*)*3 + 4);
v_ref_4339_ = l_Lean_replaceRef(v_ref_4325_, v_ref_4334_);
lean_inc(v_currRecDepth_4333_);
lean_inc_ref(v_toCold_4332_);
v___x_4340_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_4340_, 0, v_toCold_4332_);
lean_ctor_set(v___x_4340_, 1, v_currRecDepth_4333_);
lean_ctor_set(v___x_4340_, 2, v_ref_4339_);
lean_ctor_set_uint16(v___x_4340_, sizeof(void*)*3, v_optionFlags_4335_);
lean_ctor_set_uint8(v___x_4340_, sizeof(void*)*3 + 2, v_suppressElabErrors_4336_);
lean_ctor_set_uint8(v___x_4340_, sizeof(void*)*3 + 3, v_checkDeprecated_4337_);
lean_ctor_set_uint8(v___x_4340_, sizeof(void*)*3 + 4, v_isRecordingDeps_4338_);
v___x_4341_ = lean_st_ref_get(v___y_4330_);
v_traceState_4342_ = lean_ctor_get(v___x_4341_, 4);
lean_inc_ref(v_traceState_4342_);
lean_dec(v___x_4341_);
v_traces_4343_ = lean_ctor_get(v_traceState_4342_, 0);
lean_inc_ref(v_traces_4343_);
lean_dec_ref(v_traceState_4342_);
v___x_4344_ = l_Lean_PersistentArray_toArray___redArg(v_traces_4343_);
lean_dec_ref(v_traces_4343_);
v_sz_4345_ = lean_array_size(v___x_4344_);
v___x_4346_ = ((size_t)0ULL);
v___x_4347_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2_spec__3(v_sz_4345_, v___x_4346_, v___x_4344_);
v_msg_4348_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v_msg_4348_, 0, v_data_4324_);
lean_ctor_set(v_msg_4348_, 1, v_msg_4326_);
lean_ctor_set(v_msg_4348_, 2, v___x_4347_);
v___x_4349_ = lean_st_ref_get(v___y_4330_);
v_env_4350_ = lean_ctor_get(v___x_4349_, 0);
lean_inc_ref(v_env_4350_);
lean_dec(v___x_4349_);
v___x_4351_ = lean_st_ref_get(v___y_4328_);
v___x_4352_ = l_Lean_Compiler_LCNF_getPurity___redArg(v___y_4327_);
if (lean_ptr_tag(v___x_4352_) == 0)
{
lean_object* v_a_4353_; lean_object* v___x_4355_; uint8_t v_isShared_4356_; uint8_t v_isSharedCheck_4405_; 
v_a_4353_ = lean_ctor_get(v___x_4352_, 0);
v_isSharedCheck_4405_ = !lean_is_exclusive(v___x_4352_);
if (v_isSharedCheck_4405_ == 0)
{
v___x_4355_ = v___x_4352_;
v_isShared_4356_ = v_isSharedCheck_4405_;
goto v_resetjp_4354_;
}
else
{
lean_inc(v_a_4353_);
lean_dec(v___x_4352_);
v___x_4355_ = lean_box(0);
v_isShared_4356_ = v_isSharedCheck_4405_;
goto v_resetjp_4354_;
}
v_resetjp_4354_:
{
lean_object* v_lctx_4357_; lean_object* v___x_4359_; uint8_t v_isShared_4360_; uint8_t v_isSharedCheck_4403_; 
v_lctx_4357_ = lean_ctor_get(v___x_4351_, 0);
v_isSharedCheck_4403_ = !lean_is_exclusive(v___x_4351_);
if (v_isSharedCheck_4403_ == 0)
{
lean_object* v_unused_4404_; 
v_unused_4404_ = lean_ctor_get(v___x_4351_, 1);
lean_dec(v_unused_4404_);
v___x_4359_ = v___x_4351_;
v_isShared_4360_ = v_isSharedCheck_4403_;
goto v_resetjp_4358_;
}
else
{
lean_inc(v_lctx_4357_);
lean_dec(v___x_4351_);
v___x_4359_ = lean_box(0);
v_isShared_4360_ = v_isSharedCheck_4403_;
goto v_resetjp_4358_;
}
v_resetjp_4358_:
{
uint8_t v___x_4361_; lean_object* v___x_4362_; lean_object* v___x_4363_; lean_object* v___x_4364_; lean_object* v___x_4365_; lean_object* v___x_4367_; 
v___x_4361_ = lean_unbox(v_a_4353_);
lean_dec(v_a_4353_);
v___x_4362_ = l_Lean_Compiler_LCNF_LCtx_toLocalContext(v_lctx_4357_, v___x_4361_);
lean_dec_ref(v_lctx_4357_);
v___x_4363_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___x_4340_);
lean_dec_ref_known(v___x_4340_, 3);
v___x_4364_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg___closed__1);
v___x_4365_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_4365_, 0, v_env_4350_);
lean_ctor_set(v___x_4365_, 1, v___x_4364_);
lean_ctor_set(v___x_4365_, 2, v___x_4362_);
lean_ctor_set(v___x_4365_, 3, v___x_4363_);
if (v_isShared_4360_ == 0)
{
lean_ctor_set_tag(v___x_4359_, 3);
lean_ctor_set(v___x_4359_, 1, v_msg_4348_);
lean_ctor_set(v___x_4359_, 0, v___x_4365_);
v___x_4367_ = v___x_4359_;
goto v_reusejp_4366_;
}
else
{
lean_object* v_reuseFailAlloc_4402_; 
v_reuseFailAlloc_4402_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4402_, 0, v___x_4365_);
lean_ctor_set(v_reuseFailAlloc_4402_, 1, v_msg_4348_);
v___x_4367_ = v_reuseFailAlloc_4402_;
goto v_reusejp_4366_;
}
v_reusejp_4366_:
{
lean_object* v___x_4368_; lean_object* v_traceState_4369_; lean_object* v_env_4370_; lean_object* v_nextMacroScope_4371_; lean_object* v_ngen_4372_; lean_object* v_auxDeclNGen_4373_; lean_object* v_cache_4374_; lean_object* v_recordedDeps_4375_; lean_object* v_messages_4376_; lean_object* v_infoState_4377_; lean_object* v_snapshotTasks_4378_; lean_object* v___x_4380_; uint8_t v_isShared_4381_; uint8_t v_isSharedCheck_4401_; 
v___x_4368_ = lean_st_ref_take(v___y_4330_);
v_traceState_4369_ = lean_ctor_get(v___x_4368_, 4);
v_env_4370_ = lean_ctor_get(v___x_4368_, 0);
v_nextMacroScope_4371_ = lean_ctor_get(v___x_4368_, 1);
v_ngen_4372_ = lean_ctor_get(v___x_4368_, 2);
v_auxDeclNGen_4373_ = lean_ctor_get(v___x_4368_, 3);
v_cache_4374_ = lean_ctor_get(v___x_4368_, 5);
v_recordedDeps_4375_ = lean_ctor_get(v___x_4368_, 6);
v_messages_4376_ = lean_ctor_get(v___x_4368_, 7);
v_infoState_4377_ = lean_ctor_get(v___x_4368_, 8);
v_snapshotTasks_4378_ = lean_ctor_get(v___x_4368_, 9);
v_isSharedCheck_4401_ = !lean_is_exclusive(v___x_4368_);
if (v_isSharedCheck_4401_ == 0)
{
v___x_4380_ = v___x_4368_;
v_isShared_4381_ = v_isSharedCheck_4401_;
goto v_resetjp_4379_;
}
else
{
lean_inc(v_snapshotTasks_4378_);
lean_inc(v_infoState_4377_);
lean_inc(v_messages_4376_);
lean_inc(v_recordedDeps_4375_);
lean_inc(v_cache_4374_);
lean_inc(v_traceState_4369_);
lean_inc(v_auxDeclNGen_4373_);
lean_inc(v_ngen_4372_);
lean_inc(v_nextMacroScope_4371_);
lean_inc(v_env_4370_);
lean_dec(v___x_4368_);
v___x_4380_ = lean_box(0);
v_isShared_4381_ = v_isSharedCheck_4401_;
goto v_resetjp_4379_;
}
v_resetjp_4379_:
{
uint64_t v_tid_4382_; lean_object* v___x_4384_; uint8_t v_isShared_4385_; uint8_t v_isSharedCheck_4399_; 
v_tid_4382_ = lean_ctor_get_uint64(v_traceState_4369_, sizeof(void*)*1);
v_isSharedCheck_4399_ = !lean_is_exclusive(v_traceState_4369_);
if (v_isSharedCheck_4399_ == 0)
{
lean_object* v_unused_4400_; 
v_unused_4400_ = lean_ctor_get(v_traceState_4369_, 0);
lean_dec(v_unused_4400_);
v___x_4384_ = v_traceState_4369_;
v_isShared_4385_ = v_isSharedCheck_4399_;
goto v_resetjp_4383_;
}
else
{
lean_dec(v_traceState_4369_);
v___x_4384_ = lean_box(0);
v_isShared_4385_ = v_isSharedCheck_4399_;
goto v_resetjp_4383_;
}
v_resetjp_4383_:
{
lean_object* v___x_4386_; lean_object* v___x_4387_; lean_object* v___x_4388_; lean_object* v___x_4390_; 
v___x_4386_ = lean_box(0);
v___x_4387_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4387_, 0, v_ref_4325_);
lean_ctor_set(v___x_4387_, 1, v___x_4367_);
v___x_4388_ = l_Lean_PersistentArray_push___redArg(v_oldTraces_4323_, v___x_4387_);
if (v_isShared_4385_ == 0)
{
lean_ctor_set(v___x_4384_, 0, v___x_4388_);
v___x_4390_ = v___x_4384_;
goto v_reusejp_4389_;
}
else
{
lean_object* v_reuseFailAlloc_4398_; 
v_reuseFailAlloc_4398_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_4398_, 0, v___x_4388_);
lean_ctor_set_uint64(v_reuseFailAlloc_4398_, sizeof(void*)*1, v_tid_4382_);
v___x_4390_ = v_reuseFailAlloc_4398_;
goto v_reusejp_4389_;
}
v_reusejp_4389_:
{
lean_object* v___x_4392_; 
if (v_isShared_4381_ == 0)
{
lean_ctor_set(v___x_4380_, 4, v___x_4390_);
v___x_4392_ = v___x_4380_;
goto v_reusejp_4391_;
}
else
{
lean_object* v_reuseFailAlloc_4397_; 
v_reuseFailAlloc_4397_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4397_, 0, v_env_4370_);
lean_ctor_set(v_reuseFailAlloc_4397_, 1, v_nextMacroScope_4371_);
lean_ctor_set(v_reuseFailAlloc_4397_, 2, v_ngen_4372_);
lean_ctor_set(v_reuseFailAlloc_4397_, 3, v_auxDeclNGen_4373_);
lean_ctor_set(v_reuseFailAlloc_4397_, 4, v___x_4390_);
lean_ctor_set(v_reuseFailAlloc_4397_, 5, v_cache_4374_);
lean_ctor_set(v_reuseFailAlloc_4397_, 6, v_recordedDeps_4375_);
lean_ctor_set(v_reuseFailAlloc_4397_, 7, v_messages_4376_);
lean_ctor_set(v_reuseFailAlloc_4397_, 8, v_infoState_4377_);
lean_ctor_set(v_reuseFailAlloc_4397_, 9, v_snapshotTasks_4378_);
v___x_4392_ = v_reuseFailAlloc_4397_;
goto v_reusejp_4391_;
}
v_reusejp_4391_:
{
lean_object* v___x_4393_; lean_object* v___x_4395_; 
v___x_4393_ = lean_st_ref_put(v___y_4330_, v___x_4392_);
if (v_isShared_4356_ == 0)
{
lean_ctor_set(v___x_4355_, 0, v___x_4386_);
v___x_4395_ = v___x_4355_;
goto v_reusejp_4394_;
}
else
{
lean_object* v_reuseFailAlloc_4396_; 
v_reuseFailAlloc_4396_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4396_, 0, v___x_4386_);
v___x_4395_ = v_reuseFailAlloc_4396_;
goto v_reusejp_4394_;
}
v_reusejp_4394_:
{
return v___x_4395_;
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
lean_object* v_a_4406_; lean_object* v___x_4408_; uint8_t v_isShared_4409_; uint8_t v_isSharedCheck_4413_; 
lean_dec(v___x_4351_);
lean_dec_ref(v_env_4350_);
lean_dec_ref_known(v_msg_4348_, 3);
lean_dec_ref_known(v___x_4340_, 3);
lean_dec(v_ref_4325_);
lean_dec_ref(v_oldTraces_4323_);
v_a_4406_ = lean_ctor_get(v___x_4352_, 0);
v_isSharedCheck_4413_ = !lean_is_exclusive(v___x_4352_);
if (v_isSharedCheck_4413_ == 0)
{
v___x_4408_ = v___x_4352_;
v_isShared_4409_ = v_isSharedCheck_4413_;
goto v_resetjp_4407_;
}
else
{
lean_inc(v_a_4406_);
lean_dec(v___x_4352_);
v___x_4408_ = lean_box(0);
v_isShared_4409_ = v_isSharedCheck_4413_;
goto v_resetjp_4407_;
}
v_resetjp_4407_:
{
lean_object* v___x_4411_; 
if (v_isShared_4409_ == 0)
{
v___x_4411_ = v___x_4408_;
goto v_reusejp_4410_;
}
else
{
lean_object* v_reuseFailAlloc_4412_; 
v_reuseFailAlloc_4412_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4412_, 0, v_a_4406_);
v___x_4411_ = v_reuseFailAlloc_4412_;
goto v_reusejp_4410_;
}
v_reusejp_4410_:
{
return v___x_4411_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg___boxed(lean_object* v_oldTraces_4414_, lean_object* v_data_4415_, lean_object* v_ref_4416_, lean_object* v_msg_4417_, lean_object* v___y_4418_, lean_object* v___y_4419_, lean_object* v___y_4420_, lean_object* v___y_4421_, lean_object* v___y_4422_){
_start:
{
lean_object* v_res_4423_; 
v_res_4423_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg(v_oldTraces_4414_, v_data_4415_, v_ref_4416_, v_msg_4417_, v___y_4418_, v___y_4419_, v___y_4420_, v___y_4421_);
lean_dec(v___y_4421_);
lean_dec_ref(v___y_4420_);
lean_dec(v___y_4419_);
lean_dec_ref(v___y_4418_);
return v_res_4423_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2___closed__1(void){
_start:
{
lean_object* v___x_4425_; lean_object* v___x_4426_; 
v___x_4425_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2___closed__0));
v___x_4426_ = l_Lean_stringToMessageData(v___x_4425_);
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
v___x_4513_ = lean_float_of_bits(4652007308841189376ULL);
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
lean_inc(v___y_4445_);
v___x_4448_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg(v_oldTraces_4432_, v_data_4447_, v___y_4445_, v___y_4446_, v___y_4437_, v___y_4438_, v___y_4439_, v___y_4440_);
if (lean_ptr_tag(v___x_4448_) == 0)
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
v___x_4460_ = lean_float_of_bits(0ULL);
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
v___y_4445_ = v___y_4455_;
v___y_4446_ = v_a_4456_;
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
v___y_4445_ = v___y_4455_;
v___y_4446_ = v_a_4456_;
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
if (lean_ptr_tag(v___x_4467_) == 0)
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
v___x_4469_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2___closed__1);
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
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__6(void){
_start:
{
lean_object* v___x_4547_; lean_object* v___x_4548_; lean_object* v___x_4549_; 
v___x_4547_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__2));
v___x_4548_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__5));
v___x_4549_ = l_Lean_Name_append(v___x_4548_, v___x_4547_);
return v___x_4549_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg(lean_object* v_upperBound_4550_, lean_object* v___x_4551_, lean_object* v_a_4552_, lean_object* v_b_4553_, lean_object* v___y_4554_, lean_object* v___y_4555_, lean_object* v___y_4556_, lean_object* v___y_4557_, lean_object* v___y_4558_, lean_object* v___y_4559_){
_start:
{
lean_object* v_a_4562_; uint8_t v___x_4566_; 
v___x_4566_ = lean_nat_dec_lt(v_a_4552_, v_upperBound_4550_);
if (v___x_4566_ == 0)
{
lean_object* v___x_4567_; 
lean_dec(v_a_4552_);
v___x_4567_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4567_, 0, v_b_4553_);
return v___x_4567_;
}
else
{
lean_object* v___x_4568_; lean_object* v_toSignature_4569_; lean_object* v_value_4570_; lean_object* v_name_4571_; lean_object* v_params_4572_; uint8_t v_safe_4573_; lean_object* v___x_4574_; lean_object* v___x_4575_; 
lean_dec_ref(v_b_4553_);
v___x_4568_ = lean_array_fget_borrowed(v___x_4551_, v_a_4552_);
v_toSignature_4569_ = lean_ctor_get(v___x_4568_, 0);
v_value_4570_ = lean_ctor_get(v___x_4568_, 1);
v_name_4571_ = lean_ctor_get(v_toSignature_4569_, 0);
v_params_4572_ = lean_ctor_get(v_toSignature_4569_, 3);
v_safe_4573_ = lean_ctor_get_uint8(v_toSignature_4569_, sizeof(void*)*4);
v___x_4574_ = lean_box(0);
v___x_4575_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__0));
if (v_safe_4573_ == 0)
{
v_a_4562_ = v___x_4575_;
goto v___jp_4561_;
}
else
{
lean_object* v___f_4576_; lean_object* v___x_4577_; 
lean_inc(v_name_4571_);
v___f_4576_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___lam__0___boxed), 9, 1);
lean_closure_set(v___f_4576_, 0, v_name_4571_);
v___x_4577_ = l_Lean_Compiler_LCNF_UnreachableBranches_getFunVal___redArg(v_a_4552_, v___y_4555_);
if (lean_ptr_tag(v___x_4577_) == 0)
{
lean_object* v_a_4578_; lean_object* v___y_4580_; lean_object* v_decls_4610_; lean_object* v___x_4611_; lean_object* v___x_4612_; lean_object* v___x_4613_; lean_object* v___y_4615_; lean_object* v___y_4616_; lean_object* v___y_4617_; lean_object* v___y_4618_; lean_object* v___y_4619_; uint8_t v___y_4620_; lean_object* v_a_4621_; lean_object* v___y_4634_; lean_object* v___y_4635_; lean_object* v___y_4636_; lean_object* v___y_4637_; lean_object* v___y_4638_; uint8_t v___y_4639_; lean_object* v_a_4640_; lean_object* v___y_4650_; lean_object* v___y_4651_; lean_object* v___y_4652_; lean_object* v___y_4653_; uint8_t v___y_4654_; uint8_t v___x_4720_; 
v_a_4578_ = lean_ctor_get(v___x_4577_, 0);
lean_inc(v_a_4578_);
lean_dec_ref_known(v___x_4577_, 1);
v_decls_4610_ = lean_ctor_get(v___y_4554_, 0);
v___x_4611_ = lean_unsigned_to_nat(0u);
v___x_4612_ = lean_array_get_size(v_params_4572_);
lean_inc(v_a_4552_);
lean_inc_ref(v_decls_4610_);
v___x_4613_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4613_, 0, v_decls_4610_);
lean_ctor_set(v___x_4613_, 1, v_a_4552_);
v___x_4720_ = lean_nat_dec_lt(v___x_4611_, v___x_4612_);
if (v___x_4720_ == 0)
{
goto v___jp_4703_;
}
else
{
size_t v___x_4721_; size_t v___x_4722_; lean_object* v___x_4723_; 
v___x_4721_ = ((size_t)0ULL);
v___x_4722_ = lean_usize_of_nat(v___x_4612_);
v___x_4723_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__7___redArg(v_params_4572_, v___x_4721_, v___x_4722_, v___x_4574_, v___x_4613_, v___y_4555_, v___y_4559_);
if (lean_ptr_tag(v___x_4723_) == 0)
{
lean_dec_ref_known(v___x_4723_, 1);
goto v___jp_4703_;
}
else
{
lean_object* v_a_4724_; lean_object* v___x_4726_; uint8_t v_isShared_4727_; uint8_t v_isSharedCheck_4731_; 
lean_dec_ref_known(v___x_4613_, 2);
lean_dec(v_a_4578_);
lean_dec_ref(v___f_4576_);
lean_dec(v_a_4552_);
v_a_4724_ = lean_ctor_get(v___x_4723_, 0);
v_isSharedCheck_4731_ = !lean_is_exclusive(v___x_4723_);
if (v_isSharedCheck_4731_ == 0)
{
v___x_4726_ = v___x_4723_;
v_isShared_4727_ = v_isSharedCheck_4731_;
goto v_resetjp_4725_;
}
else
{
lean_inc(v_a_4724_);
lean_dec(v___x_4723_);
v___x_4726_ = lean_box(0);
v_isShared_4727_ = v_isSharedCheck_4731_;
goto v_resetjp_4725_;
}
v_resetjp_4725_:
{
lean_object* v___x_4729_; 
if (v_isShared_4727_ == 0)
{
v___x_4729_ = v___x_4726_;
goto v_reusejp_4728_;
}
else
{
lean_object* v_reuseFailAlloc_4730_; 
v_reuseFailAlloc_4730_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4730_, 0, v_a_4724_);
v___x_4729_ = v_reuseFailAlloc_4730_;
goto v_reusejp_4728_;
}
v_reusejp_4728_:
{
return v___x_4729_;
}
}
}
}
v___jp_4579_:
{
if (lean_ptr_tag(v___y_4580_) == 0)
{
lean_object* v___x_4581_; 
lean_dec_ref_known(v___y_4580_, 1);
v___x_4581_ = l_Lean_Compiler_LCNF_UnreachableBranches_getFunVal___redArg(v_a_4552_, v___y_4555_);
if (lean_ptr_tag(v___x_4581_) == 0)
{
lean_object* v_a_4582_; lean_object* v___x_4584_; uint8_t v_isShared_4585_; uint8_t v_isSharedCheck_4593_; 
v_a_4582_ = lean_ctor_get(v___x_4581_, 0);
v_isSharedCheck_4593_ = !lean_is_exclusive(v___x_4581_);
if (v_isSharedCheck_4593_ == 0)
{
v___x_4584_ = v___x_4581_;
v_isShared_4585_ = v_isSharedCheck_4593_;
goto v_resetjp_4583_;
}
else
{
lean_inc(v_a_4582_);
lean_dec(v___x_4581_);
v___x_4584_ = lean_box(0);
v_isShared_4585_ = v_isSharedCheck_4593_;
goto v_resetjp_4583_;
}
v_resetjp_4583_:
{
uint8_t v___x_4586_; 
v___x_4586_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_beq(v_a_4578_, v_a_4582_);
lean_dec(v_a_4582_);
lean_dec(v_a_4578_);
if (v___x_4586_ == 0)
{
lean_object* v___x_4587_; lean_object* v___x_4588_; lean_object* v___x_4589_; lean_object* v___x_4591_; 
lean_dec(v_a_4552_);
v___x_4587_ = lean_box(v___x_4566_);
v___x_4588_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4588_, 0, v___x_4587_);
v___x_4589_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4589_, 0, v___x_4588_);
lean_ctor_set(v___x_4589_, 1, v___x_4574_);
if (v_isShared_4585_ == 0)
{
lean_ctor_set(v___x_4584_, 0, v___x_4589_);
v___x_4591_ = v___x_4584_;
goto v_reusejp_4590_;
}
else
{
lean_object* v_reuseFailAlloc_4592_; 
v_reuseFailAlloc_4592_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4592_, 0, v___x_4589_);
v___x_4591_ = v_reuseFailAlloc_4592_;
goto v_reusejp_4590_;
}
v_reusejp_4590_:
{
return v___x_4591_;
}
}
else
{
lean_del_object(v___x_4584_);
v_a_4562_ = v___x_4575_;
goto v___jp_4561_;
}
}
}
else
{
lean_object* v_a_4594_; lean_object* v___x_4596_; uint8_t v_isShared_4597_; uint8_t v_isSharedCheck_4601_; 
lean_dec(v_a_4578_);
lean_dec(v_a_4552_);
v_a_4594_ = lean_ctor_get(v___x_4581_, 0);
v_isSharedCheck_4601_ = !lean_is_exclusive(v___x_4581_);
if (v_isSharedCheck_4601_ == 0)
{
v___x_4596_ = v___x_4581_;
v_isShared_4597_ = v_isSharedCheck_4601_;
goto v_resetjp_4595_;
}
else
{
lean_inc(v_a_4594_);
lean_dec(v___x_4581_);
v___x_4596_ = lean_box(0);
v_isShared_4597_ = v_isSharedCheck_4601_;
goto v_resetjp_4595_;
}
v_resetjp_4595_:
{
lean_object* v___x_4599_; 
if (v_isShared_4597_ == 0)
{
v___x_4599_ = v___x_4596_;
goto v_reusejp_4598_;
}
else
{
lean_object* v_reuseFailAlloc_4600_; 
v_reuseFailAlloc_4600_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4600_, 0, v_a_4594_);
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
else
{
lean_object* v_a_4602_; lean_object* v___x_4604_; uint8_t v_isShared_4605_; uint8_t v_isSharedCheck_4609_; 
lean_dec(v_a_4578_);
lean_dec(v_a_4552_);
v_a_4602_ = lean_ctor_get(v___y_4580_, 0);
v_isSharedCheck_4609_ = !lean_is_exclusive(v___y_4580_);
if (v_isSharedCheck_4609_ == 0)
{
v___x_4604_ = v___y_4580_;
v_isShared_4605_ = v_isSharedCheck_4609_;
goto v_resetjp_4603_;
}
else
{
lean_inc(v_a_4602_);
lean_dec(v___y_4580_);
v___x_4604_ = lean_box(0);
v_isShared_4605_ = v_isSharedCheck_4609_;
goto v_resetjp_4603_;
}
v_resetjp_4603_:
{
lean_object* v___x_4607_; 
if (v_isShared_4605_ == 0)
{
v___x_4607_ = v___x_4604_;
goto v_reusejp_4606_;
}
else
{
lean_object* v_reuseFailAlloc_4608_; 
v_reuseFailAlloc_4608_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4608_, 0, v_a_4602_);
v___x_4607_ = v_reuseFailAlloc_4608_;
goto v_reusejp_4606_;
}
v_reusejp_4606_:
{
return v___x_4607_;
}
}
}
}
v___jp_4614_:
{
lean_object* v___x_4622_; double v___x_4623_; double v___x_4624_; double v___x_4625_; double v___x_4626_; double v___x_4627_; lean_object* v___x_4628_; lean_object* v___x_4629_; lean_object* v___x_4630_; lean_object* v___x_4631_; lean_object* v___x_4632_; 
v___x_4622_ = lean_io_mono_nanos_now();
v___x_4623_ = lean_float_of_nat(v___y_4616_);
lean_dec(v___y_4616_);
v___x_4624_ = lean_float_of_bits(4741671816366391296ULL);
v___x_4625_ = lean_float_div(v___x_4623_, v___x_4624_);
v___x_4626_ = lean_float_of_nat(v___x_4622_);
lean_dec(v___x_4622_);
v___x_4627_ = lean_float_div(v___x_4626_, v___x_4624_);
v___x_4628_ = lean_box_float(v___x_4625_);
v___x_4629_ = lean_box_float(v___x_4627_);
v___x_4630_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4630_, 0, v___x_4628_);
lean_ctor_set(v___x_4630_, 1, v___x_4629_);
v___x_4631_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4631_, 0, v_a_4621_);
lean_ctor_set(v___x_4631_, 1, v___x_4630_);
lean_inc_ref(v___y_4617_);
lean_inc(v___y_4619_);
v___x_4632_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2(v___y_4619_, v___x_4566_, v___y_4617_, v___y_4618_, v___y_4620_, v___y_4615_, v___f_4576_, v___x_4631_, v___x_4613_, v___y_4555_, v___y_4556_, v___y_4557_, v___y_4558_, v___y_4559_);
lean_dec_ref_known(v___x_4613_, 2);
v___y_4580_ = v___x_4632_;
goto v___jp_4579_;
}
v___jp_4633_:
{
lean_object* v___x_4641_; double v___x_4642_; double v___x_4643_; lean_object* v___x_4644_; lean_object* v___x_4645_; lean_object* v___x_4646_; lean_object* v___x_4647_; lean_object* v___x_4648_; 
v___x_4641_ = lean_io_get_num_heartbeats();
v___x_4642_ = lean_float_of_nat(v___y_4637_);
lean_dec(v___y_4637_);
v___x_4643_ = lean_float_of_nat(v___x_4641_);
lean_dec(v___x_4641_);
v___x_4644_ = lean_box_float(v___x_4642_);
v___x_4645_ = lean_box_float(v___x_4643_);
v___x_4646_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4646_, 0, v___x_4644_);
lean_ctor_set(v___x_4646_, 1, v___x_4645_);
v___x_4647_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4647_, 0, v_a_4640_);
lean_ctor_set(v___x_4647_, 1, v___x_4646_);
lean_inc_ref(v___y_4635_);
lean_inc(v___y_4638_);
v___x_4648_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2(v___y_4638_, v___x_4566_, v___y_4635_, v___y_4636_, v___y_4639_, v___y_4634_, v___f_4576_, v___x_4647_, v___x_4613_, v___y_4555_, v___y_4556_, v___y_4557_, v___y_4558_, v___y_4559_);
lean_dec_ref_known(v___x_4613_, 2);
v___y_4580_ = v___x_4648_;
goto v___jp_4579_;
}
v___jp_4649_:
{
lean_object* v___x_4655_; 
v___x_4655_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0___redArg(v___y_4559_);
if (lean_ptr_tag(v___x_4655_) == 0)
{
lean_object* v_a_4656_; lean_object* v___x_4657_; uint8_t v___x_4658_; 
v_a_4656_ = lean_ctor_get(v___x_4655_, 0);
lean_inc(v_a_4656_);
lean_dec_ref_known(v___x_4655_, 1);
v___x_4657_ = l_Lean_trace_profiler_useHeartbeats;
v___x_4658_ = l_Lean_Option_get___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__1(v___y_4651_, v___x_4657_);
if (v___x_4658_ == 0)
{
lean_object* v___x_4659_; lean_object* v___x_4660_; 
v___x_4659_ = lean_io_mono_nanos_now();
v___x_4660_ = l_Lean_Compiler_LCNF_UnreachableBranches_interpCode(v___y_4652_, v___x_4613_, v___y_4555_, v___y_4556_, v___y_4557_, v___y_4558_, v___y_4559_);
if (lean_ptr_tag(v___x_4660_) == 0)
{
lean_object* v_a_4661_; lean_object* v___x_4663_; uint8_t v_isShared_4664_; uint8_t v_isSharedCheck_4668_; 
v_a_4661_ = lean_ctor_get(v___x_4660_, 0);
v_isSharedCheck_4668_ = !lean_is_exclusive(v___x_4660_);
if (v_isSharedCheck_4668_ == 0)
{
v___x_4663_ = v___x_4660_;
v_isShared_4664_ = v_isSharedCheck_4668_;
goto v_resetjp_4662_;
}
else
{
lean_inc(v_a_4661_);
lean_dec(v___x_4660_);
v___x_4663_ = lean_box(0);
v_isShared_4664_ = v_isSharedCheck_4668_;
goto v_resetjp_4662_;
}
v_resetjp_4662_:
{
lean_object* v___x_4666_; 
if (v_isShared_4664_ == 0)
{
lean_ctor_set_tag(v___x_4663_, 1);
v___x_4666_ = v___x_4663_;
goto v_reusejp_4665_;
}
else
{
lean_object* v_reuseFailAlloc_4667_; 
v_reuseFailAlloc_4667_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4667_, 0, v_a_4661_);
v___x_4666_ = v_reuseFailAlloc_4667_;
goto v_reusejp_4665_;
}
v_reusejp_4665_:
{
v___y_4615_ = v_a_4656_;
v___y_4616_ = v___x_4659_;
v___y_4617_ = v___y_4650_;
v___y_4618_ = v___y_4651_;
v___y_4619_ = v___y_4653_;
v___y_4620_ = v___y_4654_;
v_a_4621_ = v___x_4666_;
goto v___jp_4614_;
}
}
}
else
{
lean_object* v_a_4669_; lean_object* v___x_4671_; uint8_t v_isShared_4672_; uint8_t v_isSharedCheck_4676_; 
v_a_4669_ = lean_ctor_get(v___x_4660_, 0);
v_isSharedCheck_4676_ = !lean_is_exclusive(v___x_4660_);
if (v_isSharedCheck_4676_ == 0)
{
v___x_4671_ = v___x_4660_;
v_isShared_4672_ = v_isSharedCheck_4676_;
goto v_resetjp_4670_;
}
else
{
lean_inc(v_a_4669_);
lean_dec(v___x_4660_);
v___x_4671_ = lean_box(0);
v_isShared_4672_ = v_isSharedCheck_4676_;
goto v_resetjp_4670_;
}
v_resetjp_4670_:
{
lean_object* v___x_4674_; 
if (v_isShared_4672_ == 0)
{
lean_ctor_set_tag(v___x_4671_, 0);
v___x_4674_ = v___x_4671_;
goto v_reusejp_4673_;
}
else
{
lean_object* v_reuseFailAlloc_4675_; 
v_reuseFailAlloc_4675_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4675_, 0, v_a_4669_);
v___x_4674_ = v_reuseFailAlloc_4675_;
goto v_reusejp_4673_;
}
v_reusejp_4673_:
{
v___y_4615_ = v_a_4656_;
v___y_4616_ = v___x_4659_;
v___y_4617_ = v___y_4650_;
v___y_4618_ = v___y_4651_;
v___y_4619_ = v___y_4653_;
v___y_4620_ = v___y_4654_;
v_a_4621_ = v___x_4674_;
goto v___jp_4614_;
}
}
}
}
else
{
lean_object* v___x_4677_; lean_object* v___x_4678_; 
v___x_4677_ = lean_io_get_num_heartbeats();
v___x_4678_ = l_Lean_Compiler_LCNF_UnreachableBranches_interpCode(v___y_4652_, v___x_4613_, v___y_4555_, v___y_4556_, v___y_4557_, v___y_4558_, v___y_4559_);
if (lean_ptr_tag(v___x_4678_) == 0)
{
lean_object* v_a_4679_; lean_object* v___x_4681_; uint8_t v_isShared_4682_; uint8_t v_isSharedCheck_4686_; 
v_a_4679_ = lean_ctor_get(v___x_4678_, 0);
v_isSharedCheck_4686_ = !lean_is_exclusive(v___x_4678_);
if (v_isSharedCheck_4686_ == 0)
{
v___x_4681_ = v___x_4678_;
v_isShared_4682_ = v_isSharedCheck_4686_;
goto v_resetjp_4680_;
}
else
{
lean_inc(v_a_4679_);
lean_dec(v___x_4678_);
v___x_4681_ = lean_box(0);
v_isShared_4682_ = v_isSharedCheck_4686_;
goto v_resetjp_4680_;
}
v_resetjp_4680_:
{
lean_object* v___x_4684_; 
if (v_isShared_4682_ == 0)
{
lean_ctor_set_tag(v___x_4681_, 1);
v___x_4684_ = v___x_4681_;
goto v_reusejp_4683_;
}
else
{
lean_object* v_reuseFailAlloc_4685_; 
v_reuseFailAlloc_4685_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4685_, 0, v_a_4679_);
v___x_4684_ = v_reuseFailAlloc_4685_;
goto v_reusejp_4683_;
}
v_reusejp_4683_:
{
v___y_4634_ = v_a_4656_;
v___y_4635_ = v___y_4650_;
v___y_4636_ = v___y_4651_;
v___y_4637_ = v___x_4677_;
v___y_4638_ = v___y_4653_;
v___y_4639_ = v___y_4654_;
v_a_4640_ = v___x_4684_;
goto v___jp_4633_;
}
}
}
else
{
lean_object* v_a_4687_; lean_object* v___x_4689_; uint8_t v_isShared_4690_; uint8_t v_isSharedCheck_4694_; 
v_a_4687_ = lean_ctor_get(v___x_4678_, 0);
v_isSharedCheck_4694_ = !lean_is_exclusive(v___x_4678_);
if (v_isSharedCheck_4694_ == 0)
{
v___x_4689_ = v___x_4678_;
v_isShared_4690_ = v_isSharedCheck_4694_;
goto v_resetjp_4688_;
}
else
{
lean_inc(v_a_4687_);
lean_dec(v___x_4678_);
v___x_4689_ = lean_box(0);
v_isShared_4690_ = v_isSharedCheck_4694_;
goto v_resetjp_4688_;
}
v_resetjp_4688_:
{
lean_object* v___x_4692_; 
if (v_isShared_4690_ == 0)
{
lean_ctor_set_tag(v___x_4689_, 0);
v___x_4692_ = v___x_4689_;
goto v_reusejp_4691_;
}
else
{
lean_object* v_reuseFailAlloc_4693_; 
v_reuseFailAlloc_4693_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4693_, 0, v_a_4687_);
v___x_4692_ = v_reuseFailAlloc_4693_;
goto v_reusejp_4691_;
}
v_reusejp_4691_:
{
v___y_4634_ = v_a_4656_;
v___y_4635_ = v___y_4650_;
v___y_4636_ = v___y_4651_;
v___y_4637_ = v___x_4677_;
v___y_4638_ = v___y_4653_;
v___y_4639_ = v___y_4654_;
v_a_4640_ = v___x_4692_;
goto v___jp_4633_;
}
}
}
}
}
else
{
lean_object* v_a_4695_; lean_object* v___x_4697_; uint8_t v_isShared_4698_; uint8_t v_isSharedCheck_4702_; 
lean_dec_ref(v___y_4652_);
lean_dec_ref_known(v___x_4613_, 2);
lean_dec(v_a_4578_);
lean_dec_ref(v___f_4576_);
lean_dec(v_a_4552_);
v_a_4695_ = lean_ctor_get(v___x_4655_, 0);
v_isSharedCheck_4702_ = !lean_is_exclusive(v___x_4655_);
if (v_isSharedCheck_4702_ == 0)
{
v___x_4697_ = v___x_4655_;
v_isShared_4698_ = v_isSharedCheck_4702_;
goto v_resetjp_4696_;
}
else
{
lean_inc(v_a_4695_);
lean_dec(v___x_4655_);
v___x_4697_ = lean_box(0);
v_isShared_4698_ = v_isSharedCheck_4702_;
goto v_resetjp_4696_;
}
v_resetjp_4696_:
{
lean_object* v___x_4700_; 
if (v_isShared_4698_ == 0)
{
v___x_4700_ = v___x_4697_;
goto v_reusejp_4699_;
}
else
{
lean_object* v_reuseFailAlloc_4701_; 
v_reuseFailAlloc_4701_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4701_, 0, v_a_4695_);
v___x_4700_ = v_reuseFailAlloc_4701_;
goto v_reusejp_4699_;
}
v_reusejp_4699_:
{
return v___x_4700_;
}
}
}
}
v___jp_4703_:
{
if (lean_ptr_tag(v_value_4570_) == 0)
{
lean_object* v_toCold_4704_; lean_object* v_options_4705_; uint8_t v_hasTrace_4706_; 
v_toCold_4704_ = lean_ctor_get(v___y_4558_, 0);
v_options_4705_ = lean_ctor_get(v_toCold_4704_, 2);
v_hasTrace_4706_ = lean_ctor_get_uint8(v_options_4705_, sizeof(void*)*1);
if (v_hasTrace_4706_ == 0)
{
lean_object* v_code_4707_; lean_object* v___x_4708_; 
lean_dec_ref(v___f_4576_);
v_code_4707_ = lean_ctor_get(v_value_4570_, 0);
lean_inc_ref(v_code_4707_);
v___x_4708_ = l_Lean_Compiler_LCNF_UnreachableBranches_interpCode(v_code_4707_, v___x_4613_, v___y_4555_, v___y_4556_, v___y_4557_, v___y_4558_, v___y_4559_);
lean_dec_ref_known(v___x_4613_, 2);
v___y_4580_ = v___x_4708_;
goto v___jp_4579_;
}
else
{
lean_object* v_code_4709_; lean_object* v_inheritedTraceOptions_4710_; lean_object* v___x_4711_; lean_object* v___x_4712_; lean_object* v___x_4713_; uint8_t v___x_4714_; 
v_code_4709_ = lean_ctor_get(v_value_4570_, 0);
v_inheritedTraceOptions_4710_ = lean_ctor_get(v_toCold_4704_, 11);
v___x_4711_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__2));
v___x_4712_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__3));
v___x_4713_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__6, &l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__6_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__6);
v___x_4714_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4710_, v_options_4705_, v___x_4713_);
if (v___x_4714_ == 0)
{
lean_object* v___x_4715_; uint8_t v___x_4716_; 
v___x_4715_ = l_Lean_trace_profiler;
v___x_4716_ = l_Lean_Option_get___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__1(v_options_4705_, v___x_4715_);
if (v___x_4716_ == 0)
{
lean_object* v___x_4717_; 
lean_dec_ref(v___f_4576_);
lean_inc_ref(v_code_4709_);
v___x_4717_ = l_Lean_Compiler_LCNF_UnreachableBranches_interpCode(v_code_4709_, v___x_4613_, v___y_4555_, v___y_4556_, v___y_4557_, v___y_4558_, v___y_4559_);
lean_dec_ref_known(v___x_4613_, 2);
v___y_4580_ = v___x_4717_;
goto v___jp_4579_;
}
else
{
lean_inc_ref(v_code_4709_);
v___y_4650_ = v___x_4712_;
v___y_4651_ = v_options_4705_;
v___y_4652_ = v_code_4709_;
v___y_4653_ = v___x_4711_;
v___y_4654_ = v___x_4714_;
goto v___jp_4649_;
}
}
else
{
lean_inc_ref(v_code_4709_);
v___y_4650_ = v___x_4712_;
v___y_4651_ = v_options_4705_;
v___y_4652_ = v_code_4709_;
v___y_4653_ = v___x_4711_;
v___y_4654_ = v___x_4714_;
goto v___jp_4649_;
}
}
}
else
{
lean_object* v___x_4718_; lean_object* v___x_4719_; 
lean_dec_ref(v___f_4576_);
v___x_4718_ = lean_box(1);
v___x_4719_ = l_Lean_Compiler_LCNF_UnreachableBranches_updateCurrFnSummary___redArg(v___x_4718_, v___x_4613_, v___y_4555_, v___y_4559_);
lean_dec_ref_known(v___x_4613_, 2);
v___y_4580_ = v___x_4719_;
goto v___jp_4579_;
}
}
}
else
{
lean_object* v_a_4732_; lean_object* v___x_4734_; uint8_t v_isShared_4735_; uint8_t v_isSharedCheck_4739_; 
lean_dec_ref(v___f_4576_);
lean_dec(v_a_4552_);
v_a_4732_ = lean_ctor_get(v___x_4577_, 0);
v_isSharedCheck_4739_ = !lean_is_exclusive(v___x_4577_);
if (v_isSharedCheck_4739_ == 0)
{
v___x_4734_ = v___x_4577_;
v_isShared_4735_ = v_isSharedCheck_4739_;
goto v_resetjp_4733_;
}
else
{
lean_inc(v_a_4732_);
lean_dec(v___x_4577_);
v___x_4734_ = lean_box(0);
v_isShared_4735_ = v_isSharedCheck_4739_;
goto v_resetjp_4733_;
}
v_resetjp_4733_:
{
lean_object* v___x_4737_; 
if (v_isShared_4735_ == 0)
{
v___x_4737_ = v___x_4734_;
goto v_reusejp_4736_;
}
else
{
lean_object* v_reuseFailAlloc_4738_; 
v_reuseFailAlloc_4738_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4738_, 0, v_a_4732_);
v___x_4737_ = v_reuseFailAlloc_4738_;
goto v_reusejp_4736_;
}
v_reusejp_4736_:
{
return v___x_4737_;
}
}
}
}
}
v___jp_4561_:
{
lean_object* v___x_4563_; lean_object* v___x_4564_; 
v___x_4563_ = lean_unsigned_to_nat(1u);
v___x_4564_ = lean_nat_add(v_a_4552_, v___x_4563_);
lean_dec(v_a_4552_);
lean_inc_ref(v_a_4562_);
v_a_4552_ = v___x_4564_;
v_b_4553_ = v_a_4562_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___boxed(lean_object* v_upperBound_4740_, lean_object* v___x_4741_, lean_object* v_a_4742_, lean_object* v_b_4743_, lean_object* v___y_4744_, lean_object* v___y_4745_, lean_object* v___y_4746_, lean_object* v___y_4747_, lean_object* v___y_4748_, lean_object* v___y_4749_, lean_object* v___y_4750_){
_start:
{
lean_object* v_res_4751_; 
v_res_4751_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg(v_upperBound_4740_, v___x_4741_, v_a_4742_, v_b_4743_, v___y_4744_, v___y_4745_, v___y_4746_, v___y_4747_, v___y_4748_, v___y_4749_);
lean_dec(v___y_4749_);
lean_dec_ref(v___y_4748_);
lean_dec(v___y_4747_);
lean_dec_ref(v___y_4746_);
lean_dec(v___y_4745_);
lean_dec_ref(v___y_4744_);
lean_dec_ref(v___x_4741_);
lean_dec(v_upperBound_4740_);
return v_res_4751_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_inferStep(lean_object* v_a_4752_, lean_object* v_a_4753_, lean_object* v_a_4754_, lean_object* v_a_4755_, lean_object* v_a_4756_, lean_object* v_a_4757_){
_start:
{
lean_object* v_decls_4759_; lean_object* v___x_4760_; lean_object* v___x_4761_; lean_object* v___x_4762_; lean_object* v___x_4763_; 
v_decls_4759_ = lean_ctor_get(v_a_4752_, 0);
v___x_4760_ = lean_array_get_size(v_decls_4759_);
v___x_4761_ = lean_unsigned_to_nat(0u);
v___x_4762_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__0));
v___x_4763_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg(v___x_4760_, v_decls_4759_, v___x_4761_, v___x_4762_, v_a_4752_, v_a_4753_, v_a_4754_, v_a_4755_, v_a_4756_, v_a_4757_);
if (lean_ptr_tag(v___x_4763_) == 0)
{
lean_object* v_a_4764_; lean_object* v___x_4766_; uint8_t v_isShared_4767_; uint8_t v_isSharedCheck_4778_; 
v_a_4764_ = lean_ctor_get(v___x_4763_, 0);
v_isSharedCheck_4778_ = !lean_is_exclusive(v___x_4763_);
if (v_isSharedCheck_4778_ == 0)
{
v___x_4766_ = v___x_4763_;
v_isShared_4767_ = v_isSharedCheck_4778_;
goto v_resetjp_4765_;
}
else
{
lean_inc(v_a_4764_);
lean_dec(v___x_4763_);
v___x_4766_ = lean_box(0);
v_isShared_4767_ = v_isSharedCheck_4778_;
goto v_resetjp_4765_;
}
v_resetjp_4765_:
{
lean_object* v_fst_4768_; 
v_fst_4768_ = lean_ctor_get(v_a_4764_, 0);
lean_inc(v_fst_4768_);
lean_dec(v_a_4764_);
if (!lean_is_scalar(v_fst_4768_))
{
lean_object* v_val_4774_; lean_object* v___x_4776_; 
v_val_4774_ = lean_ctor_get(v_fst_4768_, 0);
lean_inc(v_val_4774_);
lean_dec_ref_known(v_fst_4768_, 1);
if (v_isShared_4767_ == 0)
{
lean_ctor_set(v___x_4766_, 0, v_val_4774_);
v___x_4776_ = v___x_4766_;
goto v_reusejp_4775_;
}
else
{
lean_object* v_reuseFailAlloc_4777_; 
v_reuseFailAlloc_4777_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4777_, 0, v_val_4774_);
v___x_4776_ = v_reuseFailAlloc_4777_;
goto v_reusejp_4775_;
}
v_reusejp_4775_:
{
return v___x_4776_;
}
}
else
{
uint8_t v___x_4769_; lean_object* v___x_4770_; lean_object* v___x_4772_; 
v___x_4769_ = 0;
v___x_4770_ = lean_box(v___x_4769_);
if (v_isShared_4767_ == 0)
{
lean_ctor_set(v___x_4766_, 0, v___x_4770_);
v___x_4772_ = v___x_4766_;
goto v_reusejp_4771_;
}
else
{
lean_object* v_reuseFailAlloc_4773_; 
v_reuseFailAlloc_4773_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4773_, 0, v___x_4770_);
v___x_4772_ = v_reuseFailAlloc_4773_;
goto v_reusejp_4771_;
}
v_reusejp_4771_:
{
return v___x_4772_;
}
}
}
}
else
{
lean_object* v_a_4779_; lean_object* v___x_4781_; uint8_t v_isShared_4782_; uint8_t v_isSharedCheck_4786_; 
v_a_4779_ = lean_ctor_get(v___x_4763_, 0);
v_isSharedCheck_4786_ = !lean_is_exclusive(v___x_4763_);
if (v_isSharedCheck_4786_ == 0)
{
v___x_4781_ = v___x_4763_;
v_isShared_4782_ = v_isSharedCheck_4786_;
goto v_resetjp_4780_;
}
else
{
lean_inc(v_a_4779_);
lean_dec(v___x_4763_);
v___x_4781_ = lean_box(0);
v_isShared_4782_ = v_isSharedCheck_4786_;
goto v_resetjp_4780_;
}
v_resetjp_4780_:
{
lean_object* v___x_4784_; 
if (v_isShared_4782_ == 0)
{
v___x_4784_ = v___x_4781_;
goto v_reusejp_4783_;
}
else
{
lean_object* v_reuseFailAlloc_4785_; 
v_reuseFailAlloc_4785_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4785_, 0, v_a_4779_);
v___x_4784_ = v_reuseFailAlloc_4785_;
goto v_reusejp_4783_;
}
v_reusejp_4783_:
{
return v___x_4784_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_inferStep___boxed(lean_object* v_a_4787_, lean_object* v_a_4788_, lean_object* v_a_4789_, lean_object* v_a_4790_, lean_object* v_a_4791_, lean_object* v_a_4792_, lean_object* v_a_4793_){
_start:
{
lean_object* v_res_4794_; 
v_res_4794_ = l_Lean_Compiler_LCNF_UnreachableBranches_inferStep(v_a_4787_, v_a_4788_, v_a_4789_, v_a_4790_, v_a_4791_, v_a_4792_);
lean_dec(v_a_4792_);
lean_dec_ref(v_a_4791_);
lean_dec(v_a_4790_);
lean_dec_ref(v_a_4789_);
lean_dec(v_a_4788_);
lean_dec_ref(v_a_4787_);
return v_res_4794_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__3(lean_object* v_00_u03b1_4795_, lean_object* v_x_4796_, lean_object* v___y_4797_, lean_object* v___y_4798_, lean_object* v___y_4799_, lean_object* v___y_4800_, lean_object* v___y_4801_, lean_object* v___y_4802_){
_start:
{
lean_object* v___x_4804_; 
v___x_4804_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__3___redArg(v_x_4796_);
return v___x_4804_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__3___boxed(lean_object* v_00_u03b1_4805_, lean_object* v_x_4806_, lean_object* v___y_4807_, lean_object* v___y_4808_, lean_object* v___y_4809_, lean_object* v___y_4810_, lean_object* v___y_4811_, lean_object* v___y_4812_, lean_object* v___y_4813_){
_start:
{
lean_object* v_res_4814_; 
v_res_4814_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__3(v_00_u03b1_4805_, v_x_4806_, v___y_4807_, v___y_4808_, v___y_4809_, v___y_4810_, v___y_4811_, v___y_4812_);
lean_dec(v___y_4812_);
lean_dec_ref(v___y_4811_);
lean_dec(v___y_4810_);
lean_dec_ref(v___y_4809_);
lean_dec(v___y_4808_);
lean_dec_ref(v___y_4807_);
return v_res_4814_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3(lean_object* v_upperBound_4815_, lean_object* v___x_4816_, lean_object* v_inst_4817_, lean_object* v_R_4818_, lean_object* v_a_4819_, lean_object* v_b_4820_, lean_object* v_c_4821_, lean_object* v___y_4822_, lean_object* v___y_4823_, lean_object* v___y_4824_, lean_object* v___y_4825_, lean_object* v___y_4826_, lean_object* v___y_4827_){
_start:
{
lean_object* v___x_4829_; 
v___x_4829_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg(v_upperBound_4815_, v___x_4816_, v_a_4819_, v_b_4820_, v___y_4822_, v___y_4823_, v___y_4824_, v___y_4825_, v___y_4826_, v___y_4827_);
return v___x_4829_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___boxed(lean_object* v_upperBound_4830_, lean_object* v___x_4831_, lean_object* v_inst_4832_, lean_object* v_R_4833_, lean_object* v_a_4834_, lean_object* v_b_4835_, lean_object* v_c_4836_, lean_object* v___y_4837_, lean_object* v___y_4838_, lean_object* v___y_4839_, lean_object* v___y_4840_, lean_object* v___y_4841_, lean_object* v___y_4842_, lean_object* v___y_4843_){
_start:
{
lean_object* v_res_4844_; 
v_res_4844_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3(v_upperBound_4830_, v___x_4831_, v_inst_4832_, v_R_4833_, v_a_4834_, v_b_4835_, v_c_4836_, v___y_4837_, v___y_4838_, v___y_4839_, v___y_4840_, v___y_4841_, v___y_4842_);
lean_dec(v___y_4842_);
lean_dec_ref(v___y_4841_);
lean_dec(v___y_4840_);
lean_dec_ref(v___y_4839_);
lean_dec(v___y_4838_);
lean_dec_ref(v___y_4837_);
lean_dec_ref(v___x_4831_);
lean_dec(v_upperBound_4830_);
return v_res_4844_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2(lean_object* v_oldTraces_4845_, lean_object* v_data_4846_, lean_object* v_ref_4847_, lean_object* v_msg_4848_, lean_object* v___y_4849_, lean_object* v___y_4850_, lean_object* v___y_4851_, lean_object* v___y_4852_, lean_object* v___y_4853_, lean_object* v___y_4854_){
_start:
{
lean_object* v___x_4856_; 
v___x_4856_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg(v_oldTraces_4845_, v_data_4846_, v_ref_4847_, v_msg_4848_, v___y_4851_, v___y_4852_, v___y_4853_, v___y_4854_);
return v___x_4856_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___boxed(lean_object* v_oldTraces_4857_, lean_object* v_data_4858_, lean_object* v_ref_4859_, lean_object* v_msg_4860_, lean_object* v___y_4861_, lean_object* v___y_4862_, lean_object* v___y_4863_, lean_object* v___y_4864_, lean_object* v___y_4865_, lean_object* v___y_4866_, lean_object* v___y_4867_){
_start:
{
lean_object* v_res_4868_; 
v_res_4868_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2(v_oldTraces_4857_, v_data_4858_, v_ref_4859_, v_msg_4860_, v___y_4861_, v___y_4862_, v___y_4863_, v___y_4864_, v___y_4865_, v___y_4866_);
lean_dec(v___y_4866_);
lean_dec_ref(v___y_4865_);
lean_dec(v___y_4864_);
lean_dec_ref(v___y_4863_);
lean_dec(v___y_4862_);
lean_dec_ref(v___y_4861_);
return v_res_4868_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__1___redArg(lean_object* v_cls_4871_, lean_object* v_msg_4872_, lean_object* v___y_4873_, lean_object* v___y_4874_, lean_object* v___y_4875_, lean_object* v___y_4876_){
_start:
{
lean_object* v_ref_4878_; lean_object* v___x_4879_; lean_object* v_env_4880_; lean_object* v___x_4881_; lean_object* v___x_4882_; 
v_ref_4878_ = lean_ctor_get(v___y_4875_, 2);
v___x_4879_ = lean_st_ref_get(v___y_4876_);
v_env_4880_ = lean_ctor_get(v___x_4879_, 0);
lean_inc_ref(v_env_4880_);
lean_dec(v___x_4879_);
v___x_4881_ = lean_st_ref_get(v___y_4874_);
v___x_4882_ = l_Lean_Compiler_LCNF_getPurity___redArg(v___y_4873_);
if (lean_ptr_tag(v___x_4882_) == 0)
{
lean_object* v_a_4883_; lean_object* v___x_4885_; uint8_t v_isShared_4886_; uint8_t v_isSharedCheck_4942_; 
v_a_4883_ = lean_ctor_get(v___x_4882_, 0);
v_isSharedCheck_4942_ = !lean_is_exclusive(v___x_4882_);
if (v_isSharedCheck_4942_ == 0)
{
v___x_4885_ = v___x_4882_;
v_isShared_4886_ = v_isSharedCheck_4942_;
goto v_resetjp_4884_;
}
else
{
lean_inc(v_a_4883_);
lean_dec(v___x_4882_);
v___x_4885_ = lean_box(0);
v_isShared_4886_ = v_isSharedCheck_4942_;
goto v_resetjp_4884_;
}
v_resetjp_4884_:
{
lean_object* v_lctx_4887_; lean_object* v___x_4889_; uint8_t v_isShared_4890_; uint8_t v_isSharedCheck_4940_; 
v_lctx_4887_ = lean_ctor_get(v___x_4881_, 0);
v_isSharedCheck_4940_ = !lean_is_exclusive(v___x_4881_);
if (v_isSharedCheck_4940_ == 0)
{
lean_object* v_unused_4941_; 
v_unused_4941_ = lean_ctor_get(v___x_4881_, 1);
lean_dec(v_unused_4941_);
v___x_4889_ = v___x_4881_;
v_isShared_4890_ = v_isSharedCheck_4940_;
goto v_resetjp_4888_;
}
else
{
lean_inc(v_lctx_4887_);
lean_dec(v___x_4881_);
v___x_4889_ = lean_box(0);
v_isShared_4890_ = v_isSharedCheck_4940_;
goto v_resetjp_4888_;
}
v_resetjp_4888_:
{
uint8_t v___x_4891_; lean_object* v___x_4892_; lean_object* v___x_4893_; lean_object* v___x_4894_; lean_object* v___x_4895_; lean_object* v___x_4897_; 
v___x_4891_ = lean_unbox(v_a_4883_);
lean_dec(v_a_4883_);
v___x_4892_ = l_Lean_Compiler_LCNF_LCtx_toLocalContext(v_lctx_4887_, v___x_4891_);
lean_dec_ref(v_lctx_4887_);
v___x_4893_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_4875_);
v___x_4894_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg___closed__1);
v___x_4895_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_4895_, 0, v_env_4880_);
lean_ctor_set(v___x_4895_, 1, v___x_4894_);
lean_ctor_set(v___x_4895_, 2, v___x_4892_);
lean_ctor_set(v___x_4895_, 3, v___x_4893_);
if (v_isShared_4890_ == 0)
{
lean_ctor_set_tag(v___x_4889_, 3);
lean_ctor_set(v___x_4889_, 1, v_msg_4872_);
lean_ctor_set(v___x_4889_, 0, v___x_4895_);
v___x_4897_ = v___x_4889_;
goto v_reusejp_4896_;
}
else
{
lean_object* v_reuseFailAlloc_4939_; 
v_reuseFailAlloc_4939_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4939_, 0, v___x_4895_);
lean_ctor_set(v_reuseFailAlloc_4939_, 1, v_msg_4872_);
v___x_4897_ = v_reuseFailAlloc_4939_;
goto v_reusejp_4896_;
}
v_reusejp_4896_:
{
lean_object* v___x_4898_; lean_object* v_traceState_4899_; lean_object* v_env_4900_; lean_object* v_nextMacroScope_4901_; lean_object* v_ngen_4902_; lean_object* v_auxDeclNGen_4903_; lean_object* v_cache_4904_; lean_object* v_recordedDeps_4905_; lean_object* v_messages_4906_; lean_object* v_infoState_4907_; lean_object* v_snapshotTasks_4908_; lean_object* v___x_4910_; uint8_t v_isShared_4911_; uint8_t v_isSharedCheck_4938_; 
v___x_4898_ = lean_st_ref_take(v___y_4876_);
v_traceState_4899_ = lean_ctor_get(v___x_4898_, 4);
v_env_4900_ = lean_ctor_get(v___x_4898_, 0);
v_nextMacroScope_4901_ = lean_ctor_get(v___x_4898_, 1);
v_ngen_4902_ = lean_ctor_get(v___x_4898_, 2);
v_auxDeclNGen_4903_ = lean_ctor_get(v___x_4898_, 3);
v_cache_4904_ = lean_ctor_get(v___x_4898_, 5);
v_recordedDeps_4905_ = lean_ctor_get(v___x_4898_, 6);
v_messages_4906_ = lean_ctor_get(v___x_4898_, 7);
v_infoState_4907_ = lean_ctor_get(v___x_4898_, 8);
v_snapshotTasks_4908_ = lean_ctor_get(v___x_4898_, 9);
v_isSharedCheck_4938_ = !lean_is_exclusive(v___x_4898_);
if (v_isSharedCheck_4938_ == 0)
{
v___x_4910_ = v___x_4898_;
v_isShared_4911_ = v_isSharedCheck_4938_;
goto v_resetjp_4909_;
}
else
{
lean_inc(v_snapshotTasks_4908_);
lean_inc(v_infoState_4907_);
lean_inc(v_messages_4906_);
lean_inc(v_recordedDeps_4905_);
lean_inc(v_cache_4904_);
lean_inc(v_traceState_4899_);
lean_inc(v_auxDeclNGen_4903_);
lean_inc(v_ngen_4902_);
lean_inc(v_nextMacroScope_4901_);
lean_inc(v_env_4900_);
lean_dec(v___x_4898_);
v___x_4910_ = lean_box(0);
v_isShared_4911_ = v_isSharedCheck_4938_;
goto v_resetjp_4909_;
}
v_resetjp_4909_:
{
uint64_t v_tid_4912_; lean_object* v_traces_4913_; lean_object* v___x_4915_; uint8_t v_isShared_4916_; uint8_t v_isSharedCheck_4937_; 
v_tid_4912_ = lean_ctor_get_uint64(v_traceState_4899_, sizeof(void*)*1);
v_traces_4913_ = lean_ctor_get(v_traceState_4899_, 0);
v_isSharedCheck_4937_ = !lean_is_exclusive(v_traceState_4899_);
if (v_isSharedCheck_4937_ == 0)
{
v___x_4915_ = v_traceState_4899_;
v_isShared_4916_ = v_isSharedCheck_4937_;
goto v_resetjp_4914_;
}
else
{
lean_inc(v_traces_4913_);
lean_dec(v_traceState_4899_);
v___x_4915_ = lean_box(0);
v_isShared_4916_ = v_isSharedCheck_4937_;
goto v_resetjp_4914_;
}
v_resetjp_4914_:
{
lean_object* v___x_4917_; lean_object* v___x_4918_; double v___x_4919_; uint8_t v___x_4920_; lean_object* v___x_4921_; lean_object* v___x_4922_; lean_object* v___x_4923_; lean_object* v___x_4924_; lean_object* v___x_4925_; lean_object* v___x_4926_; lean_object* v___x_4928_; 
v___x_4917_ = lean_box(0);
v___x_4918_ = lean_box(0);
v___x_4919_ = lean_float_of_bits(0ULL);
v___x_4920_ = 0;
v___x_4921_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__3));
v___x_4922_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_4922_, 0, v_cls_4871_);
lean_ctor_set(v___x_4922_, 1, v___x_4918_);
lean_ctor_set(v___x_4922_, 2, v___x_4921_);
lean_ctor_set_float(v___x_4922_, sizeof(void*)*3, v___x_4919_);
lean_ctor_set_float(v___x_4922_, sizeof(void*)*3 + 8, v___x_4919_);
lean_ctor_set_uint8(v___x_4922_, sizeof(void*)*3 + 16, v___x_4920_);
v___x_4923_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__1___redArg___closed__0));
v___x_4924_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v___x_4924_, 0, v___x_4922_);
lean_ctor_set(v___x_4924_, 1, v___x_4897_);
lean_ctor_set(v___x_4924_, 2, v___x_4923_);
lean_inc(v_ref_4878_);
v___x_4925_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4925_, 0, v_ref_4878_);
lean_ctor_set(v___x_4925_, 1, v___x_4924_);
v___x_4926_ = l_Lean_PersistentArray_push___redArg(v_traces_4913_, v___x_4925_);
if (v_isShared_4916_ == 0)
{
lean_ctor_set(v___x_4915_, 0, v___x_4926_);
v___x_4928_ = v___x_4915_;
goto v_reusejp_4927_;
}
else
{
lean_object* v_reuseFailAlloc_4936_; 
v_reuseFailAlloc_4936_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_4936_, 0, v___x_4926_);
lean_ctor_set_uint64(v_reuseFailAlloc_4936_, sizeof(void*)*1, v_tid_4912_);
v___x_4928_ = v_reuseFailAlloc_4936_;
goto v_reusejp_4927_;
}
v_reusejp_4927_:
{
lean_object* v___x_4930_; 
if (v_isShared_4911_ == 0)
{
lean_ctor_set(v___x_4910_, 4, v___x_4928_);
v___x_4930_ = v___x_4910_;
goto v_reusejp_4929_;
}
else
{
lean_object* v_reuseFailAlloc_4935_; 
v_reuseFailAlloc_4935_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4935_, 0, v_env_4900_);
lean_ctor_set(v_reuseFailAlloc_4935_, 1, v_nextMacroScope_4901_);
lean_ctor_set(v_reuseFailAlloc_4935_, 2, v_ngen_4902_);
lean_ctor_set(v_reuseFailAlloc_4935_, 3, v_auxDeclNGen_4903_);
lean_ctor_set(v_reuseFailAlloc_4935_, 4, v___x_4928_);
lean_ctor_set(v_reuseFailAlloc_4935_, 5, v_cache_4904_);
lean_ctor_set(v_reuseFailAlloc_4935_, 6, v_recordedDeps_4905_);
lean_ctor_set(v_reuseFailAlloc_4935_, 7, v_messages_4906_);
lean_ctor_set(v_reuseFailAlloc_4935_, 8, v_infoState_4907_);
lean_ctor_set(v_reuseFailAlloc_4935_, 9, v_snapshotTasks_4908_);
v___x_4930_ = v_reuseFailAlloc_4935_;
goto v_reusejp_4929_;
}
v_reusejp_4929_:
{
lean_object* v___x_4931_; lean_object* v___x_4933_; 
v___x_4931_ = lean_st_ref_put(v___y_4876_, v___x_4930_);
if (v_isShared_4886_ == 0)
{
lean_ctor_set(v___x_4885_, 0, v___x_4917_);
v___x_4933_ = v___x_4885_;
goto v_reusejp_4932_;
}
else
{
lean_object* v_reuseFailAlloc_4934_; 
v_reuseFailAlloc_4934_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4934_, 0, v___x_4917_);
v___x_4933_ = v_reuseFailAlloc_4934_;
goto v_reusejp_4932_;
}
v_reusejp_4932_:
{
return v___x_4933_;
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
lean_object* v_a_4943_; lean_object* v___x_4945_; uint8_t v_isShared_4946_; uint8_t v_isSharedCheck_4950_; 
lean_dec(v___x_4881_);
lean_dec_ref(v_env_4880_);
lean_dec_ref(v_msg_4872_);
lean_dec(v_cls_4871_);
v_a_4943_ = lean_ctor_get(v___x_4882_, 0);
v_isSharedCheck_4950_ = !lean_is_exclusive(v___x_4882_);
if (v_isSharedCheck_4950_ == 0)
{
v___x_4945_ = v___x_4882_;
v_isShared_4946_ = v_isSharedCheck_4950_;
goto v_resetjp_4944_;
}
else
{
lean_inc(v_a_4943_);
lean_dec(v___x_4882_);
v___x_4945_ = lean_box(0);
v_isShared_4946_ = v_isSharedCheck_4950_;
goto v_resetjp_4944_;
}
v_resetjp_4944_:
{
lean_object* v___x_4948_; 
if (v_isShared_4946_ == 0)
{
v___x_4948_ = v___x_4945_;
goto v_reusejp_4947_;
}
else
{
lean_object* v_reuseFailAlloc_4949_; 
v_reuseFailAlloc_4949_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4949_, 0, v_a_4943_);
v___x_4948_ = v_reuseFailAlloc_4949_;
goto v_reusejp_4947_;
}
v_reusejp_4947_:
{
return v___x_4948_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__1___redArg___boxed(lean_object* v_cls_4951_, lean_object* v_msg_4952_, lean_object* v___y_4953_, lean_object* v___y_4954_, lean_object* v___y_4955_, lean_object* v___y_4956_, lean_object* v___y_4957_){
_start:
{
lean_object* v_res_4958_; 
v_res_4958_ = l_Lean_addTrace___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__1___redArg(v_cls_4951_, v_msg_4952_, v___y_4953_, v___y_4954_, v___y_4955_, v___y_4956_);
lean_dec(v___y_4956_);
lean_dec_ref(v___y_4955_);
lean_dec(v___y_4954_);
lean_dec_ref(v___y_4953_);
return v_res_4958_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__1(lean_object* v_cls_4959_, lean_object* v_msg_4960_, lean_object* v___y_4961_, lean_object* v___y_4962_, lean_object* v___y_4963_, lean_object* v___y_4964_, lean_object* v___y_4965_, lean_object* v___y_4966_){
_start:
{
lean_object* v___x_4968_; 
v___x_4968_ = l_Lean_addTrace___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__1___redArg(v_cls_4959_, v_msg_4960_, v___y_4963_, v___y_4964_, v___y_4965_, v___y_4966_);
return v___x_4968_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__1___boxed(lean_object* v_cls_4969_, lean_object* v_msg_4970_, lean_object* v___y_4971_, lean_object* v___y_4972_, lean_object* v___y_4973_, lean_object* v___y_4974_, lean_object* v___y_4975_, lean_object* v___y_4976_, lean_object* v___y_4977_){
_start:
{
lean_object* v_res_4978_; 
v_res_4978_ = l_Lean_addTrace___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__1(v_cls_4969_, v_msg_4970_, v___y_4971_, v___y_4972_, v___y_4973_, v___y_4974_, v___y_4975_, v___y_4976_);
lean_dec(v___y_4976_);
lean_dec_ref(v___y_4975_);
lean_dec(v___y_4974_);
lean_dec_ref(v___y_4973_);
lean_dec(v___y_4972_);
lean_dec_ref(v___y_4971_);
return v_res_4978_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__0___closed__0(void){
_start:
{
lean_object* v___x_4979_; lean_object* v___x_4980_; lean_object* v___x_4981_; 
v___x_4979_ = lean_box(0);
v___x_4980_ = lean_unsigned_to_nat(16u);
v___x_4981_ = lean_mk_array(v___x_4980_, v___x_4979_);
return v___x_4981_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__0___closed__1(void){
_start:
{
lean_object* v___x_4982_; lean_object* v___x_4983_; lean_object* v___x_4984_; 
v___x_4982_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__0___closed__0, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__0___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__0___closed__0);
v___x_4983_ = lean_unsigned_to_nat(0u);
v___x_4984_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4984_, 0, v___x_4983_);
lean_ctor_set(v___x_4984_, 1, v___x_4982_);
return v___x_4984_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__0(size_t v_sz_4985_, size_t v_i_4986_, lean_object* v_bs_4987_){
_start:
{
uint8_t v___x_4988_; 
v___x_4988_ = lean_usize_dec_lt(v_i_4986_, v_sz_4985_);
if (v___x_4988_ == 0)
{
return v_bs_4987_;
}
else
{
lean_object* v___x_4989_; lean_object* v_bs_x27_4990_; lean_object* v___x_4991_; size_t v___x_4992_; size_t v___x_4993_; lean_object* v___x_4994_; 
v___x_4989_ = lean_unsigned_to_nat(0u);
v_bs_x27_4990_ = lean_array_uset(v_bs_4987_, v_i_4986_, v___x_4989_);
v___x_4991_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__0___closed__1, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__0___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__0___closed__1);
v___x_4992_ = ((size_t)1ULL);
v___x_4993_ = lean_usize_add(v_i_4986_, v___x_4992_);
v___x_4994_ = lean_array_uset(v_bs_x27_4990_, v_i_4986_, v___x_4991_);
v_i_4986_ = v___x_4993_;
v_bs_4987_ = v___x_4994_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__0___boxed(lean_object* v_sz_4996_, lean_object* v_i_4997_, lean_object* v_bs_4998_){
_start:
{
size_t v_sz_boxed_4999_; size_t v_i_boxed_5000_; lean_object* v_res_5001_; 
v_sz_boxed_4999_ = lean_unbox_usize(v_sz_4996_);
lean_dec(v_sz_4996_);
v_i_boxed_5000_ = lean_unbox_usize(v_i_4997_);
lean_dec(v_i_4997_);
v_res_5001_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__0(v_sz_boxed_4999_, v_i_boxed_5000_, v_bs_4998_);
return v_res_5001_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_UnreachableBranches_inferMain___closed__1(void){
_start:
{
lean_object* v___x_5003_; lean_object* v___x_5004_; 
v___x_5003_ = ((lean_object*)(l_Lean_Compiler_LCNF_UnreachableBranches_inferMain___closed__0));
v___x_5004_ = l_Lean_stringToMessageData(v___x_5003_);
return v___x_5004_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_UnreachableBranches_inferMain___closed__3(void){
_start:
{
lean_object* v___x_5006_; lean_object* v___x_5007_; 
v___x_5006_ = ((lean_object*)(l_Lean_Compiler_LCNF_UnreachableBranches_inferMain___closed__2));
v___x_5007_ = l_Lean_stringToMessageData(v___x_5006_);
return v___x_5007_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_inferMain(lean_object* v_n_5008_, lean_object* v_a_5009_, lean_object* v_a_5010_, lean_object* v_a_5011_, lean_object* v_a_5012_, lean_object* v_a_5013_, lean_object* v_a_5014_){
_start:
{
lean_object* v___x_5019_; lean_object* v_decls_5020_; lean_object* v_funVals_5021_; lean_object* v___x_5023_; uint8_t v_isShared_5024_; uint8_t v_isSharedCheck_5061_; 
v___x_5019_ = lean_st_ref_take(v_a_5010_);
v_decls_5020_ = lean_ctor_get(v_a_5009_, 0);
v_funVals_5021_ = lean_ctor_get(v___x_5019_, 1);
v_isSharedCheck_5061_ = !lean_is_exclusive(v___x_5019_);
if (v_isSharedCheck_5061_ == 0)
{
lean_object* v_unused_5062_; 
v_unused_5062_ = lean_ctor_get(v___x_5019_, 0);
lean_dec(v_unused_5062_);
v___x_5023_ = v___x_5019_;
v_isShared_5024_ = v_isSharedCheck_5061_;
goto v_resetjp_5022_;
}
else
{
lean_inc(v_funVals_5021_);
lean_dec(v___x_5019_);
v___x_5023_ = lean_box(0);
v_isShared_5024_ = v_isSharedCheck_5061_;
goto v_resetjp_5022_;
}
v___jp_5016_:
{
lean_object* v___x_5017_; lean_object* v___x_5018_; 
v___x_5017_ = lean_box(0);
v___x_5018_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5018_, 0, v___x_5017_);
return v___x_5018_;
}
v_resetjp_5022_:
{
size_t v_sz_5025_; size_t v___x_5026_; lean_object* v___x_5027_; lean_object* v___x_5029_; 
v_sz_5025_ = lean_array_size(v_decls_5020_);
v___x_5026_ = ((size_t)0ULL);
lean_inc_ref(v_decls_5020_);
v___x_5027_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__0(v_sz_5025_, v___x_5026_, v_decls_5020_);
if (v_isShared_5024_ == 0)
{
lean_ctor_set(v___x_5023_, 0, v___x_5027_);
v___x_5029_ = v___x_5023_;
goto v_reusejp_5028_;
}
else
{
lean_object* v_reuseFailAlloc_5060_; 
v_reuseFailAlloc_5060_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5060_, 0, v___x_5027_);
lean_ctor_set(v_reuseFailAlloc_5060_, 1, v_funVals_5021_);
v___x_5029_ = v_reuseFailAlloc_5060_;
goto v_reusejp_5028_;
}
v_reusejp_5028_:
{
lean_object* v___x_5030_; lean_object* v___x_5031_; 
v___x_5030_ = lean_st_ref_put(v_a_5010_, v___x_5029_);
v___x_5031_ = l_Lean_Compiler_LCNF_UnreachableBranches_inferStep(v_a_5009_, v_a_5010_, v_a_5011_, v_a_5012_, v_a_5013_, v_a_5014_);
if (lean_ptr_tag(v___x_5031_) == 0)
{
lean_object* v_a_5032_; uint8_t v___x_5033_; 
v_a_5032_ = lean_ctor_get(v___x_5031_, 0);
lean_inc(v_a_5032_);
lean_dec_ref_known(v___x_5031_, 1);
v___x_5033_ = lean_unbox(v_a_5032_);
lean_dec(v_a_5032_);
if (v___x_5033_ == 0)
{
lean_object* v_toCold_5034_; lean_object* v_options_5035_; uint8_t v_hasTrace_5036_; 
v_toCold_5034_ = lean_ctor_get(v_a_5013_, 0);
v_options_5035_ = lean_ctor_get(v_toCold_5034_, 2);
v_hasTrace_5036_ = lean_ctor_get_uint8(v_options_5035_, sizeof(void*)*1);
if (v_hasTrace_5036_ == 0)
{
lean_dec(v_n_5008_);
goto v___jp_5016_;
}
else
{
lean_object* v_inheritedTraceOptions_5037_; lean_object* v___x_5038_; lean_object* v___x_5039_; uint8_t v___x_5040_; 
v_inheritedTraceOptions_5037_ = lean_ctor_get(v_toCold_5034_, 11);
v___x_5038_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__2));
v___x_5039_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__6, &l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__6_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__6);
v___x_5040_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_5037_, v_options_5035_, v___x_5039_);
if (v___x_5040_ == 0)
{
lean_dec(v_n_5008_);
goto v___jp_5016_;
}
else
{
lean_object* v___x_5041_; lean_object* v___x_5042_; lean_object* v___x_5043_; lean_object* v___x_5044_; lean_object* v___x_5045_; lean_object* v___x_5046_; lean_object* v___x_5047_; lean_object* v___x_5048_; 
v___x_5041_ = lean_obj_once(&l_Lean_Compiler_LCNF_UnreachableBranches_inferMain___closed__1, &l_Lean_Compiler_LCNF_UnreachableBranches_inferMain___closed__1_once, _init_l_Lean_Compiler_LCNF_UnreachableBranches_inferMain___closed__1);
v___x_5042_ = l_Nat_reprFast(v_n_5008_);
lean_dec(v_n_5008_);
v___x_5043_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_5043_, 0, v___x_5042_);
v___x_5044_ = l_Lean_MessageData_ofFormat(v___x_5043_);
v___x_5045_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5045_, 0, v___x_5041_);
lean_ctor_set(v___x_5045_, 1, v___x_5044_);
v___x_5046_ = lean_obj_once(&l_Lean_Compiler_LCNF_UnreachableBranches_inferMain___closed__3, &l_Lean_Compiler_LCNF_UnreachableBranches_inferMain___closed__3_once, _init_l_Lean_Compiler_LCNF_UnreachableBranches_inferMain___closed__3);
v___x_5047_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5047_, 0, v___x_5045_);
lean_ctor_set(v___x_5047_, 1, v___x_5046_);
v___x_5048_ = l_Lean_addTrace___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__1___redArg(v___x_5038_, v___x_5047_, v_a_5011_, v_a_5012_, v_a_5013_, v_a_5014_);
if (lean_ptr_tag(v___x_5048_) == 0)
{
lean_dec_ref_known(v___x_5048_, 1);
goto v___jp_5016_;
}
else
{
return v___x_5048_;
}
}
}
}
else
{
lean_object* v___x_5049_; lean_object* v___x_5050_; 
v___x_5049_ = lean_unsigned_to_nat(1u);
v___x_5050_ = lean_nat_add(v_n_5008_, v___x_5049_);
lean_dec(v_n_5008_);
v_n_5008_ = v___x_5050_;
goto _start;
}
}
else
{
lean_object* v_a_5052_; lean_object* v___x_5054_; uint8_t v_isShared_5055_; uint8_t v_isSharedCheck_5059_; 
lean_dec(v_n_5008_);
v_a_5052_ = lean_ctor_get(v___x_5031_, 0);
v_isSharedCheck_5059_ = !lean_is_exclusive(v___x_5031_);
if (v_isSharedCheck_5059_ == 0)
{
v___x_5054_ = v___x_5031_;
v_isShared_5055_ = v_isSharedCheck_5059_;
goto v_resetjp_5053_;
}
else
{
lean_inc(v_a_5052_);
lean_dec(v___x_5031_);
v___x_5054_ = lean_box(0);
v_isShared_5055_ = v_isSharedCheck_5059_;
goto v_resetjp_5053_;
}
v_resetjp_5053_:
{
lean_object* v___x_5057_; 
if (v_isShared_5055_ == 0)
{
v___x_5057_ = v___x_5054_;
goto v_reusejp_5056_;
}
else
{
lean_object* v_reuseFailAlloc_5058_; 
v_reuseFailAlloc_5058_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5058_, 0, v_a_5052_);
v___x_5057_ = v_reuseFailAlloc_5058_;
goto v_reusejp_5056_;
}
v_reusejp_5056_:
{
return v___x_5057_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_inferMain___boxed(lean_object* v_n_5063_, lean_object* v_a_5064_, lean_object* v_a_5065_, lean_object* v_a_5066_, lean_object* v_a_5067_, lean_object* v_a_5068_, lean_object* v_a_5069_, lean_object* v_a_5070_){
_start:
{
lean_object* v_res_5071_; 
v_res_5071_ = l_Lean_Compiler_LCNF_UnreachableBranches_inferMain(v_n_5063_, v_a_5064_, v_a_5065_, v_a_5066_, v_a_5067_, v_a_5068_, v_a_5069_);
lean_dec(v_a_5069_);
lean_dec_ref(v_a_5068_);
lean_dec(v_a_5067_);
lean_dec_ref(v_a_5066_);
lean_dec(v_a_5065_);
lean_dec_ref(v_a_5064_);
return v_res_5071_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__0___closed__0(void){
_start:
{
lean_object* v___x_5072_; 
v___x_5072_ = l_Lean_Compiler_LCNF_instInhabitedCode_default__1___redArg();
return v___x_5072_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__0(lean_object* v_msg_5073_){
_start:
{
lean_object* v___x_5074_; lean_object* v___x_5075_; 
v___x_5074_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__0___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__0___closed__0);
v___x_5075_ = lean_panic_fn_borrowed(v___x_5074_, v_msg_5073_);
return v___x_5075_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__2(lean_object* v_cls_5076_, lean_object* v_msg_5077_, lean_object* v___y_5078_, lean_object* v___y_5079_, lean_object* v___y_5080_, lean_object* v___y_5081_){
_start:
{
lean_object* v_ref_5083_; lean_object* v___x_5084_; lean_object* v_env_5085_; lean_object* v___x_5086_; lean_object* v___x_5087_; 
v_ref_5083_ = lean_ctor_get(v___y_5080_, 2);
v___x_5084_ = lean_st_ref_get(v___y_5081_);
v_env_5085_ = lean_ctor_get(v___x_5084_, 0);
lean_inc_ref(v_env_5085_);
lean_dec(v___x_5084_);
v___x_5086_ = lean_st_ref_get(v___y_5079_);
v___x_5087_ = l_Lean_Compiler_LCNF_getPurity___redArg(v___y_5078_);
if (lean_ptr_tag(v___x_5087_) == 0)
{
lean_object* v_a_5088_; lean_object* v___x_5090_; uint8_t v_isShared_5091_; uint8_t v_isSharedCheck_5147_; 
v_a_5088_ = lean_ctor_get(v___x_5087_, 0);
v_isSharedCheck_5147_ = !lean_is_exclusive(v___x_5087_);
if (v_isSharedCheck_5147_ == 0)
{
v___x_5090_ = v___x_5087_;
v_isShared_5091_ = v_isSharedCheck_5147_;
goto v_resetjp_5089_;
}
else
{
lean_inc(v_a_5088_);
lean_dec(v___x_5087_);
v___x_5090_ = lean_box(0);
v_isShared_5091_ = v_isSharedCheck_5147_;
goto v_resetjp_5089_;
}
v_resetjp_5089_:
{
lean_object* v_lctx_5092_; lean_object* v___x_5094_; uint8_t v_isShared_5095_; uint8_t v_isSharedCheck_5145_; 
v_lctx_5092_ = lean_ctor_get(v___x_5086_, 0);
v_isSharedCheck_5145_ = !lean_is_exclusive(v___x_5086_);
if (v_isSharedCheck_5145_ == 0)
{
lean_object* v_unused_5146_; 
v_unused_5146_ = lean_ctor_get(v___x_5086_, 1);
lean_dec(v_unused_5146_);
v___x_5094_ = v___x_5086_;
v_isShared_5095_ = v_isSharedCheck_5145_;
goto v_resetjp_5093_;
}
else
{
lean_inc(v_lctx_5092_);
lean_dec(v___x_5086_);
v___x_5094_ = lean_box(0);
v_isShared_5095_ = v_isSharedCheck_5145_;
goto v_resetjp_5093_;
}
v_resetjp_5093_:
{
uint8_t v___x_5096_; lean_object* v___x_5097_; lean_object* v___x_5098_; lean_object* v___x_5099_; lean_object* v___x_5100_; lean_object* v___x_5102_; 
v___x_5096_ = lean_unbox(v_a_5088_);
lean_dec(v_a_5088_);
v___x_5097_ = l_Lean_Compiler_LCNF_LCtx_toLocalContext(v_lctx_5092_, v___x_5096_);
lean_dec_ref(v_lctx_5092_);
v___x_5098_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_5080_);
v___x_5099_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg___closed__1);
v___x_5100_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_5100_, 0, v_env_5085_);
lean_ctor_set(v___x_5100_, 1, v___x_5099_);
lean_ctor_set(v___x_5100_, 2, v___x_5097_);
lean_ctor_set(v___x_5100_, 3, v___x_5098_);
if (v_isShared_5095_ == 0)
{
lean_ctor_set_tag(v___x_5094_, 3);
lean_ctor_set(v___x_5094_, 1, v_msg_5077_);
lean_ctor_set(v___x_5094_, 0, v___x_5100_);
v___x_5102_ = v___x_5094_;
goto v_reusejp_5101_;
}
else
{
lean_object* v_reuseFailAlloc_5144_; 
v_reuseFailAlloc_5144_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5144_, 0, v___x_5100_);
lean_ctor_set(v_reuseFailAlloc_5144_, 1, v_msg_5077_);
v___x_5102_ = v_reuseFailAlloc_5144_;
goto v_reusejp_5101_;
}
v_reusejp_5101_:
{
lean_object* v___x_5103_; lean_object* v_traceState_5104_; lean_object* v_env_5105_; lean_object* v_nextMacroScope_5106_; lean_object* v_ngen_5107_; lean_object* v_auxDeclNGen_5108_; lean_object* v_cache_5109_; lean_object* v_recordedDeps_5110_; lean_object* v_messages_5111_; lean_object* v_infoState_5112_; lean_object* v_snapshotTasks_5113_; lean_object* v___x_5115_; uint8_t v_isShared_5116_; uint8_t v_isSharedCheck_5143_; 
v___x_5103_ = lean_st_ref_take(v___y_5081_);
v_traceState_5104_ = lean_ctor_get(v___x_5103_, 4);
v_env_5105_ = lean_ctor_get(v___x_5103_, 0);
v_nextMacroScope_5106_ = lean_ctor_get(v___x_5103_, 1);
v_ngen_5107_ = lean_ctor_get(v___x_5103_, 2);
v_auxDeclNGen_5108_ = lean_ctor_get(v___x_5103_, 3);
v_cache_5109_ = lean_ctor_get(v___x_5103_, 5);
v_recordedDeps_5110_ = lean_ctor_get(v___x_5103_, 6);
v_messages_5111_ = lean_ctor_get(v___x_5103_, 7);
v_infoState_5112_ = lean_ctor_get(v___x_5103_, 8);
v_snapshotTasks_5113_ = lean_ctor_get(v___x_5103_, 9);
v_isSharedCheck_5143_ = !lean_is_exclusive(v___x_5103_);
if (v_isSharedCheck_5143_ == 0)
{
v___x_5115_ = v___x_5103_;
v_isShared_5116_ = v_isSharedCheck_5143_;
goto v_resetjp_5114_;
}
else
{
lean_inc(v_snapshotTasks_5113_);
lean_inc(v_infoState_5112_);
lean_inc(v_messages_5111_);
lean_inc(v_recordedDeps_5110_);
lean_inc(v_cache_5109_);
lean_inc(v_traceState_5104_);
lean_inc(v_auxDeclNGen_5108_);
lean_inc(v_ngen_5107_);
lean_inc(v_nextMacroScope_5106_);
lean_inc(v_env_5105_);
lean_dec(v___x_5103_);
v___x_5115_ = lean_box(0);
v_isShared_5116_ = v_isSharedCheck_5143_;
goto v_resetjp_5114_;
}
v_resetjp_5114_:
{
uint64_t v_tid_5117_; lean_object* v_traces_5118_; lean_object* v___x_5120_; uint8_t v_isShared_5121_; uint8_t v_isSharedCheck_5142_; 
v_tid_5117_ = lean_ctor_get_uint64(v_traceState_5104_, sizeof(void*)*1);
v_traces_5118_ = lean_ctor_get(v_traceState_5104_, 0);
v_isSharedCheck_5142_ = !lean_is_exclusive(v_traceState_5104_);
if (v_isSharedCheck_5142_ == 0)
{
v___x_5120_ = v_traceState_5104_;
v_isShared_5121_ = v_isSharedCheck_5142_;
goto v_resetjp_5119_;
}
else
{
lean_inc(v_traces_5118_);
lean_dec(v_traceState_5104_);
v___x_5120_ = lean_box(0);
v_isShared_5121_ = v_isSharedCheck_5142_;
goto v_resetjp_5119_;
}
v_resetjp_5119_:
{
lean_object* v___x_5122_; lean_object* v___x_5123_; double v___x_5124_; uint8_t v___x_5125_; lean_object* v___x_5126_; lean_object* v___x_5127_; lean_object* v___x_5128_; lean_object* v___x_5129_; lean_object* v___x_5130_; lean_object* v___x_5131_; lean_object* v___x_5133_; 
v___x_5122_ = lean_box(0);
v___x_5123_ = lean_box(0);
v___x_5124_ = lean_float_of_bits(0ULL);
v___x_5125_ = 0;
v___x_5126_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__3));
v___x_5127_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_5127_, 0, v_cls_5076_);
lean_ctor_set(v___x_5127_, 1, v___x_5123_);
lean_ctor_set(v___x_5127_, 2, v___x_5126_);
lean_ctor_set_float(v___x_5127_, sizeof(void*)*3, v___x_5124_);
lean_ctor_set_float(v___x_5127_, sizeof(void*)*3 + 8, v___x_5124_);
lean_ctor_set_uint8(v___x_5127_, sizeof(void*)*3 + 16, v___x_5125_);
v___x_5128_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__1___redArg___closed__0));
v___x_5129_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v___x_5129_, 0, v___x_5127_);
lean_ctor_set(v___x_5129_, 1, v___x_5102_);
lean_ctor_set(v___x_5129_, 2, v___x_5128_);
lean_inc(v_ref_5083_);
v___x_5130_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5130_, 0, v_ref_5083_);
lean_ctor_set(v___x_5130_, 1, v___x_5129_);
v___x_5131_ = l_Lean_PersistentArray_push___redArg(v_traces_5118_, v___x_5130_);
if (v_isShared_5121_ == 0)
{
lean_ctor_set(v___x_5120_, 0, v___x_5131_);
v___x_5133_ = v___x_5120_;
goto v_reusejp_5132_;
}
else
{
lean_object* v_reuseFailAlloc_5141_; 
v_reuseFailAlloc_5141_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_5141_, 0, v___x_5131_);
lean_ctor_set_uint64(v_reuseFailAlloc_5141_, sizeof(void*)*1, v_tid_5117_);
v___x_5133_ = v_reuseFailAlloc_5141_;
goto v_reusejp_5132_;
}
v_reusejp_5132_:
{
lean_object* v___x_5135_; 
if (v_isShared_5116_ == 0)
{
lean_ctor_set(v___x_5115_, 4, v___x_5133_);
v___x_5135_ = v___x_5115_;
goto v_reusejp_5134_;
}
else
{
lean_object* v_reuseFailAlloc_5140_; 
v_reuseFailAlloc_5140_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_5140_, 0, v_env_5105_);
lean_ctor_set(v_reuseFailAlloc_5140_, 1, v_nextMacroScope_5106_);
lean_ctor_set(v_reuseFailAlloc_5140_, 2, v_ngen_5107_);
lean_ctor_set(v_reuseFailAlloc_5140_, 3, v_auxDeclNGen_5108_);
lean_ctor_set(v_reuseFailAlloc_5140_, 4, v___x_5133_);
lean_ctor_set(v_reuseFailAlloc_5140_, 5, v_cache_5109_);
lean_ctor_set(v_reuseFailAlloc_5140_, 6, v_recordedDeps_5110_);
lean_ctor_set(v_reuseFailAlloc_5140_, 7, v_messages_5111_);
lean_ctor_set(v_reuseFailAlloc_5140_, 8, v_infoState_5112_);
lean_ctor_set(v_reuseFailAlloc_5140_, 9, v_snapshotTasks_5113_);
v___x_5135_ = v_reuseFailAlloc_5140_;
goto v_reusejp_5134_;
}
v_reusejp_5134_:
{
lean_object* v___x_5136_; lean_object* v___x_5138_; 
v___x_5136_ = lean_st_ref_put(v___y_5081_, v___x_5135_);
if (v_isShared_5091_ == 0)
{
lean_ctor_set(v___x_5090_, 0, v___x_5122_);
v___x_5138_ = v___x_5090_;
goto v_reusejp_5137_;
}
else
{
lean_object* v_reuseFailAlloc_5139_; 
v_reuseFailAlloc_5139_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5139_, 0, v___x_5122_);
v___x_5138_ = v_reuseFailAlloc_5139_;
goto v_reusejp_5137_;
}
v_reusejp_5137_:
{
return v___x_5138_;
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
lean_object* v_a_5148_; lean_object* v___x_5150_; uint8_t v_isShared_5151_; uint8_t v_isSharedCheck_5155_; 
lean_dec(v___x_5086_);
lean_dec_ref(v_env_5085_);
lean_dec_ref(v_msg_5077_);
lean_dec(v_cls_5076_);
v_a_5148_ = lean_ctor_get(v___x_5087_, 0);
v_isSharedCheck_5155_ = !lean_is_exclusive(v___x_5087_);
if (v_isSharedCheck_5155_ == 0)
{
v___x_5150_ = v___x_5087_;
v_isShared_5151_ = v_isSharedCheck_5155_;
goto v_resetjp_5149_;
}
else
{
lean_inc(v_a_5148_);
lean_dec(v___x_5087_);
v___x_5150_ = lean_box(0);
v_isShared_5151_ = v_isSharedCheck_5155_;
goto v_resetjp_5149_;
}
v_resetjp_5149_:
{
lean_object* v___x_5153_; 
if (v_isShared_5151_ == 0)
{
v___x_5153_ = v___x_5150_;
goto v_reusejp_5152_;
}
else
{
lean_object* v_reuseFailAlloc_5154_; 
v_reuseFailAlloc_5154_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5154_, 0, v_a_5148_);
v___x_5153_ = v_reuseFailAlloc_5154_;
goto v_reusejp_5152_;
}
v_reusejp_5152_:
{
return v___x_5153_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__2___boxed(lean_object* v_cls_5156_, lean_object* v_msg_5157_, lean_object* v___y_5158_, lean_object* v___y_5159_, lean_object* v___y_5160_, lean_object* v___y_5161_, lean_object* v___y_5162_){
_start:
{
lean_object* v_res_5163_; 
v_res_5163_ = l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__2(v_cls_5156_, v_msg_5157_, v___y_5158_, v___y_5159_, v___y_5160_, v___y_5161_);
lean_dec(v___y_5161_);
lean_dec_ref(v___y_5160_);
lean_dec(v___y_5159_);
lean_dec_ref(v___y_5158_);
return v_res_5163_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__4___redArg(lean_object* v_as_5164_, size_t v_i_5165_, size_t v_stop_5166_, lean_object* v_b_5167_){
_start:
{
uint8_t v___x_5169_; 
v___x_5169_ = lean_usize_dec_eq(v_i_5165_, v_stop_5166_);
if (v___x_5169_ == 0)
{
lean_object* v_fst_5170_; lean_object* v_snd_5171_; lean_object* v___x_5172_; lean_object* v_snd_5173_; lean_object* v_fst_5174_; lean_object* v_fst_5175_; lean_object* v_snd_5176_; lean_object* v___x_5178_; uint8_t v_isShared_5179_; uint8_t v_isSharedCheck_5190_; 
v_fst_5170_ = lean_ctor_get(v_b_5167_, 0);
lean_inc(v_fst_5170_);
v_snd_5171_ = lean_ctor_get(v_b_5167_, 1);
lean_inc(v_snd_5171_);
lean_dec_ref(v_b_5167_);
v___x_5172_ = lean_array_uget_borrowed(v_as_5164_, v_i_5165_);
v_snd_5173_ = lean_ctor_get(v___x_5172_, 1);
lean_inc(v_snd_5173_);
v_fst_5174_ = lean_ctor_get(v___x_5172_, 0);
v_fst_5175_ = lean_ctor_get(v_snd_5173_, 0);
v_snd_5176_ = lean_ctor_get(v_snd_5173_, 1);
v_isSharedCheck_5190_ = !lean_is_exclusive(v_snd_5173_);
if (v_isSharedCheck_5190_ == 0)
{
v___x_5178_ = v_snd_5173_;
v_isShared_5179_ = v_isSharedCheck_5190_;
goto v_resetjp_5177_;
}
else
{
lean_inc(v_snd_5176_);
lean_inc(v_fst_5175_);
lean_dec(v_snd_5173_);
v___x_5178_ = lean_box(0);
v_isShared_5179_ = v_isSharedCheck_5190_;
goto v_resetjp_5177_;
}
v_resetjp_5177_:
{
lean_object* v_fvarId_5180_; lean_object* v___x_5181_; lean_object* v___x_5182_; lean_object* v___x_5183_; lean_object* v___x_5185_; 
v_fvarId_5180_ = lean_ctor_get(v_fst_5174_, 0);
v___x_5181_ = l_Lean_Compiler_LCNF_attachCodeDecls___redArg(v_fst_5175_, v_fst_5170_);
lean_dec(v_fst_5175_);
v___x_5182_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5182_, 0, v_snd_5176_);
lean_inc(v_fvarId_5180_);
v___x_5183_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0___redArg(v_snd_5171_, v_fvarId_5180_, v___x_5182_);
if (v_isShared_5179_ == 0)
{
lean_ctor_set(v___x_5178_, 1, v___x_5183_);
lean_ctor_set(v___x_5178_, 0, v___x_5181_);
v___x_5185_ = v___x_5178_;
goto v_reusejp_5184_;
}
else
{
lean_object* v_reuseFailAlloc_5189_; 
v_reuseFailAlloc_5189_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5189_, 0, v___x_5181_);
lean_ctor_set(v_reuseFailAlloc_5189_, 1, v___x_5183_);
v___x_5185_ = v_reuseFailAlloc_5189_;
goto v_reusejp_5184_;
}
v_reusejp_5184_:
{
size_t v___x_5186_; size_t v___x_5187_; 
v___x_5186_ = ((size_t)1ULL);
v___x_5187_ = lean_usize_add(v_i_5165_, v___x_5186_);
v_i_5165_ = v___x_5187_;
v_b_5167_ = v___x_5185_;
goto _start;
}
}
}
else
{
lean_object* v___x_5191_; 
v___x_5191_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5191_, 0, v_b_5167_);
return v___x_5191_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__4___redArg___boxed(lean_object* v_as_5192_, lean_object* v_i_5193_, lean_object* v_stop_5194_, lean_object* v_b_5195_, lean_object* v___y_5196_){
_start:
{
size_t v_i_boxed_5197_; size_t v_stop_boxed_5198_; lean_object* v_res_5199_; 
v_i_boxed_5197_ = lean_unbox_usize(v_i_5193_);
lean_dec(v_i_5193_);
v_stop_boxed_5198_ = lean_unbox_usize(v_stop_5194_);
lean_dec(v_stop_5194_);
v_res_5199_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__4___redArg(v_as_5192_, v_i_boxed_5197_, v_stop_boxed_5198_, v_b_5195_);
lean_dec_ref(v_as_5192_);
return v_res_5199_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1_spec__1___redArg(lean_object* v_a_5200_, lean_object* v_x_5201_){
_start:
{
if (!lean_is_scalar(v_x_5201_))
{
lean_object* v_key_5203_; lean_object* v_value_5204_; lean_object* v_tail_5205_; uint8_t v___x_5206_; 
v_key_5203_ = lean_ctor_get(v_x_5201_, 0);
v_value_5204_ = lean_ctor_get(v_x_5201_, 1);
v_tail_5205_ = lean_ctor_get(v_x_5201_, 2);
v___x_5206_ = l_Lean_instBEqFVarId_beq(v_key_5203_, v_a_5200_);
if (v___x_5206_ == 0)
{
v_x_5201_ = v_tail_5205_;
goto _start;
}
else
{
lean_object* v___x_5208_; 
lean_inc(v_value_5204_);
v___x_5208_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5208_, 0, v_value_5204_);
return v___x_5208_;
}
}
else
{
lean_object* v___x_5202_; 
v___x_5202_ = lean_box(0);
return v___x_5202_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1_spec__1___redArg___boxed(lean_object* v_a_5209_, lean_object* v_x_5210_){
_start:
{
lean_object* v_res_5211_; 
v_res_5211_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1_spec__1___redArg(v_a_5209_, v_x_5210_);
lean_dec(v_x_5210_);
lean_dec(v_a_5209_);
return v_res_5211_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1___redArg(lean_object* v_m_5212_, lean_object* v_a_5213_){
_start:
{
lean_object* v_buckets_5214_; lean_object* v___x_5215_; uint64_t v___x_5216_; uint64_t v___x_5217_; uint64_t v___x_5218_; uint64_t v_fold_5219_; uint64_t v___x_5220_; uint64_t v___x_5221_; uint64_t v___x_5222_; size_t v___x_5223_; size_t v___x_5224_; size_t v___x_5225_; size_t v___x_5226_; size_t v___x_5227_; lean_object* v___x_5228_; lean_object* v___x_5229_; 
v_buckets_5214_ = lean_ctor_get(v_m_5212_, 1);
v___x_5215_ = lean_array_get_size(v_buckets_5214_);
v___x_5216_ = l_Lean_instHashableFVarId_hash(v_a_5213_);
v___x_5217_ = 32ULL;
v___x_5218_ = lean_uint64_shift_right(v___x_5216_, v___x_5217_);
v_fold_5219_ = lean_uint64_xor(v___x_5216_, v___x_5218_);
v___x_5220_ = 16ULL;
v___x_5221_ = lean_uint64_shift_right(v_fold_5219_, v___x_5220_);
v___x_5222_ = lean_uint64_xor(v_fold_5219_, v___x_5221_);
v___x_5223_ = lean_uint64_to_usize(v___x_5222_);
v___x_5224_ = lean_usize_of_nat(v___x_5215_);
v___x_5225_ = ((size_t)1ULL);
v___x_5226_ = lean_usize_sub(v___x_5224_, v___x_5225_);
v___x_5227_ = lean_usize_land(v___x_5223_, v___x_5226_);
v___x_5228_ = lean_array_uget_borrowed(v_buckets_5214_, v___x_5227_);
v___x_5229_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1_spec__1___redArg(v_a_5213_, v___x_5228_);
return v___x_5229_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1___redArg___boxed(lean_object* v_m_5230_, lean_object* v_a_5231_){
_start:
{
lean_object* v_res_5232_; 
v_res_5232_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1___redArg(v_m_5230_, v_a_5231_);
lean_dec(v_a_5231_);
lean_dec_ref(v_m_5230_);
return v_res_5232_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__3_spec__4(lean_object* v_assignment_5233_, lean_object* v_as_5234_, size_t v_i_5235_, size_t v_stop_5236_, lean_object* v_b_5237_, lean_object* v___y_5238_, lean_object* v___y_5239_, lean_object* v___y_5240_, lean_object* v___y_5241_){
_start:
{
lean_object* v_a_5244_; uint8_t v___x_5248_; 
v___x_5248_ = lean_usize_dec_eq(v_i_5235_, v_stop_5236_);
if (v___x_5248_ == 0)
{
lean_object* v___x_5249_; lean_object* v_fvarId_5250_; lean_object* v___x_5251_; 
v___x_5249_ = lean_array_uget_borrowed(v_as_5234_, v_i_5235_);
v_fvarId_5250_ = lean_ctor_get(v___x_5249_, 0);
v___x_5251_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1___redArg(v_assignment_5233_, v_fvarId_5250_);
if (lean_obj_tag(v___x_5251_) == 1)
{
lean_object* v_val_5252_; lean_object* v___x_5253_; 
v_val_5252_ = lean_ctor_get(v___x_5251_, 0);
lean_inc(v_val_5252_);
lean_dec_ref_known(v___x_5251_, 1);
v___x_5253_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral(v_val_5252_, v___y_5238_, v___y_5239_, v___y_5240_, v___y_5241_);
if (lean_ptr_tag(v___x_5253_) == 0)
{
lean_object* v_a_5254_; 
v_a_5254_ = lean_ctor_get(v___x_5253_, 0);
lean_inc(v_a_5254_);
lean_dec_ref_known(v___x_5253_, 1);
if (lean_obj_tag(v_a_5254_) == 1)
{
lean_object* v_val_5255_; lean_object* v___x_5256_; lean_object* v___x_5257_; 
v_val_5255_ = lean_ctor_get(v_a_5254_, 0);
lean_inc(v_val_5255_);
lean_dec_ref_known(v_a_5254_, 1);
lean_inc(v___x_5249_);
v___x_5256_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5256_, 0, v___x_5249_);
lean_ctor_set(v___x_5256_, 1, v_val_5255_);
v___x_5257_ = lean_array_push(v_b_5237_, v___x_5256_);
v_a_5244_ = v___x_5257_;
goto v___jp_5243_;
}
else
{
lean_dec(v_a_5254_);
v_a_5244_ = v_b_5237_;
goto v___jp_5243_;
}
}
else
{
lean_object* v_a_5258_; lean_object* v___x_5260_; uint8_t v_isShared_5261_; uint8_t v_isSharedCheck_5265_; 
lean_dec_ref(v_b_5237_);
v_a_5258_ = lean_ctor_get(v___x_5253_, 0);
v_isSharedCheck_5265_ = !lean_is_exclusive(v___x_5253_);
if (v_isSharedCheck_5265_ == 0)
{
v___x_5260_ = v___x_5253_;
v_isShared_5261_ = v_isSharedCheck_5265_;
goto v_resetjp_5259_;
}
else
{
lean_inc(v_a_5258_);
lean_dec(v___x_5253_);
v___x_5260_ = lean_box(0);
v_isShared_5261_ = v_isSharedCheck_5265_;
goto v_resetjp_5259_;
}
v_resetjp_5259_:
{
lean_object* v___x_5263_; 
if (v_isShared_5261_ == 0)
{
v___x_5263_ = v___x_5260_;
goto v_reusejp_5262_;
}
else
{
lean_object* v_reuseFailAlloc_5264_; 
v_reuseFailAlloc_5264_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5264_, 0, v_a_5258_);
v___x_5263_ = v_reuseFailAlloc_5264_;
goto v_reusejp_5262_;
}
v_reusejp_5262_:
{
return v___x_5263_;
}
}
}
}
else
{
lean_dec(v___x_5251_);
v_a_5244_ = v_b_5237_;
goto v___jp_5243_;
}
}
else
{
lean_object* v___x_5266_; 
v___x_5266_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5266_, 0, v_b_5237_);
return v___x_5266_;
}
v___jp_5243_:
{
size_t v___x_5245_; size_t v___x_5246_; 
v___x_5245_ = ((size_t)1ULL);
v___x_5246_ = lean_usize_add(v_i_5235_, v___x_5245_);
v_i_5235_ = v___x_5246_;
v_b_5237_ = v_a_5244_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__3_spec__4___boxed(lean_object* v_assignment_5267_, lean_object* v_as_5268_, lean_object* v_i_5269_, lean_object* v_stop_5270_, lean_object* v_b_5271_, lean_object* v___y_5272_, lean_object* v___y_5273_, lean_object* v___y_5274_, lean_object* v___y_5275_, lean_object* v___y_5276_){
_start:
{
size_t v_i_boxed_5277_; size_t v_stop_boxed_5278_; lean_object* v_res_5279_; 
v_i_boxed_5277_ = lean_unbox_usize(v_i_5269_);
lean_dec(v_i_5269_);
v_stop_boxed_5278_ = lean_unbox_usize(v_stop_5270_);
lean_dec(v_stop_5270_);
v_res_5279_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__3_spec__4(v_assignment_5267_, v_as_5268_, v_i_boxed_5277_, v_stop_boxed_5278_, v_b_5271_, v___y_5272_, v___y_5273_, v___y_5274_, v___y_5275_);
lean_dec(v___y_5275_);
lean_dec_ref(v___y_5274_);
lean_dec(v___y_5273_);
lean_dec_ref(v___y_5272_);
lean_dec_ref(v_as_5268_);
lean_dec_ref(v_assignment_5267_);
return v_res_5279_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__3(lean_object* v_assignment_5282_, lean_object* v_as_5283_, lean_object* v_start_5284_, lean_object* v_stop_5285_, lean_object* v___y_5286_, lean_object* v___y_5287_, lean_object* v___y_5288_, lean_object* v___y_5289_){
_start:
{
lean_object* v___x_5291_; uint8_t v___x_5292_; 
v___x_5291_ = ((lean_object*)(l_Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__3___closed__0));
v___x_5292_ = lean_nat_dec_lt(v_start_5284_, v_stop_5285_);
if (v___x_5292_ == 0)
{
lean_object* v___x_5293_; 
v___x_5293_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5293_, 0, v___x_5291_);
return v___x_5293_;
}
else
{
lean_object* v___x_5294_; uint8_t v___x_5295_; 
v___x_5294_ = lean_array_get_size(v_as_5283_);
v___x_5295_ = lean_nat_dec_le(v_stop_5285_, v___x_5294_);
if (v___x_5295_ == 0)
{
uint8_t v___x_5296_; 
v___x_5296_ = lean_nat_dec_lt(v_start_5284_, v___x_5294_);
if (v___x_5296_ == 0)
{
lean_object* v___x_5297_; 
v___x_5297_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5297_, 0, v___x_5291_);
return v___x_5297_;
}
else
{
size_t v___x_5298_; size_t v___x_5299_; lean_object* v___x_5300_; 
v___x_5298_ = lean_usize_of_nat(v_start_5284_);
v___x_5299_ = lean_usize_of_nat(v___x_5294_);
v___x_5300_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__3_spec__4(v_assignment_5282_, v_as_5283_, v___x_5298_, v___x_5299_, v___x_5291_, v___y_5286_, v___y_5287_, v___y_5288_, v___y_5289_);
return v___x_5300_;
}
}
else
{
size_t v___x_5301_; size_t v___x_5302_; lean_object* v___x_5303_; 
v___x_5301_ = lean_usize_of_nat(v_start_5284_);
v___x_5302_ = lean_usize_of_nat(v_stop_5285_);
v___x_5303_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__3_spec__4(v_assignment_5282_, v_as_5283_, v___x_5301_, v___x_5302_, v___x_5291_, v___y_5286_, v___y_5287_, v___y_5288_, v___y_5289_);
return v___x_5303_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__3___boxed(lean_object* v_assignment_5304_, lean_object* v_as_5305_, lean_object* v_start_5306_, lean_object* v_stop_5307_, lean_object* v___y_5308_, lean_object* v___y_5309_, lean_object* v___y_5310_, lean_object* v___y_5311_, lean_object* v___y_5312_){
_start:
{
lean_object* v_res_5313_; 
v_res_5313_ = l_Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__3(v_assignment_5304_, v_as_5305_, v_start_5306_, v_stop_5307_, v___y_5308_, v___y_5309_, v___y_5310_, v___y_5311_);
lean_dec(v___y_5311_);
lean_dec_ref(v___y_5310_);
lean_dec(v___y_5309_);
lean_dec_ref(v___y_5308_);
lean_dec(v_stop_5307_);
lean_dec(v_start_5306_);
lean_dec_ref(v_as_5305_);
lean_dec_ref(v_assignment_5304_);
return v_res_5313_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go___closed__2(void){
_start:
{
lean_object* v___x_5316_; lean_object* v___x_5317_; lean_object* v___x_5318_; lean_object* v___x_5319_; lean_object* v___x_5320_; lean_object* v___x_5321_; 
v___x_5316_ = ((lean_object*)(l_Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor___closed__2));
v___x_5317_ = lean_unsigned_to_nat(9u);
v___x_5318_ = lean_unsigned_to_nat(664u);
v___x_5319_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go___closed__1));
v___x_5320_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go___closed__0));
v___x_5321_ = l_mkPanicMessageWithDecl(v___x_5320_, v___x_5319_, v___x_5318_, v___x_5317_, v___x_5316_);
return v___x_5321_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__5(lean_object* v_resultType_5324_, lean_object* v_discrVal_5325_, lean_object* v_discr_5326_, lean_object* v_assignment_5327_, lean_object* v_i_5328_, lean_object* v_as_5329_, lean_object* v___y_5330_, lean_object* v___y_5331_, lean_object* v___y_5332_, lean_object* v___y_5333_){
_start:
{
lean_object* v___x_5335_; uint8_t v___x_5336_; 
v___x_5335_ = lean_array_get_size(v_as_5329_);
v___x_5336_ = lean_nat_dec_lt(v_i_5328_, v___x_5335_);
if (v___x_5336_ == 0)
{
lean_object* v___x_5337_; 
lean_dec(v_i_5328_);
lean_dec(v_discr_5326_);
lean_dec_ref(v_resultType_5324_);
v___x_5337_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5337_, 0, v_as_5329_);
return v___x_5337_;
}
else
{
lean_object* v_a_5338_; lean_object* v_a_5340_; 
v_a_5338_ = lean_array_fget_borrowed(v_as_5329_, v_i_5328_);
if (lean_obj_tag(v_a_5338_) == 0)
{
lean_object* v_ctorName_5351_; lean_object* v_params_5352_; lean_object* v_code_5353_; uint8_t v___x_5354_; lean_object* v___y_5356_; lean_object* v___y_5357_; uint8_t v___x_5369_; 
v_ctorName_5351_ = lean_ctor_get(v_a_5338_, 0);
v_params_5352_ = lean_ctor_get(v_a_5338_, 1);
v_code_5353_ = lean_ctor_get(v_a_5338_, 2);
v___x_5354_ = 0;
v___x_5369_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_containsCtor(v_discrVal_5325_, v_ctorName_5351_);
if (v___x_5369_ == 0)
{
lean_object* v_toCold_5370_; lean_object* v_options_5371_; uint8_t v_hasTrace_5372_; 
v_toCold_5370_ = lean_ctor_get(v___y_5332_, 0);
v_options_5371_ = lean_ctor_get(v_toCold_5370_, 2);
v_hasTrace_5372_ = lean_ctor_get_uint8(v_options_5371_, sizeof(void*)*1);
if (v_hasTrace_5372_ == 0)
{
lean_inc_ref(v_code_5353_);
v___y_5356_ = v___y_5331_;
v___y_5357_ = v_code_5353_;
goto v___jp_5355_;
}
else
{
lean_object* v_inheritedTraceOptions_5373_; lean_object* v_cls_5374_; lean_object* v___x_5375_; uint8_t v___x_5376_; 
v_inheritedTraceOptions_5373_ = lean_ctor_get(v_toCold_5370_, 11);
v_cls_5374_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__2));
v___x_5375_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__6, &l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__6_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__6);
v___x_5376_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_5373_, v_options_5371_, v___x_5375_);
if (v___x_5376_ == 0)
{
lean_inc_ref(v_code_5353_);
v___y_5356_ = v___y_5331_;
v___y_5357_ = v_code_5353_;
goto v___jp_5355_;
}
else
{
lean_object* v___x_5377_; 
lean_inc(v_discr_5326_);
v___x_5377_ = l_Lean_Compiler_LCNF_getBinderName(v_discr_5326_, v___y_5330_, v___y_5331_, v___y_5332_, v___y_5333_);
if (lean_ptr_tag(v___x_5377_) == 0)
{
lean_object* v_a_5378_; lean_object* v___x_5379_; lean_object* v___x_5380_; lean_object* v___x_5381_; lean_object* v___x_5382_; lean_object* v___x_5383_; lean_object* v___x_5384_; lean_object* v___x_5385_; lean_object* v___x_5386_; lean_object* v___x_5387_; lean_object* v___x_5388_; 
v_a_5378_ = lean_ctor_get(v___x_5377_, 0);
lean_inc(v_a_5378_);
lean_dec_ref_known(v___x_5377_, 1);
v___x_5379_ = ((lean_object*)(l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__5___closed__0));
v___x_5380_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_a_5378_, v___x_5376_);
v___x_5381_ = lean_string_append(v___x_5379_, v___x_5380_);
lean_dec_ref(v___x_5380_);
v___x_5382_ = ((lean_object*)(l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__5___closed__1));
v___x_5383_ = lean_string_append(v___x_5381_, v___x_5382_);
lean_inc(v_ctorName_5351_);
v___x_5384_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_ctorName_5351_, v___x_5376_);
v___x_5385_ = lean_string_append(v___x_5383_, v___x_5384_);
lean_dec_ref(v___x_5384_);
v___x_5386_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_5386_, 0, v___x_5385_);
v___x_5387_ = l_Lean_MessageData_ofFormat(v___x_5386_);
v___x_5388_ = l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__2(v_cls_5374_, v___x_5387_, v___y_5330_, v___y_5331_, v___y_5332_, v___y_5333_);
if (lean_ptr_tag(v___x_5388_) == 0)
{
lean_dec_ref_known(v___x_5388_, 1);
lean_inc_ref(v_code_5353_);
v___y_5356_ = v___y_5331_;
v___y_5357_ = v_code_5353_;
goto v___jp_5355_;
}
else
{
lean_object* v_a_5389_; lean_object* v___x_5391_; uint8_t v_isShared_5392_; uint8_t v_isSharedCheck_5396_; 
lean_dec_ref(v_as_5329_);
lean_dec(v_i_5328_);
lean_dec(v_discr_5326_);
lean_dec_ref(v_resultType_5324_);
v_a_5389_ = lean_ctor_get(v___x_5388_, 0);
v_isSharedCheck_5396_ = !lean_is_exclusive(v___x_5388_);
if (v_isSharedCheck_5396_ == 0)
{
v___x_5391_ = v___x_5388_;
v_isShared_5392_ = v_isSharedCheck_5396_;
goto v_resetjp_5390_;
}
else
{
lean_inc(v_a_5389_);
lean_dec(v___x_5388_);
v___x_5391_ = lean_box(0);
v_isShared_5392_ = v_isSharedCheck_5396_;
goto v_resetjp_5390_;
}
v_resetjp_5390_:
{
lean_object* v___x_5394_; 
if (v_isShared_5392_ == 0)
{
v___x_5394_ = v___x_5391_;
goto v_reusejp_5393_;
}
else
{
lean_object* v_reuseFailAlloc_5395_; 
v_reuseFailAlloc_5395_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5395_, 0, v_a_5389_);
v___x_5394_ = v_reuseFailAlloc_5395_;
goto v_reusejp_5393_;
}
v_reusejp_5393_:
{
return v___x_5394_;
}
}
}
}
else
{
lean_object* v_a_5397_; lean_object* v___x_5399_; uint8_t v_isShared_5400_; uint8_t v_isSharedCheck_5404_; 
lean_dec_ref(v_as_5329_);
lean_dec(v_i_5328_);
lean_dec(v_discr_5326_);
lean_dec_ref(v_resultType_5324_);
v_a_5397_ = lean_ctor_get(v___x_5377_, 0);
v_isSharedCheck_5404_ = !lean_is_exclusive(v___x_5377_);
if (v_isSharedCheck_5404_ == 0)
{
v___x_5399_ = v___x_5377_;
v_isShared_5400_ = v_isSharedCheck_5404_;
goto v_resetjp_5398_;
}
else
{
lean_inc(v_a_5397_);
lean_dec(v___x_5377_);
v___x_5399_ = lean_box(0);
v_isShared_5400_ = v_isSharedCheck_5404_;
goto v_resetjp_5398_;
}
v_resetjp_5398_:
{
lean_object* v___x_5402_; 
if (v_isShared_5400_ == 0)
{
v___x_5402_ = v___x_5399_;
goto v_reusejp_5401_;
}
else
{
lean_object* v_reuseFailAlloc_5403_; 
v_reuseFailAlloc_5403_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5403_, 0, v_a_5397_);
v___x_5402_ = v_reuseFailAlloc_5403_;
goto v_reusejp_5401_;
}
v_reusejp_5401_:
{
return v___x_5402_;
}
}
}
}
}
}
else
{
lean_object* v___x_5405_; lean_object* v___x_5406_; lean_object* v___x_5407_; 
v___x_5405_ = lean_unsigned_to_nat(0u);
v___x_5406_ = lean_array_get_size(v_params_5352_);
v___x_5407_ = l_Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__3(v_assignment_5327_, v_params_5352_, v___x_5405_, v___x_5406_, v___y_5330_, v___y_5331_, v___y_5332_, v___y_5333_);
if (lean_ptr_tag(v___x_5407_) == 0)
{
lean_object* v_a_5408_; lean_object* v___x_5409_; uint8_t v___x_5410_; lean_object* v_fst_5412_; lean_object* v_snd_5413_; 
v_a_5408_ = lean_ctor_get(v___x_5407_, 0);
lean_inc(v_a_5408_);
lean_dec_ref_known(v___x_5407_, 1);
v___x_5409_ = lean_array_get_size(v_a_5408_);
v___x_5410_ = lean_nat_dec_eq(v___x_5409_, v___x_5405_);
if (v___x_5410_ == 0)
{
lean_object* v___x_5425_; 
lean_inc_ref(v_code_5353_);
v___x_5425_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go(v_assignment_5327_, v_code_5353_, v___y_5330_, v___y_5331_, v___y_5332_, v___y_5333_);
if (lean_ptr_tag(v___x_5425_) == 0)
{
lean_object* v_a_5426_; lean_object* v___x_5427_; uint8_t v___x_5428_; 
v_a_5426_ = lean_ctor_get(v___x_5425_, 0);
lean_inc(v_a_5426_);
lean_dec_ref_known(v___x_5425_, 1);
v___x_5427_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__0___closed__1, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__0___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__0___closed__1);
v___x_5428_ = lean_nat_dec_lt(v___x_5405_, v___x_5409_);
if (v___x_5428_ == 0)
{
lean_dec(v_a_5408_);
v_fst_5412_ = v_a_5426_;
v_snd_5413_ = v___x_5427_;
goto v___jp_5411_;
}
else
{
lean_object* v___x_5429_; size_t v___x_5430_; size_t v___x_5431_; lean_object* v___x_5432_; 
v___x_5429_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5429_, 0, v_a_5426_);
lean_ctor_set(v___x_5429_, 1, v___x_5427_);
v___x_5430_ = ((size_t)0ULL);
v___x_5431_ = lean_usize_of_nat(v___x_5409_);
v___x_5432_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__4___redArg(v_a_5408_, v___x_5430_, v___x_5431_, v___x_5429_);
lean_dec(v_a_5408_);
if (lean_ptr_tag(v___x_5432_) == 0)
{
lean_object* v_a_5433_; lean_object* v_fst_5434_; lean_object* v_snd_5435_; 
v_a_5433_ = lean_ctor_get(v___x_5432_, 0);
lean_inc(v_a_5433_);
lean_dec_ref_known(v___x_5432_, 1);
v_fst_5434_ = lean_ctor_get(v_a_5433_, 0);
lean_inc(v_fst_5434_);
v_snd_5435_ = lean_ctor_get(v_a_5433_, 1);
lean_inc(v_snd_5435_);
lean_dec(v_a_5433_);
v_fst_5412_ = v_fst_5434_;
v_snd_5413_ = v_snd_5435_;
goto v___jp_5411_;
}
else
{
lean_object* v_a_5436_; lean_object* v___x_5438_; uint8_t v_isShared_5439_; uint8_t v_isSharedCheck_5443_; 
lean_dec_ref(v_as_5329_);
lean_dec(v_i_5328_);
lean_dec(v_discr_5326_);
lean_dec_ref(v_resultType_5324_);
v_a_5436_ = lean_ctor_get(v___x_5432_, 0);
v_isSharedCheck_5443_ = !lean_is_exclusive(v___x_5432_);
if (v_isSharedCheck_5443_ == 0)
{
v___x_5438_ = v___x_5432_;
v_isShared_5439_ = v_isSharedCheck_5443_;
goto v_resetjp_5437_;
}
else
{
lean_inc(v_a_5436_);
lean_dec(v___x_5432_);
v___x_5438_ = lean_box(0);
v_isShared_5439_ = v_isSharedCheck_5443_;
goto v_resetjp_5437_;
}
v_resetjp_5437_:
{
lean_object* v___x_5441_; 
if (v_isShared_5439_ == 0)
{
v___x_5441_ = v___x_5438_;
goto v_reusejp_5440_;
}
else
{
lean_object* v_reuseFailAlloc_5442_; 
v_reuseFailAlloc_5442_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5442_, 0, v_a_5436_);
v___x_5441_ = v_reuseFailAlloc_5442_;
goto v_reusejp_5440_;
}
v_reusejp_5440_:
{
return v___x_5441_;
}
}
}
}
}
else
{
lean_object* v_a_5444_; lean_object* v___x_5446_; uint8_t v_isShared_5447_; uint8_t v_isSharedCheck_5451_; 
lean_dec(v_a_5408_);
lean_dec_ref(v_as_5329_);
lean_dec(v_i_5328_);
lean_dec(v_discr_5326_);
lean_dec_ref(v_resultType_5324_);
v_a_5444_ = lean_ctor_get(v___x_5425_, 0);
v_isSharedCheck_5451_ = !lean_is_exclusive(v___x_5425_);
if (v_isSharedCheck_5451_ == 0)
{
v___x_5446_ = v___x_5425_;
v_isShared_5447_ = v_isSharedCheck_5451_;
goto v_resetjp_5445_;
}
else
{
lean_inc(v_a_5444_);
lean_dec(v___x_5425_);
v___x_5446_ = lean_box(0);
v_isShared_5447_ = v_isSharedCheck_5451_;
goto v_resetjp_5445_;
}
v_resetjp_5445_:
{
lean_object* v___x_5449_; 
if (v_isShared_5447_ == 0)
{
v___x_5449_ = v___x_5446_;
goto v_reusejp_5448_;
}
else
{
lean_object* v_reuseFailAlloc_5450_; 
v_reuseFailAlloc_5450_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5450_, 0, v_a_5444_);
v___x_5449_ = v_reuseFailAlloc_5450_;
goto v_reusejp_5448_;
}
v_reusejp_5448_:
{
return v___x_5449_;
}
}
}
}
else
{
lean_object* v___x_5452_; 
lean_dec(v_a_5408_);
lean_inc_ref(v_code_5353_);
v___x_5452_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go(v_assignment_5327_, v_code_5353_, v___y_5330_, v___y_5331_, v___y_5332_, v___y_5333_);
if (lean_ptr_tag(v___x_5452_) == 0)
{
lean_object* v_a_5453_; lean_object* v___x_5454_; 
v_a_5453_ = lean_ctor_get(v___x_5452_, 0);
lean_inc(v_a_5453_);
lean_dec_ref_known(v___x_5452_, 1);
lean_inc_ref(v_a_5338_);
v___x_5454_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_a_5338_, v_a_5453_);
v_a_5340_ = v___x_5454_;
goto v___jp_5339_;
}
else
{
lean_object* v_a_5455_; lean_object* v___x_5457_; uint8_t v_isShared_5458_; uint8_t v_isSharedCheck_5462_; 
lean_dec_ref(v_as_5329_);
lean_dec(v_i_5328_);
lean_dec(v_discr_5326_);
lean_dec_ref(v_resultType_5324_);
v_a_5455_ = lean_ctor_get(v___x_5452_, 0);
v_isSharedCheck_5462_ = !lean_is_exclusive(v___x_5452_);
if (v_isSharedCheck_5462_ == 0)
{
v___x_5457_ = v___x_5452_;
v_isShared_5458_ = v_isSharedCheck_5462_;
goto v_resetjp_5456_;
}
else
{
lean_inc(v_a_5455_);
lean_dec(v___x_5452_);
v___x_5457_ = lean_box(0);
v_isShared_5458_ = v_isSharedCheck_5462_;
goto v_resetjp_5456_;
}
v_resetjp_5456_:
{
lean_object* v___x_5460_; 
if (v_isShared_5458_ == 0)
{
v___x_5460_ = v___x_5457_;
goto v_reusejp_5459_;
}
else
{
lean_object* v_reuseFailAlloc_5461_; 
v_reuseFailAlloc_5461_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5461_, 0, v_a_5455_);
v___x_5460_ = v_reuseFailAlloc_5461_;
goto v_reusejp_5459_;
}
v_reusejp_5459_:
{
return v___x_5460_;
}
}
}
}
v___jp_5411_:
{
lean_object* v___x_5414_; 
v___x_5414_ = l_Lean_Compiler_LCNF_replaceFVars(v___x_5354_, v_fst_5412_, v_snd_5413_, v___x_5410_, v___y_5330_, v___y_5331_, v___y_5332_, v___y_5333_);
lean_dec_ref(v_snd_5413_);
if (lean_ptr_tag(v___x_5414_) == 0)
{
lean_object* v_a_5415_; lean_object* v___x_5416_; 
v_a_5415_ = lean_ctor_get(v___x_5414_, 0);
lean_inc(v_a_5415_);
lean_dec_ref_known(v___x_5414_, 1);
lean_inc_ref(v_a_5338_);
v___x_5416_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_a_5338_, v_a_5415_);
v_a_5340_ = v___x_5416_;
goto v___jp_5339_;
}
else
{
lean_object* v_a_5417_; lean_object* v___x_5419_; uint8_t v_isShared_5420_; uint8_t v_isSharedCheck_5424_; 
lean_dec_ref(v_as_5329_);
lean_dec(v_i_5328_);
lean_dec(v_discr_5326_);
lean_dec_ref(v_resultType_5324_);
v_a_5417_ = lean_ctor_get(v___x_5414_, 0);
v_isSharedCheck_5424_ = !lean_is_exclusive(v___x_5414_);
if (v_isSharedCheck_5424_ == 0)
{
v___x_5419_ = v___x_5414_;
v_isShared_5420_ = v_isSharedCheck_5424_;
goto v_resetjp_5418_;
}
else
{
lean_inc(v_a_5417_);
lean_dec(v___x_5414_);
v___x_5419_ = lean_box(0);
v_isShared_5420_ = v_isSharedCheck_5424_;
goto v_resetjp_5418_;
}
v_resetjp_5418_:
{
lean_object* v___x_5422_; 
if (v_isShared_5420_ == 0)
{
v___x_5422_ = v___x_5419_;
goto v_reusejp_5421_;
}
else
{
lean_object* v_reuseFailAlloc_5423_; 
v_reuseFailAlloc_5423_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5423_, 0, v_a_5417_);
v___x_5422_ = v_reuseFailAlloc_5423_;
goto v_reusejp_5421_;
}
v_reusejp_5421_:
{
return v___x_5422_;
}
}
}
}
}
else
{
lean_object* v_a_5463_; lean_object* v___x_5465_; uint8_t v_isShared_5466_; uint8_t v_isSharedCheck_5470_; 
lean_dec_ref(v_as_5329_);
lean_dec(v_i_5328_);
lean_dec(v_discr_5326_);
lean_dec_ref(v_resultType_5324_);
v_a_5463_ = lean_ctor_get(v___x_5407_, 0);
v_isSharedCheck_5470_ = !lean_is_exclusive(v___x_5407_);
if (v_isSharedCheck_5470_ == 0)
{
v___x_5465_ = v___x_5407_;
v_isShared_5466_ = v_isSharedCheck_5470_;
goto v_resetjp_5464_;
}
else
{
lean_inc(v_a_5463_);
lean_dec(v___x_5407_);
v___x_5465_ = lean_box(0);
v_isShared_5466_ = v_isSharedCheck_5470_;
goto v_resetjp_5464_;
}
v_resetjp_5464_:
{
lean_object* v___x_5468_; 
if (v_isShared_5466_ == 0)
{
v___x_5468_ = v___x_5465_;
goto v_reusejp_5467_;
}
else
{
lean_object* v_reuseFailAlloc_5469_; 
v_reuseFailAlloc_5469_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5469_, 0, v_a_5463_);
v___x_5468_ = v_reuseFailAlloc_5469_;
goto v_reusejp_5467_;
}
v_reusejp_5467_:
{
return v___x_5468_;
}
}
}
}
v___jp_5355_:
{
lean_object* v___x_5358_; 
v___x_5358_ = l_Lean_Compiler_LCNF_eraseCode___redArg(v___x_5354_, v___y_5357_, v___y_5356_);
lean_dec_ref(v___y_5357_);
if (lean_ptr_tag(v___x_5358_) == 0)
{
lean_object* v___x_5359_; lean_object* v___x_5360_; 
lean_dec_ref_known(v___x_5358_, 1);
lean_inc_ref(v_resultType_5324_);
v___x_5359_ = lean_alloc_ctor(6, 1, 0);
lean_ctor_set(v___x_5359_, 0, v_resultType_5324_);
lean_inc_ref(v_a_5338_);
v___x_5360_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_a_5338_, v___x_5359_);
v_a_5340_ = v___x_5360_;
goto v___jp_5339_;
}
else
{
lean_object* v_a_5361_; lean_object* v___x_5363_; uint8_t v_isShared_5364_; uint8_t v_isSharedCheck_5368_; 
lean_dec_ref(v_as_5329_);
lean_dec(v_i_5328_);
lean_dec(v_discr_5326_);
lean_dec_ref(v_resultType_5324_);
v_a_5361_ = lean_ctor_get(v___x_5358_, 0);
v_isSharedCheck_5368_ = !lean_is_exclusive(v___x_5358_);
if (v_isSharedCheck_5368_ == 0)
{
v___x_5363_ = v___x_5358_;
v_isShared_5364_ = v_isSharedCheck_5368_;
goto v_resetjp_5362_;
}
else
{
lean_inc(v_a_5361_);
lean_dec(v___x_5358_);
v___x_5363_ = lean_box(0);
v_isShared_5364_ = v_isSharedCheck_5368_;
goto v_resetjp_5362_;
}
v_resetjp_5362_:
{
lean_object* v___x_5366_; 
if (v_isShared_5364_ == 0)
{
v___x_5366_ = v___x_5363_;
goto v_reusejp_5365_;
}
else
{
lean_object* v_reuseFailAlloc_5367_; 
v_reuseFailAlloc_5367_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5367_, 0, v_a_5361_);
v___x_5366_ = v_reuseFailAlloc_5367_;
goto v_reusejp_5365_;
}
v_reusejp_5365_:
{
return v___x_5366_;
}
}
}
}
}
else
{
lean_object* v_code_5471_; lean_object* v___x_5472_; 
v_code_5471_ = lean_ctor_get(v_a_5338_, 0);
lean_inc_ref(v_code_5471_);
v___x_5472_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go(v_assignment_5327_, v_code_5471_, v___y_5330_, v___y_5331_, v___y_5332_, v___y_5333_);
if (lean_ptr_tag(v___x_5472_) == 0)
{
lean_object* v_a_5473_; lean_object* v___x_5474_; 
v_a_5473_ = lean_ctor_get(v___x_5472_, 0);
lean_inc(v_a_5473_);
lean_dec_ref_known(v___x_5472_, 1);
lean_inc_ref(v_a_5338_);
v___x_5474_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_a_5338_, v_a_5473_);
v_a_5340_ = v___x_5474_;
goto v___jp_5339_;
}
else
{
lean_object* v_a_5475_; lean_object* v___x_5477_; uint8_t v_isShared_5478_; uint8_t v_isSharedCheck_5482_; 
lean_dec_ref(v_as_5329_);
lean_dec(v_i_5328_);
lean_dec(v_discr_5326_);
lean_dec_ref(v_resultType_5324_);
v_a_5475_ = lean_ctor_get(v___x_5472_, 0);
v_isSharedCheck_5482_ = !lean_is_exclusive(v___x_5472_);
if (v_isSharedCheck_5482_ == 0)
{
v___x_5477_ = v___x_5472_;
v_isShared_5478_ = v_isSharedCheck_5482_;
goto v_resetjp_5476_;
}
else
{
lean_inc(v_a_5475_);
lean_dec(v___x_5472_);
v___x_5477_ = lean_box(0);
v_isShared_5478_ = v_isSharedCheck_5482_;
goto v_resetjp_5476_;
}
v_resetjp_5476_:
{
lean_object* v___x_5480_; 
if (v_isShared_5478_ == 0)
{
v___x_5480_ = v___x_5477_;
goto v_reusejp_5479_;
}
else
{
lean_object* v_reuseFailAlloc_5481_; 
v_reuseFailAlloc_5481_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5481_, 0, v_a_5475_);
v___x_5480_ = v_reuseFailAlloc_5481_;
goto v_reusejp_5479_;
}
v_reusejp_5479_:
{
return v___x_5480_;
}
}
}
}
v___jp_5339_:
{
size_t v___x_5341_; size_t v___x_5342_; uint8_t v___x_5343_; 
v___x_5341_ = lean_ptr_addr(v_a_5338_);
v___x_5342_ = lean_ptr_addr(v_a_5340_);
v___x_5343_ = lean_usize_dec_eq(v___x_5341_, v___x_5342_);
if (v___x_5343_ == 0)
{
lean_object* v___x_5344_; lean_object* v___x_5345_; lean_object* v___x_5346_; 
v___x_5344_ = lean_unsigned_to_nat(1u);
v___x_5345_ = lean_nat_add(v_i_5328_, v___x_5344_);
v___x_5346_ = lean_array_fset(v_as_5329_, v_i_5328_, v_a_5340_);
lean_dec(v_i_5328_);
v_i_5328_ = v___x_5345_;
v_as_5329_ = v___x_5346_;
goto _start;
}
else
{
lean_object* v___x_5348_; lean_object* v___x_5349_; 
lean_dec_ref(v_a_5340_);
v___x_5348_ = lean_unsigned_to_nat(1u);
v___x_5349_ = lean_nat_add(v_i_5328_, v___x_5348_);
lean_dec(v_i_5328_);
v_i_5328_ = v___x_5349_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go(lean_object* v_assignment_5483_, lean_object* v_code_5484_, lean_object* v_a_5485_, lean_object* v_a_5486_, lean_object* v_a_5487_, lean_object* v_a_5488_){
_start:
{
lean_object* v_decl_5491_; lean_object* v_k_5492_; lean_object* v___y_5493_; lean_object* v___y_5494_; lean_object* v___y_5495_; lean_object* v___y_5496_; 
switch(lean_ptr_tag(v_code_5484_))
{
case 0:
{
lean_object* v_decl_5604_; lean_object* v_k_5605_; lean_object* v___x_5606_; 
v_decl_5604_ = lean_ctor_get(v_code_5484_, 0);
v_k_5605_ = lean_ctor_get(v_code_5484_, 1);
lean_inc_ref(v_k_5605_);
v___x_5606_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go(v_assignment_5483_, v_k_5605_, v_a_5485_, v_a_5486_, v_a_5487_, v_a_5488_);
if (lean_ptr_tag(v___x_5606_) == 0)
{
lean_object* v_a_5607_; lean_object* v___x_5609_; uint8_t v_isShared_5610_; uint8_t v_isSharedCheck_5644_; 
v_a_5607_ = lean_ctor_get(v___x_5606_, 0);
v_isSharedCheck_5644_ = !lean_is_exclusive(v___x_5606_);
if (v_isSharedCheck_5644_ == 0)
{
v___x_5609_ = v___x_5606_;
v_isShared_5610_ = v_isSharedCheck_5644_;
goto v_resetjp_5608_;
}
else
{
lean_inc(v_a_5607_);
lean_dec(v___x_5606_);
v___x_5609_ = lean_box(0);
v_isShared_5610_ = v_isSharedCheck_5644_;
goto v_resetjp_5608_;
}
v_resetjp_5608_:
{
size_t v___x_5611_; size_t v___x_5612_; uint8_t v___x_5613_; 
v___x_5611_ = lean_ptr_addr(v_k_5605_);
v___x_5612_ = lean_ptr_addr(v_a_5607_);
v___x_5613_ = lean_usize_dec_eq(v___x_5611_, v___x_5612_);
if (v___x_5613_ == 0)
{
lean_object* v___x_5615_; uint8_t v_isShared_5616_; uint8_t v_isSharedCheck_5623_; 
lean_inc_ref(v_decl_5604_);
v_isSharedCheck_5623_ = !lean_is_exclusive(v_code_5484_);
if (v_isSharedCheck_5623_ == 0)
{
lean_object* v_unused_5624_; lean_object* v_unused_5625_; 
v_unused_5624_ = lean_ctor_get(v_code_5484_, 1);
lean_dec(v_unused_5624_);
v_unused_5625_ = lean_ctor_get(v_code_5484_, 0);
lean_dec(v_unused_5625_);
v___x_5615_ = v_code_5484_;
v_isShared_5616_ = v_isSharedCheck_5623_;
goto v_resetjp_5614_;
}
else
{
lean_dec(v_code_5484_);
v___x_5615_ = lean_box(0);
v_isShared_5616_ = v_isSharedCheck_5623_;
goto v_resetjp_5614_;
}
v_resetjp_5614_:
{
lean_object* v___x_5618_; 
if (v_isShared_5616_ == 0)
{
lean_ctor_set(v___x_5615_, 1, v_a_5607_);
v___x_5618_ = v___x_5615_;
goto v_reusejp_5617_;
}
else
{
lean_object* v_reuseFailAlloc_5622_; 
v_reuseFailAlloc_5622_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5622_, 0, v_decl_5604_);
lean_ctor_set(v_reuseFailAlloc_5622_, 1, v_a_5607_);
v___x_5618_ = v_reuseFailAlloc_5622_;
goto v_reusejp_5617_;
}
v_reusejp_5617_:
{
lean_object* v___x_5620_; 
if (v_isShared_5610_ == 0)
{
lean_ctor_set(v___x_5609_, 0, v___x_5618_);
v___x_5620_ = v___x_5609_;
goto v_reusejp_5619_;
}
else
{
lean_object* v_reuseFailAlloc_5621_; 
v_reuseFailAlloc_5621_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5621_, 0, v___x_5618_);
v___x_5620_ = v_reuseFailAlloc_5621_;
goto v_reusejp_5619_;
}
v_reusejp_5619_:
{
return v___x_5620_;
}
}
}
}
else
{
size_t v___x_5626_; size_t v___x_5627_; uint8_t v___x_5628_; 
v___x_5626_ = lean_ptr_addr(v_decl_5604_);
v___x_5627_ = lean_ptr_addr(v_decl_5604_);
v___x_5628_ = lean_usize_dec_eq(v___x_5626_, v___x_5627_);
if (v___x_5628_ == 0)
{
lean_object* v___x_5630_; uint8_t v_isShared_5631_; uint8_t v_isSharedCheck_5638_; 
lean_inc_ref(v_decl_5604_);
v_isSharedCheck_5638_ = !lean_is_exclusive(v_code_5484_);
if (v_isSharedCheck_5638_ == 0)
{
lean_object* v_unused_5639_; lean_object* v_unused_5640_; 
v_unused_5639_ = lean_ctor_get(v_code_5484_, 1);
lean_dec(v_unused_5639_);
v_unused_5640_ = lean_ctor_get(v_code_5484_, 0);
lean_dec(v_unused_5640_);
v___x_5630_ = v_code_5484_;
v_isShared_5631_ = v_isSharedCheck_5638_;
goto v_resetjp_5629_;
}
else
{
lean_dec(v_code_5484_);
v___x_5630_ = lean_box(0);
v_isShared_5631_ = v_isSharedCheck_5638_;
goto v_resetjp_5629_;
}
v_resetjp_5629_:
{
lean_object* v___x_5633_; 
if (v_isShared_5631_ == 0)
{
lean_ctor_set(v___x_5630_, 1, v_a_5607_);
v___x_5633_ = v___x_5630_;
goto v_reusejp_5632_;
}
else
{
lean_object* v_reuseFailAlloc_5637_; 
v_reuseFailAlloc_5637_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5637_, 0, v_decl_5604_);
lean_ctor_set(v_reuseFailAlloc_5637_, 1, v_a_5607_);
v___x_5633_ = v_reuseFailAlloc_5637_;
goto v_reusejp_5632_;
}
v_reusejp_5632_:
{
lean_object* v___x_5635_; 
if (v_isShared_5610_ == 0)
{
lean_ctor_set(v___x_5609_, 0, v___x_5633_);
v___x_5635_ = v___x_5609_;
goto v_reusejp_5634_;
}
else
{
lean_object* v_reuseFailAlloc_5636_; 
v_reuseFailAlloc_5636_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5636_, 0, v___x_5633_);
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
else
{
lean_object* v___x_5642_; 
lean_dec(v_a_5607_);
if (v_isShared_5610_ == 0)
{
lean_ctor_set(v___x_5609_, 0, v_code_5484_);
v___x_5642_ = v___x_5609_;
goto v_reusejp_5641_;
}
else
{
lean_object* v_reuseFailAlloc_5643_; 
v_reuseFailAlloc_5643_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5643_, 0, v_code_5484_);
v___x_5642_ = v_reuseFailAlloc_5643_;
goto v_reusejp_5641_;
}
v_reusejp_5641_:
{
return v___x_5642_;
}
}
}
}
}
else
{
lean_dec_ref_known(v_code_5484_, 2);
return v___x_5606_;
}
}
case 1:
{
lean_object* v_decl_5645_; lean_object* v_k_5646_; 
v_decl_5645_ = lean_ctor_get(v_code_5484_, 0);
v_k_5646_ = lean_ctor_get(v_code_5484_, 1);
lean_inc_ref(v_k_5646_);
lean_inc_ref(v_decl_5645_);
v_decl_5491_ = v_decl_5645_;
v_k_5492_ = v_k_5646_;
v___y_5493_ = v_a_5485_;
v___y_5494_ = v_a_5486_;
v___y_5495_ = v_a_5487_;
v___y_5496_ = v_a_5488_;
goto v___jp_5490_;
}
case 2:
{
lean_object* v_decl_5647_; lean_object* v_k_5648_; 
v_decl_5647_ = lean_ctor_get(v_code_5484_, 0);
v_k_5648_ = lean_ctor_get(v_code_5484_, 1);
lean_inc_ref(v_k_5648_);
lean_inc_ref(v_decl_5647_);
v_decl_5491_ = v_decl_5647_;
v_k_5492_ = v_k_5648_;
v___y_5493_ = v_a_5485_;
v___y_5494_ = v_a_5486_;
v___y_5495_ = v_a_5487_;
v___y_5496_ = v_a_5488_;
goto v___jp_5490_;
}
case 4:
{
lean_object* v_cases_5649_; lean_object* v_typeName_5650_; lean_object* v_resultType_5651_; lean_object* v_discr_5652_; lean_object* v_alts_5653_; lean_object* v___x_5655_; uint8_t v_isShared_5656_; uint8_t v_isSharedCheck_5694_; 
v_cases_5649_ = lean_ctor_get(v_code_5484_, 0);
lean_inc_ref(v_cases_5649_);
v_typeName_5650_ = lean_ctor_get(v_cases_5649_, 0);
v_resultType_5651_ = lean_ctor_get(v_cases_5649_, 1);
v_discr_5652_ = lean_ctor_get(v_cases_5649_, 2);
v_alts_5653_ = lean_ctor_get(v_cases_5649_, 3);
v_isSharedCheck_5694_ = !lean_is_exclusive(v_cases_5649_);
if (v_isSharedCheck_5694_ == 0)
{
v___x_5655_ = v_cases_5649_;
v_isShared_5656_ = v_isSharedCheck_5694_;
goto v_resetjp_5654_;
}
else
{
lean_inc(v_alts_5653_);
lean_inc(v_discr_5652_);
lean_inc(v_resultType_5651_);
lean_inc(v_typeName_5650_);
lean_dec(v_cases_5649_);
v___x_5655_ = lean_box(0);
v_isShared_5656_ = v_isSharedCheck_5694_;
goto v_resetjp_5654_;
}
v_resetjp_5654_:
{
lean_object* v___x_5657_; lean_object* v_discrVal_5658_; lean_object* v___x_5659_; lean_object* v___x_5660_; 
v___x_5657_ = lean_box(0);
v_discrVal_5658_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0___redArg(v_assignment_5483_, v_discr_5652_, v___x_5657_);
v___x_5659_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_alts_5653_);
lean_inc(v_discr_5652_);
lean_inc_ref(v_resultType_5651_);
v___x_5660_ = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__5(v_resultType_5651_, v_discrVal_5658_, v_discr_5652_, v_assignment_5483_, v___x_5659_, v_alts_5653_, v_a_5485_, v_a_5486_, v_a_5487_, v_a_5488_);
lean_dec(v_discrVal_5658_);
if (lean_ptr_tag(v___x_5660_) == 0)
{
lean_object* v_a_5661_; lean_object* v___x_5663_; uint8_t v_isShared_5664_; uint8_t v_isSharedCheck_5685_; 
v_a_5661_ = lean_ctor_get(v___x_5660_, 0);
v_isSharedCheck_5685_ = !lean_is_exclusive(v___x_5660_);
if (v_isSharedCheck_5685_ == 0)
{
v___x_5663_ = v___x_5660_;
v_isShared_5664_ = v_isSharedCheck_5685_;
goto v_resetjp_5662_;
}
else
{
lean_inc(v_a_5661_);
lean_dec(v___x_5660_);
v___x_5663_ = lean_box(0);
v_isShared_5664_ = v_isSharedCheck_5685_;
goto v_resetjp_5662_;
}
v_resetjp_5662_:
{
size_t v___x_5665_; size_t v___x_5666_; uint8_t v___x_5667_; 
v___x_5665_ = lean_ptr_addr(v_alts_5653_);
lean_dec_ref(v_alts_5653_);
v___x_5666_ = lean_ptr_addr(v_a_5661_);
v___x_5667_ = lean_usize_dec_eq(v___x_5665_, v___x_5666_);
if (v___x_5667_ == 0)
{
lean_object* v___x_5669_; uint8_t v_isShared_5670_; uint8_t v_isSharedCheck_5680_; 
v_isSharedCheck_5680_ = !lean_is_exclusive(v_code_5484_);
if (v_isSharedCheck_5680_ == 0)
{
lean_object* v_unused_5681_; 
v_unused_5681_ = lean_ctor_get(v_code_5484_, 0);
lean_dec(v_unused_5681_);
v___x_5669_ = v_code_5484_;
v_isShared_5670_ = v_isSharedCheck_5680_;
goto v_resetjp_5668_;
}
else
{
lean_dec(v_code_5484_);
v___x_5669_ = lean_box(0);
v_isShared_5670_ = v_isSharedCheck_5680_;
goto v_resetjp_5668_;
}
v_resetjp_5668_:
{
lean_object* v___x_5672_; 
if (v_isShared_5656_ == 0)
{
lean_ctor_set(v___x_5655_, 3, v_a_5661_);
v___x_5672_ = v___x_5655_;
goto v_reusejp_5671_;
}
else
{
lean_object* v_reuseFailAlloc_5679_; 
v_reuseFailAlloc_5679_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_5679_, 0, v_typeName_5650_);
lean_ctor_set(v_reuseFailAlloc_5679_, 1, v_resultType_5651_);
lean_ctor_set(v_reuseFailAlloc_5679_, 2, v_discr_5652_);
lean_ctor_set(v_reuseFailAlloc_5679_, 3, v_a_5661_);
v___x_5672_ = v_reuseFailAlloc_5679_;
goto v_reusejp_5671_;
}
v_reusejp_5671_:
{
lean_object* v___x_5674_; 
if (v_isShared_5670_ == 0)
{
lean_ctor_set(v___x_5669_, 0, v___x_5672_);
v___x_5674_ = v___x_5669_;
goto v_reusejp_5673_;
}
else
{
lean_object* v_reuseFailAlloc_5678_; 
v_reuseFailAlloc_5678_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5678_, 0, v___x_5672_);
v___x_5674_ = v_reuseFailAlloc_5678_;
goto v_reusejp_5673_;
}
v_reusejp_5673_:
{
lean_object* v___x_5676_; 
if (v_isShared_5664_ == 0)
{
lean_ctor_set(v___x_5663_, 0, v___x_5674_);
v___x_5676_ = v___x_5663_;
goto v_reusejp_5675_;
}
else
{
lean_object* v_reuseFailAlloc_5677_; 
v_reuseFailAlloc_5677_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5677_, 0, v___x_5674_);
v___x_5676_ = v_reuseFailAlloc_5677_;
goto v_reusejp_5675_;
}
v_reusejp_5675_:
{
return v___x_5676_;
}
}
}
}
}
else
{
lean_object* v___x_5683_; 
lean_dec(v_a_5661_);
lean_del_object(v___x_5655_);
lean_dec(v_discr_5652_);
lean_dec_ref(v_resultType_5651_);
lean_dec(v_typeName_5650_);
if (v_isShared_5664_ == 0)
{
lean_ctor_set(v___x_5663_, 0, v_code_5484_);
v___x_5683_ = v___x_5663_;
goto v_reusejp_5682_;
}
else
{
lean_object* v_reuseFailAlloc_5684_; 
v_reuseFailAlloc_5684_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5684_, 0, v_code_5484_);
v___x_5683_ = v_reuseFailAlloc_5684_;
goto v_reusejp_5682_;
}
v_reusejp_5682_:
{
return v___x_5683_;
}
}
}
}
else
{
lean_object* v_a_5686_; lean_object* v___x_5688_; uint8_t v_isShared_5689_; uint8_t v_isSharedCheck_5693_; 
lean_del_object(v___x_5655_);
lean_dec_ref(v_alts_5653_);
lean_dec(v_discr_5652_);
lean_dec_ref(v_resultType_5651_);
lean_dec(v_typeName_5650_);
lean_dec_ref_known(v_code_5484_, 1);
v_a_5686_ = lean_ctor_get(v___x_5660_, 0);
v_isSharedCheck_5693_ = !lean_is_exclusive(v___x_5660_);
if (v_isSharedCheck_5693_ == 0)
{
v___x_5688_ = v___x_5660_;
v_isShared_5689_ = v_isSharedCheck_5693_;
goto v_resetjp_5687_;
}
else
{
lean_inc(v_a_5686_);
lean_dec(v___x_5660_);
v___x_5688_ = lean_box(0);
v_isShared_5689_ = v_isSharedCheck_5693_;
goto v_resetjp_5687_;
}
v_resetjp_5687_:
{
lean_object* v___x_5691_; 
if (v_isShared_5689_ == 0)
{
v___x_5691_ = v___x_5688_;
goto v_reusejp_5690_;
}
else
{
lean_object* v_reuseFailAlloc_5692_; 
v_reuseFailAlloc_5692_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5692_, 0, v_a_5686_);
v___x_5691_ = v_reuseFailAlloc_5692_;
goto v_reusejp_5690_;
}
v_reusejp_5690_:
{
return v___x_5691_;
}
}
}
}
}
default: 
{
lean_object* v___x_5695_; 
v___x_5695_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5695_, 0, v_code_5484_);
return v___x_5695_;
}
}
v___jp_5490_:
{
lean_object* v_params_5497_; lean_object* v_type_5498_; lean_object* v_value_5499_; uint8_t v___x_5500_; lean_object* v___x_5501_; 
v_params_5497_ = lean_ctor_get(v_decl_5491_, 2);
lean_inc_ref(v_params_5497_);
v_type_5498_ = lean_ctor_get(v_decl_5491_, 3);
lean_inc_ref(v_type_5498_);
v_value_5499_ = lean_ctor_get(v_decl_5491_, 4);
v___x_5500_ = 0;
lean_inc_ref(v_value_5499_);
v___x_5501_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go(v_assignment_5483_, v_value_5499_, v___y_5493_, v___y_5494_, v___y_5495_, v___y_5496_);
if (lean_ptr_tag(v___x_5501_) == 0)
{
lean_object* v_a_5502_; lean_object* v___x_5503_; 
v_a_5502_ = lean_ctor_get(v___x_5501_, 0);
lean_inc(v_a_5502_);
lean_dec_ref_known(v___x_5501_, 1);
v___x_5503_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v___x_5500_, v_decl_5491_, v_type_5498_, v_params_5497_, v_a_5502_, v___y_5494_);
if (lean_ptr_tag(v___x_5503_) == 0)
{
lean_object* v_a_5504_; lean_object* v___x_5505_; 
v_a_5504_ = lean_ctor_get(v___x_5503_, 0);
lean_inc(v_a_5504_);
lean_dec_ref_known(v___x_5503_, 1);
v___x_5505_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go(v_assignment_5483_, v_k_5492_, v___y_5493_, v___y_5494_, v___y_5495_, v___y_5496_);
if (lean_ptr_tag(v___x_5505_) == 0)
{
switch(lean_ptr_tag(v_code_5484_))
{
case 1:
{
lean_object* v_a_5506_; lean_object* v___x_5508_; uint8_t v_isShared_5509_; uint8_t v_isSharedCheck_5545_; 
v_a_5506_ = lean_ctor_get(v___x_5505_, 0);
v_isSharedCheck_5545_ = !lean_is_exclusive(v___x_5505_);
if (v_isSharedCheck_5545_ == 0)
{
v___x_5508_ = v___x_5505_;
v_isShared_5509_ = v_isSharedCheck_5545_;
goto v_resetjp_5507_;
}
else
{
lean_inc(v_a_5506_);
lean_dec(v___x_5505_);
v___x_5508_ = lean_box(0);
v_isShared_5509_ = v_isSharedCheck_5545_;
goto v_resetjp_5507_;
}
v_resetjp_5507_:
{
lean_object* v_decl_5510_; lean_object* v_k_5511_; size_t v___x_5512_; size_t v___x_5513_; uint8_t v___x_5514_; 
v_decl_5510_ = lean_ctor_get(v_code_5484_, 0);
v_k_5511_ = lean_ctor_get(v_code_5484_, 1);
v___x_5512_ = lean_ptr_addr(v_k_5511_);
v___x_5513_ = lean_ptr_addr(v_a_5506_);
v___x_5514_ = lean_usize_dec_eq(v___x_5512_, v___x_5513_);
if (v___x_5514_ == 0)
{
lean_object* v___x_5516_; uint8_t v_isShared_5517_; uint8_t v_isSharedCheck_5524_; 
v_isSharedCheck_5524_ = !lean_is_exclusive(v_code_5484_);
if (v_isSharedCheck_5524_ == 0)
{
lean_object* v_unused_5525_; lean_object* v_unused_5526_; 
v_unused_5525_ = lean_ctor_get(v_code_5484_, 1);
lean_dec(v_unused_5525_);
v_unused_5526_ = lean_ctor_get(v_code_5484_, 0);
lean_dec(v_unused_5526_);
v___x_5516_ = v_code_5484_;
v_isShared_5517_ = v_isSharedCheck_5524_;
goto v_resetjp_5515_;
}
else
{
lean_dec(v_code_5484_);
v___x_5516_ = lean_box(0);
v_isShared_5517_ = v_isSharedCheck_5524_;
goto v_resetjp_5515_;
}
v_resetjp_5515_:
{
lean_object* v___x_5519_; 
if (v_isShared_5517_ == 0)
{
lean_ctor_set(v___x_5516_, 1, v_a_5506_);
lean_ctor_set(v___x_5516_, 0, v_a_5504_);
v___x_5519_ = v___x_5516_;
goto v_reusejp_5518_;
}
else
{
lean_object* v_reuseFailAlloc_5523_; 
v_reuseFailAlloc_5523_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5523_, 0, v_a_5504_);
lean_ctor_set(v_reuseFailAlloc_5523_, 1, v_a_5506_);
v___x_5519_ = v_reuseFailAlloc_5523_;
goto v_reusejp_5518_;
}
v_reusejp_5518_:
{
lean_object* v___x_5521_; 
if (v_isShared_5509_ == 0)
{
lean_ctor_set(v___x_5508_, 0, v___x_5519_);
v___x_5521_ = v___x_5508_;
goto v_reusejp_5520_;
}
else
{
lean_object* v_reuseFailAlloc_5522_; 
v_reuseFailAlloc_5522_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5522_, 0, v___x_5519_);
v___x_5521_ = v_reuseFailAlloc_5522_;
goto v_reusejp_5520_;
}
v_reusejp_5520_:
{
return v___x_5521_;
}
}
}
}
else
{
size_t v___x_5527_; size_t v___x_5528_; uint8_t v___x_5529_; 
v___x_5527_ = lean_ptr_addr(v_decl_5510_);
v___x_5528_ = lean_ptr_addr(v_a_5504_);
v___x_5529_ = lean_usize_dec_eq(v___x_5527_, v___x_5528_);
if (v___x_5529_ == 0)
{
lean_object* v___x_5531_; uint8_t v_isShared_5532_; uint8_t v_isSharedCheck_5539_; 
v_isSharedCheck_5539_ = !lean_is_exclusive(v_code_5484_);
if (v_isSharedCheck_5539_ == 0)
{
lean_object* v_unused_5540_; lean_object* v_unused_5541_; 
v_unused_5540_ = lean_ctor_get(v_code_5484_, 1);
lean_dec(v_unused_5540_);
v_unused_5541_ = lean_ctor_get(v_code_5484_, 0);
lean_dec(v_unused_5541_);
v___x_5531_ = v_code_5484_;
v_isShared_5532_ = v_isSharedCheck_5539_;
goto v_resetjp_5530_;
}
else
{
lean_dec(v_code_5484_);
v___x_5531_ = lean_box(0);
v_isShared_5532_ = v_isSharedCheck_5539_;
goto v_resetjp_5530_;
}
v_resetjp_5530_:
{
lean_object* v___x_5534_; 
if (v_isShared_5532_ == 0)
{
lean_ctor_set(v___x_5531_, 1, v_a_5506_);
lean_ctor_set(v___x_5531_, 0, v_a_5504_);
v___x_5534_ = v___x_5531_;
goto v_reusejp_5533_;
}
else
{
lean_object* v_reuseFailAlloc_5538_; 
v_reuseFailAlloc_5538_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5538_, 0, v_a_5504_);
lean_ctor_set(v_reuseFailAlloc_5538_, 1, v_a_5506_);
v___x_5534_ = v_reuseFailAlloc_5538_;
goto v_reusejp_5533_;
}
v_reusejp_5533_:
{
lean_object* v___x_5536_; 
if (v_isShared_5509_ == 0)
{
lean_ctor_set(v___x_5508_, 0, v___x_5534_);
v___x_5536_ = v___x_5508_;
goto v_reusejp_5535_;
}
else
{
lean_object* v_reuseFailAlloc_5537_; 
v_reuseFailAlloc_5537_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5537_, 0, v___x_5534_);
v___x_5536_ = v_reuseFailAlloc_5537_;
goto v_reusejp_5535_;
}
v_reusejp_5535_:
{
return v___x_5536_;
}
}
}
}
else
{
lean_object* v___x_5543_; 
lean_dec(v_a_5506_);
lean_dec(v_a_5504_);
if (v_isShared_5509_ == 0)
{
lean_ctor_set(v___x_5508_, 0, v_code_5484_);
v___x_5543_ = v___x_5508_;
goto v_reusejp_5542_;
}
else
{
lean_object* v_reuseFailAlloc_5544_; 
v_reuseFailAlloc_5544_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5544_, 0, v_code_5484_);
v___x_5543_ = v_reuseFailAlloc_5544_;
goto v_reusejp_5542_;
}
v_reusejp_5542_:
{
return v___x_5543_;
}
}
}
}
}
case 2:
{
lean_object* v_a_5546_; lean_object* v___x_5548_; uint8_t v_isShared_5549_; uint8_t v_isSharedCheck_5585_; 
v_a_5546_ = lean_ctor_get(v___x_5505_, 0);
v_isSharedCheck_5585_ = !lean_is_exclusive(v___x_5505_);
if (v_isSharedCheck_5585_ == 0)
{
v___x_5548_ = v___x_5505_;
v_isShared_5549_ = v_isSharedCheck_5585_;
goto v_resetjp_5547_;
}
else
{
lean_inc(v_a_5546_);
lean_dec(v___x_5505_);
v___x_5548_ = lean_box(0);
v_isShared_5549_ = v_isSharedCheck_5585_;
goto v_resetjp_5547_;
}
v_resetjp_5547_:
{
lean_object* v_decl_5550_; lean_object* v_k_5551_; size_t v___x_5552_; size_t v___x_5553_; uint8_t v___x_5554_; 
v_decl_5550_ = lean_ctor_get(v_code_5484_, 0);
v_k_5551_ = lean_ctor_get(v_code_5484_, 1);
v___x_5552_ = lean_ptr_addr(v_k_5551_);
v___x_5553_ = lean_ptr_addr(v_a_5546_);
v___x_5554_ = lean_usize_dec_eq(v___x_5552_, v___x_5553_);
if (v___x_5554_ == 0)
{
lean_object* v___x_5556_; uint8_t v_isShared_5557_; uint8_t v_isSharedCheck_5564_; 
v_isSharedCheck_5564_ = !lean_is_exclusive(v_code_5484_);
if (v_isSharedCheck_5564_ == 0)
{
lean_object* v_unused_5565_; lean_object* v_unused_5566_; 
v_unused_5565_ = lean_ctor_get(v_code_5484_, 1);
lean_dec(v_unused_5565_);
v_unused_5566_ = lean_ctor_get(v_code_5484_, 0);
lean_dec(v_unused_5566_);
v___x_5556_ = v_code_5484_;
v_isShared_5557_ = v_isSharedCheck_5564_;
goto v_resetjp_5555_;
}
else
{
lean_dec(v_code_5484_);
v___x_5556_ = lean_box(0);
v_isShared_5557_ = v_isSharedCheck_5564_;
goto v_resetjp_5555_;
}
v_resetjp_5555_:
{
lean_object* v___x_5559_; 
if (v_isShared_5557_ == 0)
{
lean_ctor_set(v___x_5556_, 1, v_a_5546_);
lean_ctor_set(v___x_5556_, 0, v_a_5504_);
v___x_5559_ = v___x_5556_;
goto v_reusejp_5558_;
}
else
{
lean_object* v_reuseFailAlloc_5563_; 
v_reuseFailAlloc_5563_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5563_, 0, v_a_5504_);
lean_ctor_set(v_reuseFailAlloc_5563_, 1, v_a_5546_);
v___x_5559_ = v_reuseFailAlloc_5563_;
goto v_reusejp_5558_;
}
v_reusejp_5558_:
{
lean_object* v___x_5561_; 
if (v_isShared_5549_ == 0)
{
lean_ctor_set(v___x_5548_, 0, v___x_5559_);
v___x_5561_ = v___x_5548_;
goto v_reusejp_5560_;
}
else
{
lean_object* v_reuseFailAlloc_5562_; 
v_reuseFailAlloc_5562_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5562_, 0, v___x_5559_);
v___x_5561_ = v_reuseFailAlloc_5562_;
goto v_reusejp_5560_;
}
v_reusejp_5560_:
{
return v___x_5561_;
}
}
}
}
else
{
size_t v___x_5567_; size_t v___x_5568_; uint8_t v___x_5569_; 
v___x_5567_ = lean_ptr_addr(v_decl_5550_);
v___x_5568_ = lean_ptr_addr(v_a_5504_);
v___x_5569_ = lean_usize_dec_eq(v___x_5567_, v___x_5568_);
if (v___x_5569_ == 0)
{
lean_object* v___x_5571_; uint8_t v_isShared_5572_; uint8_t v_isSharedCheck_5579_; 
v_isSharedCheck_5579_ = !lean_is_exclusive(v_code_5484_);
if (v_isSharedCheck_5579_ == 0)
{
lean_object* v_unused_5580_; lean_object* v_unused_5581_; 
v_unused_5580_ = lean_ctor_get(v_code_5484_, 1);
lean_dec(v_unused_5580_);
v_unused_5581_ = lean_ctor_get(v_code_5484_, 0);
lean_dec(v_unused_5581_);
v___x_5571_ = v_code_5484_;
v_isShared_5572_ = v_isSharedCheck_5579_;
goto v_resetjp_5570_;
}
else
{
lean_dec(v_code_5484_);
v___x_5571_ = lean_box(0);
v_isShared_5572_ = v_isSharedCheck_5579_;
goto v_resetjp_5570_;
}
v_resetjp_5570_:
{
lean_object* v___x_5574_; 
if (v_isShared_5572_ == 0)
{
lean_ctor_set(v___x_5571_, 1, v_a_5546_);
lean_ctor_set(v___x_5571_, 0, v_a_5504_);
v___x_5574_ = v___x_5571_;
goto v_reusejp_5573_;
}
else
{
lean_object* v_reuseFailAlloc_5578_; 
v_reuseFailAlloc_5578_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5578_, 0, v_a_5504_);
lean_ctor_set(v_reuseFailAlloc_5578_, 1, v_a_5546_);
v___x_5574_ = v_reuseFailAlloc_5578_;
goto v_reusejp_5573_;
}
v_reusejp_5573_:
{
lean_object* v___x_5576_; 
if (v_isShared_5549_ == 0)
{
lean_ctor_set(v___x_5548_, 0, v___x_5574_);
v___x_5576_ = v___x_5548_;
goto v_reusejp_5575_;
}
else
{
lean_object* v_reuseFailAlloc_5577_; 
v_reuseFailAlloc_5577_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5577_, 0, v___x_5574_);
v___x_5576_ = v_reuseFailAlloc_5577_;
goto v_reusejp_5575_;
}
v_reusejp_5575_:
{
return v___x_5576_;
}
}
}
}
else
{
lean_object* v___x_5583_; 
lean_dec(v_a_5546_);
lean_dec(v_a_5504_);
if (v_isShared_5549_ == 0)
{
lean_ctor_set(v___x_5548_, 0, v_code_5484_);
v___x_5583_ = v___x_5548_;
goto v_reusejp_5582_;
}
else
{
lean_object* v_reuseFailAlloc_5584_; 
v_reuseFailAlloc_5584_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5584_, 0, v_code_5484_);
v___x_5583_ = v_reuseFailAlloc_5584_;
goto v_reusejp_5582_;
}
v_reusejp_5582_:
{
return v___x_5583_;
}
}
}
}
}
default: 
{
lean_object* v___x_5587_; uint8_t v_isShared_5588_; uint8_t v_isSharedCheck_5594_; 
lean_dec(v_a_5504_);
lean_dec_ref(v_code_5484_);
v_isSharedCheck_5594_ = !lean_is_exclusive(v___x_5505_);
if (v_isSharedCheck_5594_ == 0)
{
lean_object* v_unused_5595_; 
v_unused_5595_ = lean_ctor_get(v___x_5505_, 0);
lean_dec(v_unused_5595_);
v___x_5587_ = v___x_5505_;
v_isShared_5588_ = v_isSharedCheck_5594_;
goto v_resetjp_5586_;
}
else
{
lean_dec(v___x_5505_);
v___x_5587_ = lean_box(0);
v_isShared_5588_ = v_isSharedCheck_5594_;
goto v_resetjp_5586_;
}
v_resetjp_5586_:
{
lean_object* v___x_5589_; lean_object* v___x_5590_; lean_object* v___x_5592_; 
v___x_5589_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go___closed__2, &l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go___closed__2);
v___x_5590_ = l_panic___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__0(v___x_5589_);
if (v_isShared_5588_ == 0)
{
lean_ctor_set(v___x_5587_, 0, v___x_5590_);
v___x_5592_ = v___x_5587_;
goto v_reusejp_5591_;
}
else
{
lean_object* v_reuseFailAlloc_5593_; 
v_reuseFailAlloc_5593_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5593_, 0, v___x_5590_);
v___x_5592_ = v_reuseFailAlloc_5593_;
goto v_reusejp_5591_;
}
v_reusejp_5591_:
{
return v___x_5592_;
}
}
}
}
}
else
{
lean_dec(v_a_5504_);
lean_dec_ref(v_code_5484_);
return v___x_5505_;
}
}
else
{
lean_object* v_a_5596_; lean_object* v___x_5598_; uint8_t v_isShared_5599_; uint8_t v_isSharedCheck_5603_; 
lean_dec_ref(v_k_5492_);
lean_dec_ref(v_code_5484_);
v_a_5596_ = lean_ctor_get(v___x_5503_, 0);
v_isSharedCheck_5603_ = !lean_is_exclusive(v___x_5503_);
if (v_isSharedCheck_5603_ == 0)
{
v___x_5598_ = v___x_5503_;
v_isShared_5599_ = v_isSharedCheck_5603_;
goto v_resetjp_5597_;
}
else
{
lean_inc(v_a_5596_);
lean_dec(v___x_5503_);
v___x_5598_ = lean_box(0);
v_isShared_5599_ = v_isSharedCheck_5603_;
goto v_resetjp_5597_;
}
v_resetjp_5597_:
{
lean_object* v___x_5601_; 
if (v_isShared_5599_ == 0)
{
v___x_5601_ = v___x_5598_;
goto v_reusejp_5600_;
}
else
{
lean_object* v_reuseFailAlloc_5602_; 
v_reuseFailAlloc_5602_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5602_, 0, v_a_5596_);
v___x_5601_ = v_reuseFailAlloc_5602_;
goto v_reusejp_5600_;
}
v_reusejp_5600_:
{
return v___x_5601_;
}
}
}
}
else
{
lean_dec_ref(v_type_5498_);
lean_dec_ref(v_params_5497_);
lean_dec_ref(v_k_5492_);
lean_dec_ref(v_decl_5491_);
lean_dec_ref(v_code_5484_);
return v___x_5501_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go___boxed(lean_object* v_assignment_5696_, lean_object* v_code_5697_, lean_object* v_a_5698_, lean_object* v_a_5699_, lean_object* v_a_5700_, lean_object* v_a_5701_, lean_object* v_a_5702_){
_start:
{
lean_object* v_res_5703_; 
v_res_5703_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go(v_assignment_5696_, v_code_5697_, v_a_5698_, v_a_5699_, v_a_5700_, v_a_5701_);
lean_dec(v_a_5701_);
lean_dec_ref(v_a_5700_);
lean_dec(v_a_5699_);
lean_dec_ref(v_a_5698_);
lean_dec_ref(v_assignment_5696_);
return v_res_5703_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__5___boxed(lean_object* v_resultType_5704_, lean_object* v_discrVal_5705_, lean_object* v_discr_5706_, lean_object* v_assignment_5707_, lean_object* v_i_5708_, lean_object* v_as_5709_, lean_object* v___y_5710_, lean_object* v___y_5711_, lean_object* v___y_5712_, lean_object* v___y_5713_, lean_object* v___y_5714_){
_start:
{
lean_object* v_res_5715_; 
v_res_5715_ = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__5(v_resultType_5704_, v_discrVal_5705_, v_discr_5706_, v_assignment_5707_, v_i_5708_, v_as_5709_, v___y_5710_, v___y_5711_, v___y_5712_, v___y_5713_);
lean_dec(v___y_5713_);
lean_dec_ref(v___y_5712_);
lean_dec(v___y_5711_);
lean_dec_ref(v___y_5710_);
lean_dec_ref(v_assignment_5707_);
lean_dec(v_discrVal_5705_);
return v_res_5715_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1(lean_object* v_00_u03b2_5716_, lean_object* v_m_5717_, lean_object* v_a_5718_){
_start:
{
lean_object* v___x_5719_; 
v___x_5719_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1___redArg(v_m_5717_, v_a_5718_);
return v___x_5719_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1___boxed(lean_object* v_00_u03b2_5720_, lean_object* v_m_5721_, lean_object* v_a_5722_){
_start:
{
lean_object* v_res_5723_; 
v_res_5723_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1(v_00_u03b2_5720_, v_m_5721_, v_a_5722_);
lean_dec(v_a_5722_);
lean_dec_ref(v_m_5721_);
return v_res_5723_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__4(lean_object* v_as_5724_, size_t v_i_5725_, size_t v_stop_5726_, lean_object* v_b_5727_, lean_object* v___y_5728_, lean_object* v___y_5729_, lean_object* v___y_5730_, lean_object* v___y_5731_){
_start:
{
lean_object* v___x_5733_; 
v___x_5733_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__4___redArg(v_as_5724_, v_i_5725_, v_stop_5726_, v_b_5727_);
return v___x_5733_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__4___boxed(lean_object* v_as_5734_, lean_object* v_i_5735_, lean_object* v_stop_5736_, lean_object* v_b_5737_, lean_object* v___y_5738_, lean_object* v___y_5739_, lean_object* v___y_5740_, lean_object* v___y_5741_, lean_object* v___y_5742_){
_start:
{
size_t v_i_boxed_5743_; size_t v_stop_boxed_5744_; lean_object* v_res_5745_; 
v_i_boxed_5743_ = lean_unbox_usize(v_i_5735_);
lean_dec(v_i_5735_);
v_stop_boxed_5744_ = lean_unbox_usize(v_stop_5736_);
lean_dec(v_stop_5736_);
v_res_5745_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__4(v_as_5734_, v_i_boxed_5743_, v_stop_boxed_5744_, v_b_5737_, v___y_5738_, v___y_5739_, v___y_5740_, v___y_5741_);
lean_dec(v___y_5741_);
lean_dec_ref(v___y_5740_);
lean_dec(v___y_5739_);
lean_dec_ref(v___y_5738_);
lean_dec_ref(v_as_5734_);
return v_res_5745_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1_spec__1(lean_object* v_00_u03b2_5746_, lean_object* v_a_5747_, lean_object* v_x_5748_){
_start:
{
lean_object* v___x_5749_; 
v___x_5749_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1_spec__1___redArg(v_a_5747_, v_x_5748_);
return v___x_5749_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1_spec__1___boxed(lean_object* v_00_u03b2_5750_, lean_object* v_a_5751_, lean_object* v_x_5752_){
_start:
{
lean_object* v_res_5753_; 
v_res_5753_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1_spec__1(v_00_u03b2_5750_, v_a_5751_, v_x_5752_);
lean_dec(v_x_5752_);
lean_dec(v_a_5751_);
return v_res_5753_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__0___redArg(lean_object* v_f_5754_, lean_object* v_v_5755_, lean_object* v___y_5756_, lean_object* v___y_5757_, lean_object* v___y_5758_, lean_object* v___y_5759_){
_start:
{
if (lean_ptr_tag(v_v_5755_) == 0)
{
lean_object* v_code_5761_; lean_object* v___x_5763_; uint8_t v_isShared_5764_; uint8_t v_isSharedCheck_5785_; 
v_code_5761_ = lean_ctor_get(v_v_5755_, 0);
v_isSharedCheck_5785_ = !lean_is_exclusive(v_v_5755_);
if (v_isSharedCheck_5785_ == 0)
{
v___x_5763_ = v_v_5755_;
v_isShared_5764_ = v_isSharedCheck_5785_;
goto v_resetjp_5762_;
}
else
{
lean_inc(v_code_5761_);
lean_dec(v_v_5755_);
v___x_5763_ = lean_box(0);
v_isShared_5764_ = v_isSharedCheck_5785_;
goto v_resetjp_5762_;
}
v_resetjp_5762_:
{
lean_object* v___x_5765_; 
lean_inc(v___y_5759_);
lean_inc_ref(v___y_5758_);
lean_inc(v___y_5757_);
lean_inc_ref(v___y_5756_);
v___x_5765_ = lean_apply_6(v_f_5754_, v_code_5761_, v___y_5756_, v___y_5757_, v___y_5758_, v___y_5759_, lean_box(0));
if (lean_ptr_tag(v___x_5765_) == 0)
{
lean_object* v_a_5766_; lean_object* v___x_5768_; uint8_t v_isShared_5769_; uint8_t v_isSharedCheck_5776_; 
v_a_5766_ = lean_ctor_get(v___x_5765_, 0);
v_isSharedCheck_5776_ = !lean_is_exclusive(v___x_5765_);
if (v_isSharedCheck_5776_ == 0)
{
v___x_5768_ = v___x_5765_;
v_isShared_5769_ = v_isSharedCheck_5776_;
goto v_resetjp_5767_;
}
else
{
lean_inc(v_a_5766_);
lean_dec(v___x_5765_);
v___x_5768_ = lean_box(0);
v_isShared_5769_ = v_isSharedCheck_5776_;
goto v_resetjp_5767_;
}
v_resetjp_5767_:
{
lean_object* v___x_5771_; 
if (v_isShared_5764_ == 0)
{
lean_ctor_set(v___x_5763_, 0, v_a_5766_);
v___x_5771_ = v___x_5763_;
goto v_reusejp_5770_;
}
else
{
lean_object* v_reuseFailAlloc_5775_; 
v_reuseFailAlloc_5775_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5775_, 0, v_a_5766_);
v___x_5771_ = v_reuseFailAlloc_5775_;
goto v_reusejp_5770_;
}
v_reusejp_5770_:
{
lean_object* v___x_5773_; 
if (v_isShared_5769_ == 0)
{
lean_ctor_set(v___x_5768_, 0, v___x_5771_);
v___x_5773_ = v___x_5768_;
goto v_reusejp_5772_;
}
else
{
lean_object* v_reuseFailAlloc_5774_; 
v_reuseFailAlloc_5774_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5774_, 0, v___x_5771_);
v___x_5773_ = v_reuseFailAlloc_5774_;
goto v_reusejp_5772_;
}
v_reusejp_5772_:
{
return v___x_5773_;
}
}
}
}
else
{
lean_object* v_a_5777_; lean_object* v___x_5779_; uint8_t v_isShared_5780_; uint8_t v_isSharedCheck_5784_; 
lean_del_object(v___x_5763_);
v_a_5777_ = lean_ctor_get(v___x_5765_, 0);
v_isSharedCheck_5784_ = !lean_is_exclusive(v___x_5765_);
if (v_isSharedCheck_5784_ == 0)
{
v___x_5779_ = v___x_5765_;
v_isShared_5780_ = v_isSharedCheck_5784_;
goto v_resetjp_5778_;
}
else
{
lean_inc(v_a_5777_);
lean_dec(v___x_5765_);
v___x_5779_ = lean_box(0);
v_isShared_5780_ = v_isSharedCheck_5784_;
goto v_resetjp_5778_;
}
v_resetjp_5778_:
{
lean_object* v___x_5782_; 
if (v_isShared_5780_ == 0)
{
v___x_5782_ = v___x_5779_;
goto v_reusejp_5781_;
}
else
{
lean_object* v_reuseFailAlloc_5783_; 
v_reuseFailAlloc_5783_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5783_, 0, v_a_5777_);
v___x_5782_ = v_reuseFailAlloc_5783_;
goto v_reusejp_5781_;
}
v_reusejp_5781_:
{
return v___x_5782_;
}
}
}
}
}
else
{
lean_object* v___x_5786_; 
lean_dec_ref(v_f_5754_);
v___x_5786_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5786_, 0, v_v_5755_);
return v___x_5786_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__0___redArg___boxed(lean_object* v_f_5787_, lean_object* v_v_5788_, lean_object* v___y_5789_, lean_object* v___y_5790_, lean_object* v___y_5791_, lean_object* v___y_5792_, lean_object* v___y_5793_){
_start:
{
lean_object* v_res_5794_; 
v_res_5794_ = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__0___redArg(v_f_5787_, v_v_5788_, v___y_5789_, v___y_5790_, v___y_5791_, v___y_5792_);
lean_dec(v___y_5792_);
lean_dec_ref(v___y_5791_);
lean_dec(v___y_5790_);
lean_dec_ref(v___y_5789_);
return v_res_5794_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__0(uint8_t v_pu_5795_, lean_object* v_f_5796_, lean_object* v_v_5797_, lean_object* v___y_5798_, lean_object* v___y_5799_, lean_object* v___y_5800_, lean_object* v___y_5801_){
_start:
{
lean_object* v___x_5803_; 
v___x_5803_ = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__0___redArg(v_f_5796_, v_v_5797_, v___y_5798_, v___y_5799_, v___y_5800_, v___y_5801_);
return v___x_5803_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__0___boxed(lean_object* v_pu_5804_, lean_object* v_f_5805_, lean_object* v_v_5806_, lean_object* v___y_5807_, lean_object* v___y_5808_, lean_object* v___y_5809_, lean_object* v___y_5810_, lean_object* v___y_5811_){
_start:
{
uint8_t v_pu_boxed_5812_; lean_object* v_res_5813_; 
v_pu_boxed_5812_ = lean_unbox(v_pu_5804_);
v_res_5813_ = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__0(v_pu_boxed_5812_, v_f_5805_, v_v_5806_, v___y_5807_, v___y_5808_, v___y_5809_, v___y_5810_);
lean_dec(v___y_5810_);
lean_dec_ref(v___y_5809_);
lean_dec(v___y_5808_);
lean_dec_ref(v___y_5807_);
return v_res_5813_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__3(lean_object* v_x_5814_, lean_object* v_x_5815_){
_start:
{
if (!lean_is_scalar(v_x_5815_))
{
lean_object* v_key_5816_; lean_object* v_value_5817_; lean_object* v_tail_5818_; lean_object* v___x_5819_; lean_object* v___x_5820_; 
v_key_5816_ = lean_ctor_get(v_x_5815_, 0);
v_value_5817_ = lean_ctor_get(v_x_5815_, 1);
v_tail_5818_ = lean_ctor_get(v_x_5815_, 2);
lean_inc(v_value_5817_);
lean_inc(v_key_5816_);
v___x_5819_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5819_, 0, v_key_5816_);
lean_ctor_set(v___x_5819_, 1, v_value_5817_);
v___x_5820_ = lean_array_push(v_x_5814_, v___x_5819_);
v_x_5814_ = v___x_5820_;
v_x_5815_ = v_tail_5818_;
goto _start;
}
else
{
return v_x_5814_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__3___boxed(lean_object* v_x_5822_, lean_object* v_x_5823_){
_start:
{
lean_object* v_res_5824_; 
v_res_5824_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__3(v_x_5822_, v_x_5823_);
lean_dec(v_x_5823_);
return v_res_5824_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__4(lean_object* v_as_5825_, size_t v_i_5826_, size_t v_stop_5827_, lean_object* v_b_5828_){
_start:
{
uint8_t v___x_5829_; 
v___x_5829_ = lean_usize_dec_eq(v_i_5826_, v_stop_5827_);
if (v___x_5829_ == 0)
{
lean_object* v___x_5830_; lean_object* v___x_5831_; size_t v___x_5832_; size_t v___x_5833_; 
v___x_5830_ = lean_array_uget_borrowed(v_as_5825_, v_i_5826_);
v___x_5831_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__3(v_b_5828_, v___x_5830_);
v___x_5832_ = ((size_t)1ULL);
v___x_5833_ = lean_usize_add(v_i_5826_, v___x_5832_);
v_i_5826_ = v___x_5833_;
v_b_5828_ = v___x_5831_;
goto _start;
}
else
{
return v_b_5828_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__4___boxed(lean_object* v_as_5835_, lean_object* v_i_5836_, lean_object* v_stop_5837_, lean_object* v_b_5838_){
_start:
{
size_t v_i_boxed_5839_; size_t v_stop_boxed_5840_; lean_object* v_res_5841_; 
v_i_boxed_5839_ = lean_unbox_usize(v_i_5836_);
lean_dec(v_i_5836_);
v_stop_boxed_5840_ = lean_unbox_usize(v_stop_5837_);
lean_dec(v_stop_5837_);
v_res_5841_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__4(v_as_5835_, v_i_boxed_5839_, v_stop_boxed_5840_, v_b_5838_);
lean_dec_ref(v_as_5835_);
return v_res_5841_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__1(uint8_t v_a_5842_, size_t v_sz_5843_, size_t v_i_5844_, lean_object* v_bs_5845_, lean_object* v___y_5846_, lean_object* v___y_5847_, lean_object* v___y_5848_, lean_object* v___y_5849_){
_start:
{
uint8_t v___x_5851_; 
v___x_5851_ = lean_usize_dec_lt(v_i_5844_, v_sz_5843_);
if (v___x_5851_ == 0)
{
lean_object* v___x_5852_; 
v___x_5852_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5852_, 0, v_bs_5845_);
return v___x_5852_;
}
else
{
lean_object* v_v_5853_; lean_object* v_fst_5854_; lean_object* v_snd_5855_; lean_object* v___x_5857_; uint8_t v_isShared_5858_; uint8_t v_isSharedCheck_5879_; 
v_v_5853_ = lean_array_uget(v_bs_5845_, v_i_5844_);
v_fst_5854_ = lean_ctor_get(v_v_5853_, 0);
v_snd_5855_ = lean_ctor_get(v_v_5853_, 1);
v_isSharedCheck_5879_ = !lean_is_exclusive(v_v_5853_);
if (v_isSharedCheck_5879_ == 0)
{
v___x_5857_ = v_v_5853_;
v_isShared_5858_ = v_isSharedCheck_5879_;
goto v_resetjp_5856_;
}
else
{
lean_inc(v_snd_5855_);
lean_inc(v_fst_5854_);
lean_dec(v_v_5853_);
v___x_5857_ = lean_box(0);
v_isShared_5858_ = v_isSharedCheck_5879_;
goto v_resetjp_5856_;
}
v_resetjp_5856_:
{
lean_object* v___x_5859_; lean_object* v_bs_x27_5860_; lean_object* v___x_5861_; 
v___x_5859_ = lean_unsigned_to_nat(0u);
v_bs_x27_5860_ = lean_array_uset(v_bs_5845_, v_i_5844_, v___x_5859_);
v___x_5861_ = l_Lean_Compiler_LCNF_getBinderName(v_fst_5854_, v___y_5846_, v___y_5847_, v___y_5848_, v___y_5849_);
if (lean_ptr_tag(v___x_5861_) == 0)
{
lean_object* v_a_5862_; lean_object* v___x_5863_; lean_object* v___x_5865_; 
v_a_5862_ = lean_ctor_get(v___x_5861_, 0);
lean_inc(v_a_5862_);
lean_dec_ref_known(v___x_5861_, 1);
v___x_5863_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_a_5862_, v_a_5842_);
if (v_isShared_5858_ == 0)
{
lean_ctor_set(v___x_5857_, 0, v___x_5863_);
v___x_5865_ = v___x_5857_;
goto v_reusejp_5864_;
}
else
{
lean_object* v_reuseFailAlloc_5870_; 
v_reuseFailAlloc_5870_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5870_, 0, v___x_5863_);
lean_ctor_set(v_reuseFailAlloc_5870_, 1, v_snd_5855_);
v___x_5865_ = v_reuseFailAlloc_5870_;
goto v_reusejp_5864_;
}
v_reusejp_5864_:
{
size_t v___x_5866_; size_t v___x_5867_; lean_object* v___x_5868_; 
v___x_5866_ = ((size_t)1ULL);
v___x_5867_ = lean_usize_add(v_i_5844_, v___x_5866_);
v___x_5868_ = lean_array_uset(v_bs_x27_5860_, v_i_5844_, v___x_5865_);
v_i_5844_ = v___x_5867_;
v_bs_5845_ = v___x_5868_;
goto _start;
}
}
else
{
lean_object* v_a_5871_; lean_object* v___x_5873_; uint8_t v_isShared_5874_; uint8_t v_isSharedCheck_5878_; 
lean_dec_ref(v_bs_x27_5860_);
lean_del_object(v___x_5857_);
lean_dec(v_snd_5855_);
v_a_5871_ = lean_ctor_get(v___x_5861_, 0);
v_isSharedCheck_5878_ = !lean_is_exclusive(v___x_5861_);
if (v_isSharedCheck_5878_ == 0)
{
v___x_5873_ = v___x_5861_;
v_isShared_5874_ = v_isSharedCheck_5878_;
goto v_resetjp_5872_;
}
else
{
lean_inc(v_a_5871_);
lean_dec(v___x_5861_);
v___x_5873_ = lean_box(0);
v_isShared_5874_ = v_isSharedCheck_5878_;
goto v_resetjp_5872_;
}
v_resetjp_5872_:
{
lean_object* v___x_5876_; 
if (v_isShared_5874_ == 0)
{
v___x_5876_ = v___x_5873_;
goto v_reusejp_5875_;
}
else
{
lean_object* v_reuseFailAlloc_5877_; 
v_reuseFailAlloc_5877_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5877_, 0, v_a_5871_);
v___x_5876_ = v_reuseFailAlloc_5877_;
goto v_reusejp_5875_;
}
v_reusejp_5875_:
{
return v___x_5876_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__1___boxed(lean_object* v_a_5880_, lean_object* v_sz_5881_, lean_object* v_i_5882_, lean_object* v_bs_5883_, lean_object* v___y_5884_, lean_object* v___y_5885_, lean_object* v___y_5886_, lean_object* v___y_5887_, lean_object* v___y_5888_){
_start:
{
uint8_t v_a_1917__boxed_5889_; size_t v_sz_boxed_5890_; size_t v_i_boxed_5891_; lean_object* v_res_5892_; 
v_a_1917__boxed_5889_ = lean_unbox(v_a_5880_);
v_sz_boxed_5890_ = lean_unbox_usize(v_sz_5881_);
lean_dec(v_sz_5881_);
v_i_boxed_5891_ = lean_unbox_usize(v_i_5882_);
lean_dec(v_i_5882_);
v_res_5892_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__1(v_a_1917__boxed_5889_, v_sz_boxed_5890_, v_i_boxed_5891_, v_bs_5883_, v___y_5884_, v___y_5885_, v___y_5886_, v___y_5887_);
lean_dec(v___y_5887_);
lean_dec_ref(v___y_5886_);
lean_dec(v___y_5885_);
lean_dec_ref(v___y_5884_);
return v_res_5892_;
}
}
LEAN_EXPORT lean_object* l_Prod_repr___at___00Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2_spec__2___redArg(lean_object* v_x_5893_){
_start:
{
lean_object* v_fst_5894_; lean_object* v_snd_5895_; lean_object* v___x_5897_; uint8_t v_isShared_5898_; uint8_t v_isSharedCheck_5918_; 
v_fst_5894_ = lean_ctor_get(v_x_5893_, 0);
v_snd_5895_ = lean_ctor_get(v_x_5893_, 1);
v_isSharedCheck_5918_ = !lean_is_exclusive(v_x_5893_);
if (v_isSharedCheck_5918_ == 0)
{
v___x_5897_ = v_x_5893_;
v_isShared_5898_ = v_isSharedCheck_5918_;
goto v_resetjp_5896_;
}
else
{
lean_inc(v_snd_5895_);
lean_inc(v_fst_5894_);
lean_dec(v_x_5893_);
v___x_5897_ = lean_box(0);
v_isShared_5898_ = v_isSharedCheck_5918_;
goto v_resetjp_5896_;
}
v_resetjp_5896_:
{
lean_object* v___x_5899_; lean_object* v___x_5900_; lean_object* v___x_5901_; lean_object* v___x_5903_; 
v___x_5899_ = l_String_quote(v_fst_5894_);
v___x_5900_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_5900_, 0, v___x_5899_);
v___x_5901_ = lean_box(0);
if (v_isShared_5898_ == 0)
{
lean_ctor_set_tag(v___x_5897_, 1);
lean_ctor_set(v___x_5897_, 1, v___x_5901_);
lean_ctor_set(v___x_5897_, 0, v___x_5900_);
v___x_5903_ = v___x_5897_;
goto v_reusejp_5902_;
}
else
{
lean_object* v_reuseFailAlloc_5917_; 
v_reuseFailAlloc_5917_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5917_, 0, v___x_5900_);
lean_ctor_set(v_reuseFailAlloc_5917_, 1, v___x_5901_);
v___x_5903_ = v_reuseFailAlloc_5917_;
goto v_reusejp_5902_;
}
v_reusejp_5902_:
{
lean_object* v___x_5904_; lean_object* v___x_5905_; lean_object* v___x_5906_; lean_object* v___x_5907_; lean_object* v___x_5908_; lean_object* v___x_5909_; lean_object* v___x_5910_; lean_object* v___x_5911_; lean_object* v___x_5912_; lean_object* v___x_5913_; lean_object* v___x_5914_; uint8_t v___x_5915_; lean_object* v___x_5916_; 
v___x_5904_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat(v_snd_5895_);
v___x_5905_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5905_, 0, v___x_5904_);
lean_ctor_set(v___x_5905_, 1, v___x_5903_);
v___x_5906_ = l_List_reverse___redArg(v___x_5905_);
v___x_5907_ = ((lean_object*)(l_List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0___redArg___closed__5));
v___x_5908_ = l_Std_Format_joinSep___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat_spec__3(v___x_5906_, v___x_5907_);
v___x_5909_ = lean_obj_once(&l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__7, &l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__7_once, _init_l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__7);
v___x_5910_ = ((lean_object*)(l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__8));
v___x_5911_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5911_, 0, v___x_5910_);
lean_ctor_set(v___x_5911_, 1, v___x_5908_);
v___x_5912_ = ((lean_object*)(l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__9));
v___x_5913_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5913_, 0, v___x_5911_);
lean_ctor_set(v___x_5913_, 1, v___x_5912_);
v___x_5914_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5914_, 0, v___x_5909_);
lean_ctor_set(v___x_5914_, 1, v___x_5913_);
v___x_5915_ = 0;
v___x_5916_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5916_, 0, v___x_5914_);
lean_ctor_set_uint8(v___x_5916_, sizeof(void*)*1, v___x_5915_);
return v___x_5916_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2_spec__3_spec__4_spec__7(lean_object* v_x_5919_, lean_object* v_x_5920_, lean_object* v_x_5921_){
_start:
{
if (!lean_is_scalar(v_x_5921_))
{
lean_object* v_head_5922_; lean_object* v_tail_5923_; lean_object* v___x_5925_; uint8_t v_isShared_5926_; uint8_t v_isSharedCheck_5933_; 
v_head_5922_ = lean_ctor_get(v_x_5921_, 0);
v_tail_5923_ = lean_ctor_get(v_x_5921_, 1);
v_isSharedCheck_5933_ = !lean_is_exclusive(v_x_5921_);
if (v_isSharedCheck_5933_ == 0)
{
v___x_5925_ = v_x_5921_;
v_isShared_5926_ = v_isSharedCheck_5933_;
goto v_resetjp_5924_;
}
else
{
lean_inc(v_tail_5923_);
lean_inc(v_head_5922_);
lean_dec(v_x_5921_);
v___x_5925_ = lean_box(0);
v_isShared_5926_ = v_isSharedCheck_5933_;
goto v_resetjp_5924_;
}
v_resetjp_5924_:
{
lean_object* v___x_5928_; 
lean_inc(v_x_5919_);
if (v_isShared_5926_ == 0)
{
lean_ctor_set_tag(v___x_5925_, 5);
lean_ctor_set(v___x_5925_, 1, v_x_5919_);
lean_ctor_set(v___x_5925_, 0, v_x_5920_);
v___x_5928_ = v___x_5925_;
goto v_reusejp_5927_;
}
else
{
lean_object* v_reuseFailAlloc_5932_; 
v_reuseFailAlloc_5932_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5932_, 0, v_x_5920_);
lean_ctor_set(v_reuseFailAlloc_5932_, 1, v_x_5919_);
v___x_5928_ = v_reuseFailAlloc_5932_;
goto v_reusejp_5927_;
}
v_reusejp_5927_:
{
lean_object* v___x_5929_; lean_object* v___x_5930_; 
v___x_5929_ = l_Prod_repr___at___00Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2_spec__2___redArg(v_head_5922_);
v___x_5930_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5930_, 0, v___x_5928_);
lean_ctor_set(v___x_5930_, 1, v___x_5929_);
v_x_5920_ = v___x_5930_;
v_x_5921_ = v_tail_5923_;
goto _start;
}
}
}
else
{
lean_dec(v_x_5919_);
return v_x_5920_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2_spec__3_spec__4(lean_object* v_x_5934_, lean_object* v_x_5935_, lean_object* v_x_5936_){
_start:
{
if (!lean_is_scalar(v_x_5936_))
{
lean_object* v_head_5937_; lean_object* v_tail_5938_; lean_object* v___x_5940_; uint8_t v_isShared_5941_; uint8_t v_isSharedCheck_5948_; 
v_head_5937_ = lean_ctor_get(v_x_5936_, 0);
v_tail_5938_ = lean_ctor_get(v_x_5936_, 1);
v_isSharedCheck_5948_ = !lean_is_exclusive(v_x_5936_);
if (v_isSharedCheck_5948_ == 0)
{
v___x_5940_ = v_x_5936_;
v_isShared_5941_ = v_isSharedCheck_5948_;
goto v_resetjp_5939_;
}
else
{
lean_inc(v_tail_5938_);
lean_inc(v_head_5937_);
lean_dec(v_x_5936_);
v___x_5940_ = lean_box(0);
v_isShared_5941_ = v_isSharedCheck_5948_;
goto v_resetjp_5939_;
}
v_resetjp_5939_:
{
lean_object* v___x_5943_; 
lean_inc(v_x_5934_);
if (v_isShared_5941_ == 0)
{
lean_ctor_set_tag(v___x_5940_, 5);
lean_ctor_set(v___x_5940_, 1, v_x_5934_);
lean_ctor_set(v___x_5940_, 0, v_x_5935_);
v___x_5943_ = v___x_5940_;
goto v_reusejp_5942_;
}
else
{
lean_object* v_reuseFailAlloc_5947_; 
v_reuseFailAlloc_5947_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5947_, 0, v_x_5935_);
lean_ctor_set(v_reuseFailAlloc_5947_, 1, v_x_5934_);
v___x_5943_ = v_reuseFailAlloc_5947_;
goto v_reusejp_5942_;
}
v_reusejp_5942_:
{
lean_object* v___x_5944_; lean_object* v___x_5945_; lean_object* v___x_5946_; 
v___x_5944_ = l_Prod_repr___at___00Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2_spec__2___redArg(v_head_5937_);
v___x_5945_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5945_, 0, v___x_5943_);
lean_ctor_set(v___x_5945_, 1, v___x_5944_);
v___x_5946_ = l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2_spec__3_spec__4_spec__7(v_x_5934_, v___x_5945_, v_tail_5938_);
return v___x_5946_;
}
}
}
else
{
lean_dec(v_x_5934_);
return v_x_5935_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2_spec__3(lean_object* v_x_5949_, lean_object* v_x_5950_){
_start:
{
if (!lean_is_scalar(v_x_5949_))
{
lean_object* v_tail_5952_; 
v_tail_5952_ = lean_ctor_get(v_x_5949_, 1);
if (!lean_is_scalar(v_tail_5952_))
{
lean_object* v_head_5955_; lean_object* v___x_5956_; lean_object* v___x_5957_; 
lean_inc_ref(v_tail_5952_);
v_head_5955_ = lean_ctor_get(v_x_5949_, 0);
lean_inc(v_head_5955_);
lean_dec_ref_known(v_x_5949_, 2);
v___x_5956_ = l_Prod_repr___at___00Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2_spec__2___redArg(v_head_5955_);
v___x_5957_ = l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2_spec__3_spec__4(v_x_5950_, v___x_5956_, v_tail_5952_);
return v___x_5957_;
}
else
{
lean_object* v_head_5953_; lean_object* v___x_5954_; 
lean_dec(v_x_5950_);
v_head_5953_ = lean_ctor_get(v_x_5949_, 0);
lean_inc(v_head_5953_);
lean_dec_ref_known(v_x_5949_, 2);
v___x_5954_ = l_Prod_repr___at___00Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2_spec__2___redArg(v_head_5953_);
return v___x_5954_;
}
}
else
{
lean_object* v___x_5951_; 
lean_dec(v_x_5950_);
v___x_5951_ = lean_box(0);
return v___x_5951_;
}
}
}
static lean_object* _init_l_Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2___closed__1(void){
_start:
{
lean_object* v___x_5959_; lean_object* v___x_5960_; 
v___x_5959_ = ((lean_object*)(l_Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2___closed__0));
v___x_5960_ = lean_string_length(v___x_5959_);
return v___x_5960_;
}
}
static lean_object* _init_l_Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2___closed__2(void){
_start:
{
lean_object* v___x_5961_; lean_object* v___x_5962_; 
v___x_5961_ = lean_obj_once(&l_Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2___closed__1, &l_Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2___closed__1_once, _init_l_Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2___closed__1);
v___x_5962_ = lean_nat_to_int(v___x_5961_);
return v___x_5962_;
}
}
LEAN_EXPORT lean_object* l_Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2(lean_object* v_xs_5968_){
_start:
{
lean_object* v___x_5969_; lean_object* v___x_5970_; uint8_t v___x_5971_; 
v___x_5969_ = lean_array_get_size(v_xs_5968_);
v___x_5970_ = lean_unsigned_to_nat(0u);
v___x_5971_ = lean_nat_dec_eq(v___x_5969_, v___x_5970_);
if (v___x_5971_ == 0)
{
lean_object* v___x_5972_; lean_object* v___x_5973_; lean_object* v___x_5974_; lean_object* v___x_5975_; lean_object* v___x_5976_; lean_object* v___x_5977_; lean_object* v___x_5978_; lean_object* v___x_5979_; lean_object* v___x_5980_; lean_object* v___x_5981_; 
v___x_5972_ = lean_array_to_list(v_xs_5968_);
v___x_5973_ = ((lean_object*)(l_List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0___redArg___closed__5));
v___x_5974_ = l_Std_Format_joinSep___at___00Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2_spec__3(v___x_5972_, v___x_5973_);
v___x_5975_ = lean_obj_once(&l_Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2___closed__2, &l_Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2___closed__2_once, _init_l_Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2___closed__2);
v___x_5976_ = ((lean_object*)(l_Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2___closed__3));
v___x_5977_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5977_, 0, v___x_5976_);
lean_ctor_set(v___x_5977_, 1, v___x_5974_);
v___x_5978_ = ((lean_object*)(l_List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0___redArg___closed__10));
v___x_5979_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5979_, 0, v___x_5977_);
lean_ctor_set(v___x_5979_, 1, v___x_5978_);
v___x_5980_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5980_, 0, v___x_5975_);
lean_ctor_set(v___x_5980_, 1, v___x_5979_);
v___x_5981_ = l_Std_Format_fill(v___x_5980_);
return v___x_5981_;
}
else
{
lean_object* v___x_5982_; 
lean_dec_ref(v_xs_5968_);
v___x_5982_ = ((lean_object*)(l_Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2___closed__5));
return v___x_5982_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_elimDead(lean_object* v_assignment_5985_, lean_object* v_decl_5986_, lean_object* v_a_5987_, lean_object* v_a_5988_, lean_object* v_a_5989_, lean_object* v_a_5990_){
_start:
{
lean_object* v___y_5993_; lean_object* v___y_5994_; lean_object* v___y_5995_; lean_object* v___y_5996_; lean_object* v_toCold_6026_; lean_object* v_options_6027_; uint8_t v_hasTrace_6028_; 
v_toCold_6026_ = lean_ctor_get(v_a_5989_, 0);
v_options_6027_ = lean_ctor_get(v_toCold_6026_, 2);
v_hasTrace_6028_ = lean_ctor_get_uint8(v_options_6027_, sizeof(void*)*1);
if (v_hasTrace_6028_ == 0)
{
v___y_5993_ = v_a_5987_;
v___y_5994_ = v_a_5988_;
v___y_5995_ = v_a_5989_;
v___y_5996_ = v_a_5990_;
goto v___jp_5992_;
}
else
{
lean_object* v_inheritedTraceOptions_6029_; lean_object* v_cls_6030_; uint8_t v___y_6032_; lean_object* v___y_6033_; lean_object* v___x_6069_; uint8_t v___x_6070_; 
v_inheritedTraceOptions_6029_ = lean_ctor_get(v_toCold_6026_, 11);
v_cls_6030_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__2));
v___x_6069_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__6, &l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__6_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__6);
v___x_6070_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_6029_, v_options_6027_, v___x_6069_);
if (v___x_6070_ == 0)
{
v___y_5993_ = v_a_5987_;
v___y_5994_ = v_a_5988_;
v___y_5995_ = v_a_5989_;
v___y_5996_ = v_a_5990_;
goto v___jp_5992_;
}
else
{
lean_object* v_size_6071_; lean_object* v_buckets_6072_; lean_object* v___x_6073_; lean_object* v___x_6074_; lean_object* v___x_6075_; uint8_t v___x_6076_; 
v_size_6071_ = lean_ctor_get(v_assignment_5985_, 0);
v_buckets_6072_ = lean_ctor_get(v_assignment_5985_, 1);
v___x_6073_ = lean_mk_empty_array_with_capacity(v_size_6071_);
v___x_6074_ = lean_unsigned_to_nat(0u);
v___x_6075_ = lean_array_get_size(v_buckets_6072_);
v___x_6076_ = lean_nat_dec_lt(v___x_6074_, v___x_6075_);
if (v___x_6076_ == 0)
{
v___y_6032_ = v___x_6070_;
v___y_6033_ = v___x_6073_;
goto v___jp_6031_;
}
else
{
size_t v___x_6077_; size_t v___x_6078_; lean_object* v___x_6079_; 
v___x_6077_ = ((size_t)0ULL);
v___x_6078_ = lean_usize_of_nat(v___x_6075_);
v___x_6079_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__4(v_buckets_6072_, v___x_6077_, v___x_6078_, v___x_6073_);
v___y_6032_ = v___x_6070_;
v___y_6033_ = v___x_6079_;
goto v___jp_6031_;
}
}
v___jp_6031_:
{
size_t v_sz_6034_; size_t v___x_6035_; lean_object* v___x_6036_; 
v_sz_6034_ = lean_array_size(v___y_6033_);
v___x_6035_ = ((size_t)0ULL);
v___x_6036_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__1(v___y_6032_, v_sz_6034_, v___x_6035_, v___y_6033_, v_a_5987_, v_a_5988_, v_a_5989_, v_a_5990_);
if (lean_ptr_tag(v___x_6036_) == 0)
{
lean_object* v_toSignature_6037_; lean_object* v_a_6038_; lean_object* v_name_6039_; lean_object* v___x_6040_; lean_object* v___x_6041_; lean_object* v___x_6042_; lean_object* v___x_6043_; lean_object* v___x_6044_; lean_object* v___x_6045_; lean_object* v___x_6046_; lean_object* v___x_6047_; lean_object* v___x_6048_; lean_object* v___x_6049_; lean_object* v___x_6050_; lean_object* v___x_6051_; lean_object* v___x_6052_; 
v_toSignature_6037_ = lean_ctor_get(v_decl_5986_, 0);
v_a_6038_ = lean_ctor_get(v___x_6036_, 0);
lean_inc(v_a_6038_);
lean_dec_ref_known(v___x_6036_, 1);
v_name_6039_ = lean_ctor_get(v_toSignature_6037_, 0);
v___x_6040_ = ((lean_object*)(l_Lean_Compiler_LCNF_UnreachableBranches_elimDead___closed__0));
lean_inc(v_name_6039_);
v___x_6041_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_6039_, v___y_6032_);
v___x_6042_ = lean_string_append(v___x_6040_, v___x_6041_);
lean_dec_ref(v___x_6041_);
v___x_6043_ = ((lean_object*)(l_Lean_Compiler_LCNF_UnreachableBranches_elimDead___closed__1));
v___x_6044_ = lean_string_append(v___x_6042_, v___x_6043_);
v___x_6045_ = l_Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2(v_a_6038_);
v___x_6046_ = l_Std_Format_defWidth;
v___x_6047_ = lean_unsigned_to_nat(0u);
v___x_6048_ = l_Std_Format_pretty(v___x_6045_, v___x_6046_, v___x_6047_, v___x_6047_);
v___x_6049_ = lean_string_append(v___x_6044_, v___x_6048_);
lean_dec_ref(v___x_6048_);
v___x_6050_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_6050_, 0, v___x_6049_);
v___x_6051_ = l_Lean_MessageData_ofFormat(v___x_6050_);
v___x_6052_ = l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__2(v_cls_6030_, v___x_6051_, v_a_5987_, v_a_5988_, v_a_5989_, v_a_5990_);
if (lean_ptr_tag(v___x_6052_) == 0)
{
lean_dec_ref_known(v___x_6052_, 1);
v___y_5993_ = v_a_5987_;
v___y_5994_ = v_a_5988_;
v___y_5995_ = v_a_5989_;
v___y_5996_ = v_a_5990_;
goto v___jp_5992_;
}
else
{
lean_object* v_a_6053_; lean_object* v___x_6055_; uint8_t v_isShared_6056_; uint8_t v_isSharedCheck_6060_; 
lean_dec_ref(v_decl_5986_);
lean_dec_ref(v_assignment_5985_);
v_a_6053_ = lean_ctor_get(v___x_6052_, 0);
v_isSharedCheck_6060_ = !lean_is_exclusive(v___x_6052_);
if (v_isSharedCheck_6060_ == 0)
{
v___x_6055_ = v___x_6052_;
v_isShared_6056_ = v_isSharedCheck_6060_;
goto v_resetjp_6054_;
}
else
{
lean_inc(v_a_6053_);
lean_dec(v___x_6052_);
v___x_6055_ = lean_box(0);
v_isShared_6056_ = v_isSharedCheck_6060_;
goto v_resetjp_6054_;
}
v_resetjp_6054_:
{
lean_object* v___x_6058_; 
if (v_isShared_6056_ == 0)
{
v___x_6058_ = v___x_6055_;
goto v_reusejp_6057_;
}
else
{
lean_object* v_reuseFailAlloc_6059_; 
v_reuseFailAlloc_6059_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6059_, 0, v_a_6053_);
v___x_6058_ = v_reuseFailAlloc_6059_;
goto v_reusejp_6057_;
}
v_reusejp_6057_:
{
return v___x_6058_;
}
}
}
}
else
{
lean_object* v_a_6061_; lean_object* v___x_6063_; uint8_t v_isShared_6064_; uint8_t v_isSharedCheck_6068_; 
lean_dec_ref(v_decl_5986_);
lean_dec_ref(v_assignment_5985_);
v_a_6061_ = lean_ctor_get(v___x_6036_, 0);
v_isSharedCheck_6068_ = !lean_is_exclusive(v___x_6036_);
if (v_isSharedCheck_6068_ == 0)
{
v___x_6063_ = v___x_6036_;
v_isShared_6064_ = v_isSharedCheck_6068_;
goto v_resetjp_6062_;
}
else
{
lean_inc(v_a_6061_);
lean_dec(v___x_6036_);
v___x_6063_ = lean_box(0);
v_isShared_6064_ = v_isSharedCheck_6068_;
goto v_resetjp_6062_;
}
v_resetjp_6062_:
{
lean_object* v___x_6066_; 
if (v_isShared_6064_ == 0)
{
v___x_6066_ = v___x_6063_;
goto v_reusejp_6065_;
}
else
{
lean_object* v_reuseFailAlloc_6067_; 
v_reuseFailAlloc_6067_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6067_, 0, v_a_6061_);
v___x_6066_ = v_reuseFailAlloc_6067_;
goto v_reusejp_6065_;
}
v_reusejp_6065_:
{
return v___x_6066_;
}
}
}
}
}
v___jp_5992_:
{
lean_object* v_toSignature_5997_; lean_object* v_value_5998_; uint8_t v_recursive_5999_; lean_object* v_inlineAttr_x3f_6000_; lean_object* v___x_6002_; uint8_t v_isShared_6003_; uint8_t v_isSharedCheck_6025_; 
v_toSignature_5997_ = lean_ctor_get(v_decl_5986_, 0);
v_value_5998_ = lean_ctor_get(v_decl_5986_, 1);
v_recursive_5999_ = lean_ctor_get_uint8(v_decl_5986_, sizeof(void*)*3);
v_inlineAttr_x3f_6000_ = lean_ctor_get(v_decl_5986_, 2);
v_isSharedCheck_6025_ = !lean_is_exclusive(v_decl_5986_);
if (v_isSharedCheck_6025_ == 0)
{
v___x_6002_ = v_decl_5986_;
v_isShared_6003_ = v_isSharedCheck_6025_;
goto v_resetjp_6001_;
}
else
{
lean_inc(v_inlineAttr_x3f_6000_);
lean_inc(v_value_5998_);
lean_inc(v_toSignature_5997_);
lean_dec(v_decl_5986_);
v___x_6002_ = lean_box(0);
v_isShared_6003_ = v_isSharedCheck_6025_;
goto v_resetjp_6001_;
}
v_resetjp_6001_:
{
lean_object* v___x_6004_; lean_object* v___x_6005_; 
v___x_6004_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go___boxed), 7, 1);
lean_closure_set(v___x_6004_, 0, v_assignment_5985_);
v___x_6005_ = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__0___redArg(v___x_6004_, v_value_5998_, v___y_5993_, v___y_5994_, v___y_5995_, v___y_5996_);
if (lean_ptr_tag(v___x_6005_) == 0)
{
lean_object* v_a_6006_; lean_object* v___x_6008_; uint8_t v_isShared_6009_; uint8_t v_isSharedCheck_6016_; 
v_a_6006_ = lean_ctor_get(v___x_6005_, 0);
v_isSharedCheck_6016_ = !lean_is_exclusive(v___x_6005_);
if (v_isSharedCheck_6016_ == 0)
{
v___x_6008_ = v___x_6005_;
v_isShared_6009_ = v_isSharedCheck_6016_;
goto v_resetjp_6007_;
}
else
{
lean_inc(v_a_6006_);
lean_dec(v___x_6005_);
v___x_6008_ = lean_box(0);
v_isShared_6009_ = v_isSharedCheck_6016_;
goto v_resetjp_6007_;
}
v_resetjp_6007_:
{
lean_object* v___x_6011_; 
if (v_isShared_6003_ == 0)
{
lean_ctor_set(v___x_6002_, 1, v_a_6006_);
v___x_6011_ = v___x_6002_;
goto v_reusejp_6010_;
}
else
{
lean_object* v_reuseFailAlloc_6015_; 
v_reuseFailAlloc_6015_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_6015_, 0, v_toSignature_5997_);
lean_ctor_set(v_reuseFailAlloc_6015_, 1, v_a_6006_);
lean_ctor_set(v_reuseFailAlloc_6015_, 2, v_inlineAttr_x3f_6000_);
lean_ctor_set_uint8(v_reuseFailAlloc_6015_, sizeof(void*)*3, v_recursive_5999_);
v___x_6011_ = v_reuseFailAlloc_6015_;
goto v_reusejp_6010_;
}
v_reusejp_6010_:
{
lean_object* v___x_6013_; 
if (v_isShared_6009_ == 0)
{
lean_ctor_set(v___x_6008_, 0, v___x_6011_);
v___x_6013_ = v___x_6008_;
goto v_reusejp_6012_;
}
else
{
lean_object* v_reuseFailAlloc_6014_; 
v_reuseFailAlloc_6014_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6014_, 0, v___x_6011_);
v___x_6013_ = v_reuseFailAlloc_6014_;
goto v_reusejp_6012_;
}
v_reusejp_6012_:
{
return v___x_6013_;
}
}
}
}
else
{
lean_object* v_a_6017_; lean_object* v___x_6019_; uint8_t v_isShared_6020_; uint8_t v_isSharedCheck_6024_; 
lean_del_object(v___x_6002_);
lean_dec(v_inlineAttr_x3f_6000_);
lean_dec_ref(v_toSignature_5997_);
v_a_6017_ = lean_ctor_get(v___x_6005_, 0);
v_isSharedCheck_6024_ = !lean_is_exclusive(v___x_6005_);
if (v_isSharedCheck_6024_ == 0)
{
v___x_6019_ = v___x_6005_;
v_isShared_6020_ = v_isSharedCheck_6024_;
goto v_resetjp_6018_;
}
else
{
lean_inc(v_a_6017_);
lean_dec(v___x_6005_);
v___x_6019_ = lean_box(0);
v_isShared_6020_ = v_isSharedCheck_6024_;
goto v_resetjp_6018_;
}
v_resetjp_6018_:
{
lean_object* v___x_6022_; 
if (v_isShared_6020_ == 0)
{
v___x_6022_ = v___x_6019_;
goto v_reusejp_6021_;
}
else
{
lean_object* v_reuseFailAlloc_6023_; 
v_reuseFailAlloc_6023_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6023_, 0, v_a_6017_);
v___x_6022_ = v_reuseFailAlloc_6023_;
goto v_reusejp_6021_;
}
v_reusejp_6021_:
{
return v___x_6022_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_elimDead___boxed(lean_object* v_assignment_6080_, lean_object* v_decl_6081_, lean_object* v_a_6082_, lean_object* v_a_6083_, lean_object* v_a_6084_, lean_object* v_a_6085_, lean_object* v_a_6086_){
_start:
{
lean_object* v_res_6087_; 
v_res_6087_ = l_Lean_Compiler_LCNF_UnreachableBranches_elimDead(v_assignment_6080_, v_decl_6081_, v_a_6082_, v_a_6083_, v_a_6084_, v_a_6085_);
lean_dec(v_a_6085_);
lean_dec_ref(v_a_6084_);
lean_dec(v_a_6083_);
lean_dec_ref(v_a_6082_);
return v_res_6087_;
}
}
LEAN_EXPORT lean_object* l_Prod_repr___at___00Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2_spec__2(lean_object* v_x_6088_, lean_object* v_x_6089_){
_start:
{
lean_object* v___x_6090_; 
v___x_6090_ = l_Prod_repr___at___00Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2_spec__2___redArg(v_x_6088_);
return v___x_6090_;
}
}
LEAN_EXPORT lean_object* l_Prod_repr___at___00Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2_spec__2___boxed(lean_object* v_x_6091_, lean_object* v_x_6092_){
_start:
{
lean_object* v_res_6093_; 
v_res_6093_ = l_Prod_repr___at___00Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2_spec__2(v_x_6091_, v_x_6092_);
lean_dec(v_x_6092_);
return v_res_6093_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__0(size_t v_sz_6094_, size_t v_i_6095_, lean_object* v_bs_6096_){
_start:
{
uint8_t v___x_6097_; 
v___x_6097_ = lean_usize_dec_lt(v_i_6095_, v_sz_6094_);
if (v___x_6097_ == 0)
{
return v_bs_6096_;
}
else
{
lean_object* v_v_6098_; lean_object* v_toSignature_6099_; lean_object* v_name_6100_; lean_object* v___x_6101_; lean_object* v_bs_x27_6102_; size_t v___x_6103_; size_t v___x_6104_; lean_object* v___x_6105_; 
v_v_6098_ = lean_array_uget_borrowed(v_bs_6096_, v_i_6095_);
v_toSignature_6099_ = lean_ctor_get(v_v_6098_, 0);
v_name_6100_ = lean_ctor_get(v_toSignature_6099_, 0);
lean_inc(v_name_6100_);
v___x_6101_ = lean_unsigned_to_nat(0u);
v_bs_x27_6102_ = lean_array_uset(v_bs_6096_, v_i_6095_, v___x_6101_);
v___x_6103_ = ((size_t)1ULL);
v___x_6104_ = lean_usize_add(v_i_6095_, v___x_6103_);
v___x_6105_ = lean_array_uset(v_bs_x27_6102_, v_i_6095_, v_name_6100_);
v_i_6095_ = v___x_6104_;
v_bs_6096_ = v___x_6105_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__0___boxed(lean_object* v_sz_6107_, lean_object* v_i_6108_, lean_object* v_bs_6109_){
_start:
{
size_t v_sz_boxed_6110_; size_t v_i_boxed_6111_; lean_object* v_res_6112_; 
v_sz_boxed_6110_ = lean_unbox_usize(v_sz_6107_);
lean_dec(v_sz_6107_);
v_i_boxed_6111_ = lean_unbox_usize(v_i_6108_);
lean_dec(v_i_6108_);
v_res_6112_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__0(v_sz_boxed_6110_, v_i_boxed_6111_, v_bs_6109_);
return v_res_6112_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__1(lean_object* v_a_6113_, lean_object* v_a_6114_){
_start:
{
if (!lean_is_scalar(v_a_6113_))
{
lean_object* v_head_6116_; lean_object* v_tail_6117_; lean_object* v___x_6119_; uint8_t v_isShared_6120_; uint8_t v_isSharedCheck_6126_; 
v_head_6116_ = lean_ctor_get(v_a_6113_, 0);
v_tail_6117_ = lean_ctor_get(v_a_6113_, 1);
v_isSharedCheck_6126_ = !lean_is_exclusive(v_a_6113_);
if (v_isSharedCheck_6126_ == 0)
{
v___x_6119_ = v_a_6113_;
v_isShared_6120_ = v_isSharedCheck_6126_;
goto v_resetjp_6118_;
}
else
{
lean_inc(v_tail_6117_);
lean_inc(v_head_6116_);
lean_dec(v_a_6113_);
v___x_6119_ = lean_box(0);
v_isShared_6120_ = v_isSharedCheck_6126_;
goto v_resetjp_6118_;
}
v_resetjp_6118_:
{
lean_object* v___x_6121_; lean_object* v___x_6123_; 
v___x_6121_ = l_Lean_MessageData_ofName(v_head_6116_);
if (v_isShared_6120_ == 0)
{
lean_ctor_set(v___x_6119_, 1, v_a_6114_);
lean_ctor_set(v___x_6119_, 0, v___x_6121_);
v___x_6123_ = v___x_6119_;
goto v_reusejp_6122_;
}
else
{
lean_object* v_reuseFailAlloc_6125_; 
v_reuseFailAlloc_6125_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6125_, 0, v___x_6121_);
lean_ctor_set(v_reuseFailAlloc_6125_, 1, v_a_6114_);
v___x_6123_ = v_reuseFailAlloc_6125_;
goto v_reusejp_6122_;
}
v_reusejp_6122_:
{
v_a_6113_ = v_tail_6117_;
v_a_6114_ = v___x_6123_;
goto _start;
}
}
}
else
{
lean_object* v___x_6115_; 
v___x_6115_ = l_List_reverse___redArg(v_a_6114_);
return v___x_6115_;
}
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Decl_elimDeadBranches___lam__0___closed__1(void){
_start:
{
lean_object* v___x_6128_; lean_object* v___x_6129_; 
v___x_6128_ = ((lean_object*)(l_Lean_Compiler_LCNF_Decl_elimDeadBranches___lam__0___closed__0));
v___x_6129_ = l_Lean_stringToMessageData(v___x_6128_);
return v___x_6129_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Decl_elimDeadBranches___lam__0(lean_object* v___y_6130_, lean_object* v_x_6131_, lean_object* v___y_6132_, lean_object* v___y_6133_, lean_object* v___y_6134_, lean_object* v___y_6135_, lean_object* v___y_6136_, lean_object* v___y_6137_){
_start:
{
lean_object* v___x_6139_; size_t v_sz_6140_; size_t v___x_6141_; lean_object* v___x_6142_; lean_object* v___x_6143_; lean_object* v___x_6144_; lean_object* v___x_6145_; lean_object* v___x_6146_; lean_object* v___x_6147_; lean_object* v___x_6148_; 
v___x_6139_ = lean_obj_once(&l_Lean_Compiler_LCNF_Decl_elimDeadBranches___lam__0___closed__1, &l_Lean_Compiler_LCNF_Decl_elimDeadBranches___lam__0___closed__1_once, _init_l_Lean_Compiler_LCNF_Decl_elimDeadBranches___lam__0___closed__1);
v_sz_6140_ = lean_array_size(v___y_6130_);
v___x_6141_ = ((size_t)0ULL);
v___x_6142_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__0(v_sz_6140_, v___x_6141_, v___y_6130_);
v___x_6143_ = lean_array_to_list(v___x_6142_);
v___x_6144_ = lean_box(0);
v___x_6145_ = l_List_mapTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__1(v___x_6143_, v___x_6144_);
v___x_6146_ = l_Lean_MessageData_ofList(v___x_6145_);
v___x_6147_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_6147_, 0, v___x_6139_);
lean_ctor_set(v___x_6147_, 1, v___x_6146_);
v___x_6148_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6148_, 0, v___x_6147_);
return v___x_6148_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Decl_elimDeadBranches___lam__0___boxed(lean_object* v___y_6149_, lean_object* v_x_6150_, lean_object* v___y_6151_, lean_object* v___y_6152_, lean_object* v___y_6153_, lean_object* v___y_6154_, lean_object* v___y_6155_, lean_object* v___y_6156_, lean_object* v___y_6157_){
_start:
{
lean_object* v_res_6158_; 
v_res_6158_ = l_Lean_Compiler_LCNF_Decl_elimDeadBranches___lam__0(v___y_6149_, v_x_6150_, v___y_6151_, v___y_6152_, v___y_6153_, v___y_6154_, v___y_6155_, v___y_6156_);
lean_dec(v___y_6156_);
lean_dec_ref(v___y_6155_);
lean_dec(v___y_6154_);
lean_dec_ref(v___y_6153_);
lean_dec(v___y_6152_);
lean_dec_ref(v___y_6151_);
lean_dec_ref(v_x_6150_);
return v_res_6158_;
}
}
static lean_object* _init_l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_6159_; 
v___x_6159_ = l_Lean_Compiler_LCNF_instInhabitedDecl_default___redArg();
return v___x_6159_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__2___redArg(lean_object* v___y_6160_, lean_object* v_n_6161_, lean_object* v_j_6162_, lean_object* v_a_6163_){
_start:
{
lean_object* v_zero_6164_; uint8_t v_isZero_6165_; 
v_zero_6164_ = lean_unsigned_to_nat(0u);
v_isZero_6165_ = lean_nat_dec_eq(v_j_6162_, v_zero_6164_);
if (v_isZero_6165_ == 1)
{
lean_dec(v_j_6162_);
return v_a_6163_;
}
else
{
lean_object* v___x_6166_; lean_object* v___x_6167_; lean_object* v___x_6168_; lean_object* v_toSignature_6169_; uint8_t v_safe_6170_; lean_object* v_one_6171_; lean_object* v_n_6172_; 
v___x_6166_ = lean_nat_sub(v_n_6161_, v_j_6162_);
v___x_6167_ = lean_obj_once(&l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__2___redArg___closed__0, &l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__2___redArg___closed__0_once, _init_l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__2___redArg___closed__0);
v___x_6168_ = lean_array_get_borrowed(v___x_6167_, v___y_6160_, v___x_6166_);
lean_dec(v___x_6166_);
v_toSignature_6169_ = lean_ctor_get(v___x_6168_, 0);
v_safe_6170_ = lean_ctor_get_uint8(v_toSignature_6169_, sizeof(void*)*4);
v_one_6171_ = lean_unsigned_to_nat(1u);
v_n_6172_ = lean_nat_sub(v_j_6162_, v_one_6171_);
lean_dec(v_j_6162_);
if (v_safe_6170_ == 0)
{
lean_object* v___x_6173_; lean_object* v___x_6174_; 
v___x_6173_ = lean_box(1);
v___x_6174_ = lean_array_push(v_a_6163_, v___x_6173_);
v_j_6162_ = v_n_6172_;
v_a_6163_ = v___x_6174_;
goto _start;
}
else
{
lean_object* v___x_6176_; lean_object* v___x_6177_; 
v___x_6176_ = lean_box(0);
v___x_6177_ = lean_array_push(v_a_6163_, v___x_6176_);
v_j_6162_ = v_n_6172_;
v_a_6163_ = v___x_6177_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__2___redArg___boxed(lean_object* v___y_6179_, lean_object* v_n_6180_, lean_object* v_j_6181_, lean_object* v_a_6182_){
_start:
{
lean_object* v_res_6183_; 
v_res_6183_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__2___redArg(v___y_6179_, v_n_6180_, v_j_6181_, v_a_6182_);
lean_dec(v_n_6180_);
lean_dec_ref(v___y_6179_);
return v_res_6183_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__4___redArg(lean_object* v___x_6184_, size_t v_sz_6185_, size_t v_i_6186_, lean_object* v_bs_6187_, lean_object* v___y_6188_, lean_object* v___y_6189_, lean_object* v___y_6190_, lean_object* v___y_6191_){
_start:
{
uint8_t v___x_6193_; 
v___x_6193_ = lean_usize_dec_lt(v_i_6186_, v_sz_6185_);
if (v___x_6193_ == 0)
{
lean_object* v___x_6194_; 
v___x_6194_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6194_, 0, v_bs_6187_);
return v___x_6194_;
}
else
{
lean_object* v_v_6195_; lean_object* v_toSignature_6196_; uint8_t v_safe_6197_; lean_object* v___x_6198_; lean_object* v_bs_x27_6199_; lean_object* v_a_6201_; 
v_v_6195_ = lean_array_uget(v_bs_6187_, v_i_6186_);
v_toSignature_6196_ = lean_ctor_get(v_v_6195_, 0);
v_safe_6197_ = lean_ctor_get_uint8(v_toSignature_6196_, sizeof(void*)*4);
v___x_6198_ = lean_unsigned_to_nat(0u);
v_bs_x27_6199_ = lean_array_uset(v_bs_6187_, v_i_6186_, v___x_6198_);
if (v_safe_6197_ == 0)
{
v_a_6201_ = v_v_6195_;
goto v___jp_6200_;
}
else
{
lean_object* v___x_6206_; lean_object* v___x_6207_; lean_object* v___x_6208_; lean_object* v___x_6209_; 
v___x_6206_ = lean_obj_once(&l_Lean_Compiler_LCNF_UnreachableBranches_getAssignment___redArg___closed__0, &l_Lean_Compiler_LCNF_UnreachableBranches_getAssignment___redArg___closed__0_once, _init_l_Lean_Compiler_LCNF_UnreachableBranches_getAssignment___redArg___closed__0);
v___x_6207_ = lean_usize_to_nat(v_i_6186_);
v___x_6208_ = lean_array_get_borrowed(v___x_6206_, v___x_6184_, v___x_6207_);
lean_dec(v___x_6207_);
lean_inc(v___x_6208_);
v___x_6209_ = l_Lean_Compiler_LCNF_UnreachableBranches_elimDead(v___x_6208_, v_v_6195_, v___y_6188_, v___y_6189_, v___y_6190_, v___y_6191_);
if (lean_ptr_tag(v___x_6209_) == 0)
{
lean_object* v_a_6210_; 
v_a_6210_ = lean_ctor_get(v___x_6209_, 0);
lean_inc(v_a_6210_);
lean_dec_ref_known(v___x_6209_, 1);
v_a_6201_ = v_a_6210_;
goto v___jp_6200_;
}
else
{
lean_object* v_a_6211_; lean_object* v___x_6213_; uint8_t v_isShared_6214_; uint8_t v_isSharedCheck_6218_; 
lean_dec_ref(v_bs_x27_6199_);
v_a_6211_ = lean_ctor_get(v___x_6209_, 0);
v_isSharedCheck_6218_ = !lean_is_exclusive(v___x_6209_);
if (v_isSharedCheck_6218_ == 0)
{
v___x_6213_ = v___x_6209_;
v_isShared_6214_ = v_isSharedCheck_6218_;
goto v_resetjp_6212_;
}
else
{
lean_inc(v_a_6211_);
lean_dec(v___x_6209_);
v___x_6213_ = lean_box(0);
v_isShared_6214_ = v_isSharedCheck_6218_;
goto v_resetjp_6212_;
}
v_resetjp_6212_:
{
lean_object* v___x_6216_; 
if (v_isShared_6214_ == 0)
{
v___x_6216_ = v___x_6213_;
goto v_reusejp_6215_;
}
else
{
lean_object* v_reuseFailAlloc_6217_; 
v_reuseFailAlloc_6217_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6217_, 0, v_a_6211_);
v___x_6216_ = v_reuseFailAlloc_6217_;
goto v_reusejp_6215_;
}
v_reusejp_6215_:
{
return v___x_6216_;
}
}
}
}
v___jp_6200_:
{
size_t v___x_6202_; size_t v___x_6203_; lean_object* v___x_6204_; 
v___x_6202_ = ((size_t)1ULL);
v___x_6203_ = lean_usize_add(v_i_6186_, v___x_6202_);
v___x_6204_ = lean_array_uset(v_bs_x27_6199_, v_i_6186_, v_a_6201_);
v_i_6186_ = v___x_6203_;
v_bs_6187_ = v___x_6204_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__4___redArg___boxed(lean_object* v___x_6219_, lean_object* v_sz_6220_, lean_object* v_i_6221_, lean_object* v_bs_6222_, lean_object* v___y_6223_, lean_object* v___y_6224_, lean_object* v___y_6225_, lean_object* v___y_6226_, lean_object* v___y_6227_){
_start:
{
size_t v_sz_boxed_6228_; size_t v_i_boxed_6229_; lean_object* v_res_6230_; 
v_sz_boxed_6228_ = lean_unbox_usize(v_sz_6220_);
lean_dec(v_sz_6220_);
v_i_boxed_6229_ = lean_unbox_usize(v_i_6221_);
lean_dec(v_i_6221_);
v_res_6230_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__4___redArg(v___x_6219_, v_sz_boxed_6228_, v_i_boxed_6229_, v_bs_6222_, v___y_6223_, v___y_6224_, v___y_6225_, v___y_6226_);
lean_dec(v___y_6226_);
lean_dec_ref(v___y_6225_);
lean_dec(v___y_6224_);
lean_dec_ref(v___y_6223_);
lean_dec_ref(v___x_6219_);
return v_res_6230_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5_spec__5___redArg(lean_object* v_hi_6233_, lean_object* v_pivot_6234_, lean_object* v_as_6235_, lean_object* v_i_6236_, lean_object* v_k_6237_){
_start:
{
uint8_t v___x_6238_; 
v___x_6238_ = lean_nat_dec_lt(v_k_6237_, v_hi_6233_);
if (v___x_6238_ == 0)
{
lean_object* v___x_6239_; lean_object* v___x_6240_; 
lean_dec(v_k_6237_);
lean_dec_ref(v_pivot_6234_);
v___x_6239_ = lean_array_fswap(v_as_6235_, v_i_6236_, v_hi_6233_);
v___x_6240_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6240_, 0, v_i_6236_);
lean_ctor_set(v___x_6240_, 1, v___x_6239_);
return v___x_6240_;
}
else
{
lean_object* v___x_6241_; lean_object* v_toSignature_6242_; lean_object* v_toSignature_6243_; lean_object* v_name_6244_; lean_object* v_name_6245_; uint8_t v___x_6246_; lean_object* v___x_6247_; lean_object* v___x_6248_; lean_object* v___x_6249_; lean_object* v___x_6250_; lean_object* v___x_6251_; lean_object* v___x_6252_; lean_object* v___x_6253_; lean_object* v___x_6254_; lean_object* v___x_6255_; uint8_t v___x_6256_; 
v___x_6241_ = lean_array_fget_borrowed(v_as_6235_, v_k_6237_);
v_toSignature_6242_ = lean_ctor_get(v___x_6241_, 0);
v_toSignature_6243_ = lean_ctor_get(v_pivot_6234_, 0);
v_name_6244_ = lean_ctor_get(v_toSignature_6242_, 0);
v_name_6245_ = lean_ctor_get(v_toSignature_6243_, 0);
v___x_6246_ = 0;
v___x_6247_ = l_Lean_Compiler_LCNF_Decl_size(v___x_6246_, v___x_6241_);
v___x_6248_ = lean_alloc_closure((void*)(l_instDecidableEqNat___boxed), 2, 0);
v___x_6249_ = ((lean_object*)(l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5_spec__5___redArg___closed__0));
v___x_6250_ = ((lean_object*)(l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5_spec__5___redArg___closed__1));
lean_inc(v_name_6244_);
v___x_6251_ = l_Lean_Name_toString(v_name_6244_, v___x_6238_);
v___x_6252_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6252_, 0, v___x_6247_);
lean_ctor_set(v___x_6252_, 1, v___x_6251_);
v___x_6253_ = l_Lean_Compiler_LCNF_Decl_size(v___x_6246_, v_pivot_6234_);
lean_inc(v_name_6245_);
v___x_6254_ = l_Lean_Name_toString(v_name_6245_, v___x_6238_);
v___x_6255_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6255_, 0, v___x_6253_);
lean_ctor_set(v___x_6255_, 1, v___x_6254_);
v___x_6256_ = l_Prod_Lex_instDecidableRelOfDecidableEq___redArg(v___x_6248_, v___x_6249_, v___x_6250_, v___x_6252_, v___x_6255_);
if (v___x_6256_ == 0)
{
lean_object* v___x_6257_; lean_object* v___x_6258_; 
v___x_6257_ = lean_unsigned_to_nat(1u);
v___x_6258_ = lean_nat_add(v_k_6237_, v___x_6257_);
lean_dec(v_k_6237_);
v_k_6237_ = v___x_6258_;
goto _start;
}
else
{
lean_object* v___x_6260_; lean_object* v___x_6261_; lean_object* v___x_6262_; lean_object* v___x_6263_; 
v___x_6260_ = lean_array_fswap(v_as_6235_, v_i_6236_, v_k_6237_);
v___x_6261_ = lean_unsigned_to_nat(1u);
v___x_6262_ = lean_nat_add(v_i_6236_, v___x_6261_);
lean_dec(v_i_6236_);
v___x_6263_ = lean_nat_add(v_k_6237_, v___x_6261_);
lean_dec(v_k_6237_);
v_as_6235_ = v___x_6260_;
v_i_6236_ = v___x_6262_;
v_k_6237_ = v___x_6263_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5_spec__5___redArg___boxed(lean_object* v_hi_6265_, lean_object* v_pivot_6266_, lean_object* v_as_6267_, lean_object* v_i_6268_, lean_object* v_k_6269_){
_start:
{
lean_object* v_res_6270_; 
v_res_6270_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5_spec__5___redArg(v_hi_6265_, v_pivot_6266_, v_as_6267_, v_i_6268_, v_k_6269_);
lean_dec(v_hi_6265_);
return v_res_6270_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5___redArg___lam__0(uint8_t v___x_6271_, lean_object* v_l_6272_, lean_object* v_r_6273_){
_start:
{
lean_object* v_toSignature_6274_; lean_object* v_toSignature_6275_; lean_object* v_name_6276_; lean_object* v_name_6277_; uint8_t v___x_6278_; lean_object* v___x_6279_; lean_object* v___x_6280_; lean_object* v___x_6281_; lean_object* v___x_6282_; lean_object* v___x_6283_; lean_object* v___x_6284_; lean_object* v___x_6285_; lean_object* v___x_6286_; lean_object* v___x_6287_; uint8_t v___x_6288_; 
v_toSignature_6274_ = lean_ctor_get(v_l_6272_, 0);
v_toSignature_6275_ = lean_ctor_get(v_r_6273_, 0);
v_name_6276_ = lean_ctor_get(v_toSignature_6274_, 0);
lean_inc(v_name_6276_);
v_name_6277_ = lean_ctor_get(v_toSignature_6275_, 0);
lean_inc(v_name_6277_);
v___x_6278_ = 0;
v___x_6279_ = l_Lean_Compiler_LCNF_Decl_size(v___x_6278_, v_l_6272_);
lean_dec_ref(v_l_6272_);
v___x_6280_ = lean_alloc_closure((void*)(l_instDecidableEqNat___boxed), 2, 0);
v___x_6281_ = ((lean_object*)(l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5_spec__5___redArg___closed__0));
v___x_6282_ = ((lean_object*)(l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5_spec__5___redArg___closed__1));
v___x_6283_ = l_Lean_Name_toString(v_name_6276_, v___x_6271_);
v___x_6284_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6284_, 0, v___x_6279_);
lean_ctor_set(v___x_6284_, 1, v___x_6283_);
v___x_6285_ = l_Lean_Compiler_LCNF_Decl_size(v___x_6278_, v_r_6273_);
lean_dec_ref(v_r_6273_);
v___x_6286_ = l_Lean_Name_toString(v_name_6277_, v___x_6271_);
v___x_6287_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6287_, 0, v___x_6285_);
lean_ctor_set(v___x_6287_, 1, v___x_6286_);
v___x_6288_ = l_Prod_Lex_instDecidableRelOfDecidableEq___redArg(v___x_6280_, v___x_6281_, v___x_6282_, v___x_6284_, v___x_6287_);
return v___x_6288_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5___redArg___lam__0___boxed(lean_object* v___x_6289_, lean_object* v_l_6290_, lean_object* v_r_6291_){
_start:
{
uint8_t v___x_11799__boxed_6292_; uint8_t v_res_6293_; lean_object* v_r_6294_; 
v___x_11799__boxed_6292_ = lean_unbox(v___x_6289_);
v_res_6293_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5___redArg___lam__0(v___x_11799__boxed_6292_, v_l_6290_, v_r_6291_);
v_r_6294_ = lean_box(v_res_6293_);
return v_r_6294_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5___redArg(lean_object* v_n_6295_, lean_object* v_as_6296_, lean_object* v_lo_6297_, lean_object* v_hi_6298_){
_start:
{
lean_object* v___y_6300_; uint8_t v___x_6310_; 
v___x_6310_ = lean_nat_dec_lt(v_lo_6297_, v_hi_6298_);
if (v___x_6310_ == 0)
{
lean_dec(v_lo_6297_);
return v_as_6296_;
}
else
{
lean_object* v___x_6311_; lean_object* v___x_6312_; lean_object* v_mid_6313_; lean_object* v___y_6315_; lean_object* v___y_6321_; lean_object* v___x_6326_; lean_object* v___x_6327_; uint8_t v___x_6328_; 
v___x_6311_ = lean_nat_add(v_lo_6297_, v_hi_6298_);
v___x_6312_ = lean_unsigned_to_nat(1u);
v_mid_6313_ = lean_nat_shiftr(v___x_6311_, v___x_6312_);
lean_dec(v___x_6311_);
v___x_6326_ = lean_array_fget_borrowed(v_as_6296_, v_mid_6313_);
v___x_6327_ = lean_array_fget_borrowed(v_as_6296_, v_lo_6297_);
lean_inc(v___x_6327_);
lean_inc(v___x_6326_);
v___x_6328_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5___redArg___lam__0(v___x_6310_, v___x_6326_, v___x_6327_);
if (v___x_6328_ == 0)
{
v___y_6321_ = v_as_6296_;
goto v___jp_6320_;
}
else
{
lean_object* v___x_6329_; 
v___x_6329_ = lean_array_fswap(v_as_6296_, v_lo_6297_, v_mid_6313_);
v___y_6321_ = v___x_6329_;
goto v___jp_6320_;
}
v___jp_6314_:
{
lean_object* v___x_6316_; lean_object* v___x_6317_; uint8_t v___x_6318_; 
v___x_6316_ = lean_array_fget_borrowed(v___y_6315_, v_mid_6313_);
v___x_6317_ = lean_array_fget_borrowed(v___y_6315_, v_hi_6298_);
lean_inc(v___x_6317_);
lean_inc(v___x_6316_);
v___x_6318_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5___redArg___lam__0(v___x_6310_, v___x_6316_, v___x_6317_);
if (v___x_6318_ == 0)
{
lean_dec(v_mid_6313_);
v___y_6300_ = v___y_6315_;
goto v___jp_6299_;
}
else
{
lean_object* v___x_6319_; 
v___x_6319_ = lean_array_fswap(v___y_6315_, v_mid_6313_, v_hi_6298_);
lean_dec(v_mid_6313_);
v___y_6300_ = v___x_6319_;
goto v___jp_6299_;
}
}
v___jp_6320_:
{
lean_object* v___x_6322_; lean_object* v___x_6323_; uint8_t v___x_6324_; 
v___x_6322_ = lean_array_fget_borrowed(v___y_6321_, v_hi_6298_);
v___x_6323_ = lean_array_fget_borrowed(v___y_6321_, v_lo_6297_);
lean_inc(v___x_6323_);
lean_inc(v___x_6322_);
v___x_6324_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5___redArg___lam__0(v___x_6310_, v___x_6322_, v___x_6323_);
if (v___x_6324_ == 0)
{
v___y_6315_ = v___y_6321_;
goto v___jp_6314_;
}
else
{
lean_object* v___x_6325_; 
v___x_6325_ = lean_array_fswap(v___y_6321_, v_lo_6297_, v_hi_6298_);
v___y_6315_ = v___x_6325_;
goto v___jp_6314_;
}
}
}
v___jp_6299_:
{
lean_object* v_pivot_6301_; lean_object* v___x_6302_; lean_object* v_fst_6303_; lean_object* v_snd_6304_; uint8_t v___x_6305_; 
v_pivot_6301_ = lean_array_fget(v___y_6300_, v_hi_6298_);
lean_inc_n(v_lo_6297_, 2);
v___x_6302_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5_spec__5___redArg(v_hi_6298_, v_pivot_6301_, v___y_6300_, v_lo_6297_, v_lo_6297_);
v_fst_6303_ = lean_ctor_get(v___x_6302_, 0);
lean_inc(v_fst_6303_);
v_snd_6304_ = lean_ctor_get(v___x_6302_, 1);
lean_inc(v_snd_6304_);
lean_dec_ref(v___x_6302_);
v___x_6305_ = lean_nat_dec_le(v_hi_6298_, v_fst_6303_);
if (v___x_6305_ == 0)
{
lean_object* v___x_6306_; lean_object* v___x_6307_; lean_object* v___x_6308_; 
v___x_6306_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5___redArg(v_n_6295_, v_snd_6304_, v_lo_6297_, v_fst_6303_);
v___x_6307_ = lean_unsigned_to_nat(1u);
v___x_6308_ = lean_nat_add(v_fst_6303_, v___x_6307_);
lean_dec(v_fst_6303_);
v_as_6296_ = v___x_6306_;
v_lo_6297_ = v___x_6308_;
goto _start;
}
else
{
lean_dec(v_fst_6303_);
lean_dec(v_lo_6297_);
return v_snd_6304_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5___redArg___boxed(lean_object* v_n_6330_, lean_object* v_as_6331_, lean_object* v_lo_6332_, lean_object* v_hi_6333_){
_start:
{
lean_object* v_res_6334_; 
v_res_6334_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5___redArg(v_n_6330_, v_as_6331_, v_lo_6332_, v_hi_6333_);
lean_dec(v_hi_6333_);
lean_dec(v_n_6330_);
return v_res_6334_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__3___redArg(lean_object* v___y_6335_, lean_object* v___x_6336_, lean_object* v_n_6337_, lean_object* v_j_6338_, lean_object* v_a_6339_){
_start:
{
lean_object* v_zero_6340_; uint8_t v_isZero_6341_; 
v_zero_6340_ = lean_unsigned_to_nat(0u);
v_isZero_6341_ = lean_nat_dec_eq(v_j_6338_, v_zero_6340_);
if (v_isZero_6341_ == 1)
{
lean_dec(v_j_6338_);
return v_a_6339_;
}
else
{
lean_object* v___x_6342_; lean_object* v___x_6343_; lean_object* v_toSignature_6344_; lean_object* v_name_6345_; lean_object* v___x_6346_; lean_object* v_one_6347_; lean_object* v_n_6348_; lean_object* v___x_6349_; lean_object* v___x_6350_; 
v___x_6342_ = lean_nat_sub(v_n_6337_, v_j_6338_);
v___x_6343_ = lean_array_fget_borrowed(v___y_6335_, v___x_6342_);
v_toSignature_6344_ = lean_ctor_get(v___x_6343_, 0);
v_name_6345_ = lean_ctor_get(v_toSignature_6344_, 0);
v___x_6346_ = lean_box(0);
v_one_6347_ = lean_unsigned_to_nat(1u);
v_n_6348_ = lean_nat_sub(v_j_6338_, v_one_6347_);
lean_dec(v_j_6338_);
v___x_6349_ = lean_array_get_borrowed(v___x_6346_, v___x_6336_, v___x_6342_);
lean_dec(v___x_6342_);
lean_inc(v___x_6349_);
lean_inc(v_name_6345_);
v___x_6350_ = l_Lean_Compiler_LCNF_UnreachableBranches_addFunctionSummary(v_a_6339_, v_name_6345_, v___x_6349_);
v_j_6338_ = v_n_6348_;
v_a_6339_ = v___x_6350_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__3___redArg___boxed(lean_object* v___y_6352_, lean_object* v___x_6353_, lean_object* v_n_6354_, lean_object* v_j_6355_, lean_object* v_a_6356_){
_start:
{
lean_object* v_res_6357_; 
v_res_6357_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__3___redArg(v___y_6352_, v___x_6353_, v_n_6354_, v_j_6355_, v_a_6356_);
lean_dec(v_n_6354_);
lean_dec_ref(v___x_6353_);
lean_dec_ref(v___y_6352_);
return v_res_6357_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Decl_elimDeadBranches___closed__0(void){
_start:
{
lean_object* v___x_6358_; lean_object* v___x_6359_; 
v___x_6358_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__3___closed__0_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__3___closed__0_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__3___closed__0_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_);
v___x_6359_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6359_, 0, v___x_6358_);
return v___x_6359_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Decl_elimDeadBranches___closed__1(void){
_start:
{
lean_object* v___x_6360_; lean_object* v___x_6361_; 
v___x_6360_ = lean_obj_once(&l_Lean_Compiler_LCNF_Decl_elimDeadBranches___closed__0, &l_Lean_Compiler_LCNF_Decl_elimDeadBranches___closed__0_once, _init_l_Lean_Compiler_LCNF_Decl_elimDeadBranches___closed__0);
v___x_6361_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6361_, 0, v___x_6360_);
lean_ctor_set(v___x_6361_, 1, v___x_6360_);
return v___x_6361_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Decl_elimDeadBranches(lean_object* v_decls_6364_, lean_object* v_a_6365_, lean_object* v_a_6366_, lean_object* v_a_6367_, lean_object* v_a_6368_){
_start:
{
size_t v___y_6371_; lean_object* v___y_6372_; lean_object* v___y_6373_; size_t v___y_6374_; lean_object* v___y_6375_; lean_object* v___y_6376_; lean_object* v___y_6411_; lean_object* v___y_6412_; size_t v___y_6413_; uint8_t v___y_6414_; uint8_t v___y_6415_; lean_object* v___y_6416_; lean_object* v___y_6417_; lean_object* v___y_6418_; lean_object* v___y_6419_; lean_object* v___y_6420_; size_t v___y_6421_; lean_object* v___y_6422_; lean_object* v___y_6423_; lean_object* v___y_6424_; lean_object* v_a_6425_; lean_object* v___y_6435_; lean_object* v___y_6436_; size_t v___y_6437_; uint8_t v___y_6438_; uint8_t v___y_6439_; lean_object* v___y_6440_; lean_object* v___y_6441_; lean_object* v___y_6442_; lean_object* v___y_6443_; lean_object* v___y_6444_; size_t v___y_6445_; lean_object* v___y_6446_; lean_object* v___y_6447_; lean_object* v___y_6448_; lean_object* v_a_6449_; lean_object* v___x_6461_; lean_object* v___y_6463_; lean_object* v___y_6464_; size_t v___y_6465_; uint8_t v___y_6466_; uint8_t v___y_6467_; lean_object* v___y_6468_; lean_object* v___y_6469_; lean_object* v___y_6470_; size_t v___y_6471_; lean_object* v___y_6472_; lean_object* v___y_6473_; lean_object* v___y_6474_; lean_object* v___y_6516_; lean_object* v___x_6540_; lean_object* v___y_6542_; lean_object* v___y_6543_; uint8_t v___x_6545_; 
v___x_6461_ = lean_unsigned_to_nat(0u);
v___x_6540_ = lean_array_get_size(v_decls_6364_);
v___x_6545_ = lean_nat_dec_eq(v___x_6540_, v___x_6461_);
if (v___x_6545_ == 0)
{
lean_object* v___x_6546_; lean_object* v___x_6547_; lean_object* v___y_6549_; uint8_t v___x_6551_; 
v___x_6546_ = lean_unsigned_to_nat(1u);
v___x_6547_ = lean_nat_sub(v___x_6540_, v___x_6546_);
v___x_6551_ = lean_nat_dec_le(v___x_6461_, v___x_6547_);
if (v___x_6551_ == 0)
{
lean_inc(v___x_6547_);
v___y_6549_ = v___x_6547_;
goto v___jp_6548_;
}
else
{
v___y_6549_ = v___x_6461_;
goto v___jp_6548_;
}
v___jp_6548_:
{
uint8_t v___x_6550_; 
v___x_6550_ = lean_nat_dec_le(v___y_6549_, v___x_6547_);
if (v___x_6550_ == 0)
{
lean_dec(v___x_6547_);
lean_inc(v___y_6549_);
v___y_6542_ = v___y_6549_;
v___y_6543_ = v___y_6549_;
goto v___jp_6541_;
}
else
{
v___y_6542_ = v___y_6549_;
v___y_6543_ = v___x_6547_;
goto v___jp_6541_;
}
}
}
else
{
v___y_6516_ = v_decls_6364_;
goto v___jp_6515_;
}
v___jp_6370_:
{
if (lean_ptr_tag(v___y_6376_) == 0)
{
lean_object* v___x_6377_; lean_object* v_assignments_6378_; lean_object* v_funVals_6379_; lean_object* v___x_6380_; lean_object* v_env_6381_; lean_object* v_nextMacroScope_6382_; lean_object* v_ngen_6383_; lean_object* v_auxDeclNGen_6384_; lean_object* v_traceState_6385_; lean_object* v_recordedDeps_6386_; lean_object* v_messages_6387_; lean_object* v_infoState_6388_; lean_object* v_snapshotTasks_6389_; lean_object* v___x_6391_; uint8_t v_isShared_6392_; uint8_t v_isSharedCheck_6400_; 
lean_dec_ref_known(v___y_6376_, 1);
v___x_6377_ = lean_st_ref_get(v___y_6375_);
lean_dec(v___y_6375_);
v_assignments_6378_ = lean_ctor_get(v___x_6377_, 0);
lean_inc_ref(v_assignments_6378_);
v_funVals_6379_ = lean_ctor_get(v___x_6377_, 1);
lean_inc_ref(v_funVals_6379_);
lean_dec(v___x_6377_);
v___x_6380_ = lean_st_ref_take(v_a_6368_);
v_env_6381_ = lean_ctor_get(v___x_6380_, 0);
v_nextMacroScope_6382_ = lean_ctor_get(v___x_6380_, 1);
v_ngen_6383_ = lean_ctor_get(v___x_6380_, 2);
v_auxDeclNGen_6384_ = lean_ctor_get(v___x_6380_, 3);
v_traceState_6385_ = lean_ctor_get(v___x_6380_, 4);
v_recordedDeps_6386_ = lean_ctor_get(v___x_6380_, 6);
v_messages_6387_ = lean_ctor_get(v___x_6380_, 7);
v_infoState_6388_ = lean_ctor_get(v___x_6380_, 8);
v_snapshotTasks_6389_ = lean_ctor_get(v___x_6380_, 9);
v_isSharedCheck_6400_ = !lean_is_exclusive(v___x_6380_);
if (v_isSharedCheck_6400_ == 0)
{
lean_object* v_unused_6401_; 
v_unused_6401_ = lean_ctor_get(v___x_6380_, 5);
lean_dec(v_unused_6401_);
v___x_6391_ = v___x_6380_;
v_isShared_6392_ = v_isSharedCheck_6400_;
goto v_resetjp_6390_;
}
else
{
lean_inc(v_snapshotTasks_6389_);
lean_inc(v_infoState_6388_);
lean_inc(v_messages_6387_);
lean_inc(v_recordedDeps_6386_);
lean_inc(v_traceState_6385_);
lean_inc(v_auxDeclNGen_6384_);
lean_inc(v_ngen_6383_);
lean_inc(v_nextMacroScope_6382_);
lean_inc(v_env_6381_);
lean_dec(v___x_6380_);
v___x_6391_ = lean_box(0);
v_isShared_6392_ = v_isSharedCheck_6400_;
goto v_resetjp_6390_;
}
v_resetjp_6390_:
{
lean_object* v___x_6393_; lean_object* v___x_6394_; lean_object* v___x_6396_; 
lean_inc(v___y_6372_);
v___x_6393_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__3___redArg(v___y_6373_, v_funVals_6379_, v___y_6372_, v___y_6372_, v_env_6381_);
lean_dec(v___y_6372_);
lean_dec_ref(v_funVals_6379_);
v___x_6394_ = lean_obj_once(&l_Lean_Compiler_LCNF_Decl_elimDeadBranches___closed__1, &l_Lean_Compiler_LCNF_Decl_elimDeadBranches___closed__1_once, _init_l_Lean_Compiler_LCNF_Decl_elimDeadBranches___closed__1);
if (v_isShared_6392_ == 0)
{
lean_ctor_set(v___x_6391_, 5, v___x_6394_);
lean_ctor_set(v___x_6391_, 0, v___x_6393_);
v___x_6396_ = v___x_6391_;
goto v_reusejp_6395_;
}
else
{
lean_object* v_reuseFailAlloc_6399_; 
v_reuseFailAlloc_6399_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_6399_, 0, v___x_6393_);
lean_ctor_set(v_reuseFailAlloc_6399_, 1, v_nextMacroScope_6382_);
lean_ctor_set(v_reuseFailAlloc_6399_, 2, v_ngen_6383_);
lean_ctor_set(v_reuseFailAlloc_6399_, 3, v_auxDeclNGen_6384_);
lean_ctor_set(v_reuseFailAlloc_6399_, 4, v_traceState_6385_);
lean_ctor_set(v_reuseFailAlloc_6399_, 5, v___x_6394_);
lean_ctor_set(v_reuseFailAlloc_6399_, 6, v_recordedDeps_6386_);
lean_ctor_set(v_reuseFailAlloc_6399_, 7, v_messages_6387_);
lean_ctor_set(v_reuseFailAlloc_6399_, 8, v_infoState_6388_);
lean_ctor_set(v_reuseFailAlloc_6399_, 9, v_snapshotTasks_6389_);
v___x_6396_ = v_reuseFailAlloc_6399_;
goto v_reusejp_6395_;
}
v_reusejp_6395_:
{
lean_object* v___x_6397_; lean_object* v___x_6398_; 
v___x_6397_ = lean_st_ref_put(v_a_6368_, v___x_6396_);
v___x_6398_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__4___redArg(v_assignments_6378_, v___y_6374_, v___y_6371_, v___y_6373_, v_a_6365_, v_a_6366_, v_a_6367_, v_a_6368_);
lean_dec_ref(v_assignments_6378_);
return v___x_6398_;
}
}
}
else
{
lean_object* v_a_6402_; lean_object* v___x_6404_; uint8_t v_isShared_6405_; uint8_t v_isSharedCheck_6409_; 
lean_dec(v___y_6375_);
lean_dec_ref(v___y_6373_);
lean_dec(v___y_6372_);
v_a_6402_ = lean_ctor_get(v___y_6376_, 0);
v_isSharedCheck_6409_ = !lean_is_exclusive(v___y_6376_);
if (v_isSharedCheck_6409_ == 0)
{
v___x_6404_ = v___y_6376_;
v_isShared_6405_ = v_isSharedCheck_6409_;
goto v_resetjp_6403_;
}
else
{
lean_inc(v_a_6402_);
lean_dec(v___y_6376_);
v___x_6404_ = lean_box(0);
v_isShared_6405_ = v_isSharedCheck_6409_;
goto v_resetjp_6403_;
}
v_resetjp_6403_:
{
lean_object* v___x_6407_; 
if (v_isShared_6405_ == 0)
{
v___x_6407_ = v___x_6404_;
goto v_reusejp_6406_;
}
else
{
lean_object* v_reuseFailAlloc_6408_; 
v_reuseFailAlloc_6408_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6408_, 0, v_a_6402_);
v___x_6407_ = v_reuseFailAlloc_6408_;
goto v_reusejp_6406_;
}
v_reusejp_6406_:
{
return v___x_6407_;
}
}
}
}
v___jp_6410_:
{
lean_object* v___x_6426_; double v___x_6427_; double v___x_6428_; lean_object* v___x_6429_; lean_object* v___x_6430_; lean_object* v___x_6431_; lean_object* v___x_6432_; lean_object* v___x_6433_; 
v___x_6426_ = lean_io_get_num_heartbeats();
v___x_6427_ = lean_float_of_nat(v___y_6418_);
lean_dec(v___y_6418_);
v___x_6428_ = lean_float_of_nat(v___x_6426_);
lean_dec(v___x_6426_);
v___x_6429_ = lean_box_float(v___x_6427_);
v___x_6430_ = lean_box_float(v___x_6428_);
v___x_6431_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6431_, 0, v___x_6429_);
lean_ctor_set(v___x_6431_, 1, v___x_6430_);
v___x_6432_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6432_, 0, v_a_6425_);
lean_ctor_set(v___x_6432_, 1, v___x_6431_);
lean_inc_ref(v___y_6422_);
lean_inc(v___y_6416_);
v___x_6433_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2(v___y_6416_, v___y_6415_, v___y_6422_, v___y_6419_, v___y_6414_, v___y_6420_, v___y_6411_, v___x_6432_, v___y_6423_, v___y_6424_, v_a_6365_, v_a_6366_, v_a_6367_, v_a_6368_);
lean_dec_ref(v___y_6423_);
v___y_6371_ = v___y_6413_;
v___y_6372_ = v___y_6412_;
v___y_6373_ = v___y_6417_;
v___y_6374_ = v___y_6421_;
v___y_6375_ = v___y_6424_;
v___y_6376_ = v___x_6433_;
goto v___jp_6370_;
}
v___jp_6434_:
{
lean_object* v___x_6450_; double v___x_6451_; double v___x_6452_; double v___x_6453_; double v___x_6454_; double v___x_6455_; lean_object* v___x_6456_; lean_object* v___x_6457_; lean_object* v___x_6458_; lean_object* v___x_6459_; lean_object* v___x_6460_; 
v___x_6450_ = lean_io_mono_nanos_now();
v___x_6451_ = lean_float_of_nat(v___y_6441_);
lean_dec(v___y_6441_);
v___x_6452_ = lean_float_of_bits(4741671816366391296ULL);
v___x_6453_ = lean_float_div(v___x_6451_, v___x_6452_);
v___x_6454_ = lean_float_of_nat(v___x_6450_);
lean_dec(v___x_6450_);
v___x_6455_ = lean_float_div(v___x_6454_, v___x_6452_);
v___x_6456_ = lean_box_float(v___x_6453_);
v___x_6457_ = lean_box_float(v___x_6455_);
v___x_6458_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6458_, 0, v___x_6456_);
lean_ctor_set(v___x_6458_, 1, v___x_6457_);
v___x_6459_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6459_, 0, v_a_6449_);
lean_ctor_set(v___x_6459_, 1, v___x_6458_);
lean_inc_ref(v___y_6446_);
lean_inc(v___y_6440_);
v___x_6460_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2(v___y_6440_, v___y_6439_, v___y_6446_, v___y_6443_, v___y_6438_, v___y_6444_, v___y_6435_, v___x_6459_, v___y_6447_, v___y_6448_, v_a_6365_, v_a_6366_, v_a_6367_, v_a_6368_);
lean_dec_ref(v___y_6447_);
v___y_6371_ = v___y_6437_;
v___y_6372_ = v___y_6436_;
v___y_6373_ = v___y_6442_;
v___y_6374_ = v___y_6445_;
v___y_6375_ = v___y_6448_;
v___y_6376_ = v___x_6460_;
goto v___jp_6370_;
}
v___jp_6462_:
{
lean_object* v___x_6475_; lean_object* v_a_6476_; lean_object* v___x_6477_; uint8_t v___x_6478_; 
v___x_6475_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0___redArg(v_a_6368_);
v_a_6476_ = lean_ctor_get(v___x_6475_, 0);
lean_inc(v_a_6476_);
lean_dec_ref(v___x_6475_);
v___x_6477_ = l_Lean_trace_profiler_useHeartbeats;
v___x_6478_ = l_Lean_Option_get___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__1(v___y_6470_, v___x_6477_);
if (v___x_6478_ == 0)
{
lean_object* v___x_6479_; lean_object* v___x_6480_; 
v___x_6479_ = lean_io_mono_nanos_now();
v___x_6480_ = l_Lean_Compiler_LCNF_UnreachableBranches_inferMain(v___x_6461_, v___y_6473_, v___y_6474_, v_a_6365_, v_a_6366_, v_a_6367_, v_a_6368_);
if (lean_ptr_tag(v___x_6480_) == 0)
{
lean_object* v_a_6481_; lean_object* v___x_6483_; uint8_t v_isShared_6484_; uint8_t v_isSharedCheck_6488_; 
v_a_6481_ = lean_ctor_get(v___x_6480_, 0);
v_isSharedCheck_6488_ = !lean_is_exclusive(v___x_6480_);
if (v_isSharedCheck_6488_ == 0)
{
v___x_6483_ = v___x_6480_;
v_isShared_6484_ = v_isSharedCheck_6488_;
goto v_resetjp_6482_;
}
else
{
lean_inc(v_a_6481_);
lean_dec(v___x_6480_);
v___x_6483_ = lean_box(0);
v_isShared_6484_ = v_isSharedCheck_6488_;
goto v_resetjp_6482_;
}
v_resetjp_6482_:
{
lean_object* v___x_6486_; 
if (v_isShared_6484_ == 0)
{
lean_ctor_set_tag(v___x_6483_, 1);
v___x_6486_ = v___x_6483_;
goto v_reusejp_6485_;
}
else
{
lean_object* v_reuseFailAlloc_6487_; 
v_reuseFailAlloc_6487_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6487_, 0, v_a_6481_);
v___x_6486_ = v_reuseFailAlloc_6487_;
goto v_reusejp_6485_;
}
v_reusejp_6485_:
{
v___y_6435_ = v___y_6463_;
v___y_6436_ = v___y_6464_;
v___y_6437_ = v___y_6465_;
v___y_6438_ = v___y_6466_;
v___y_6439_ = v___y_6467_;
v___y_6440_ = v___y_6468_;
v___y_6441_ = v___x_6479_;
v___y_6442_ = v___y_6469_;
v___y_6443_ = v___y_6470_;
v___y_6444_ = v_a_6476_;
v___y_6445_ = v___y_6471_;
v___y_6446_ = v___y_6472_;
v___y_6447_ = v___y_6473_;
v___y_6448_ = v___y_6474_;
v_a_6449_ = v___x_6486_;
goto v___jp_6434_;
}
}
}
else
{
lean_object* v_a_6489_; lean_object* v___x_6491_; uint8_t v_isShared_6492_; uint8_t v_isSharedCheck_6496_; 
v_a_6489_ = lean_ctor_get(v___x_6480_, 0);
v_isSharedCheck_6496_ = !lean_is_exclusive(v___x_6480_);
if (v_isSharedCheck_6496_ == 0)
{
v___x_6491_ = v___x_6480_;
v_isShared_6492_ = v_isSharedCheck_6496_;
goto v_resetjp_6490_;
}
else
{
lean_inc(v_a_6489_);
lean_dec(v___x_6480_);
v___x_6491_ = lean_box(0);
v_isShared_6492_ = v_isSharedCheck_6496_;
goto v_resetjp_6490_;
}
v_resetjp_6490_:
{
lean_object* v___x_6494_; 
if (v_isShared_6492_ == 0)
{
lean_ctor_set_tag(v___x_6491_, 0);
v___x_6494_ = v___x_6491_;
goto v_reusejp_6493_;
}
else
{
lean_object* v_reuseFailAlloc_6495_; 
v_reuseFailAlloc_6495_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6495_, 0, v_a_6489_);
v___x_6494_ = v_reuseFailAlloc_6495_;
goto v_reusejp_6493_;
}
v_reusejp_6493_:
{
v___y_6435_ = v___y_6463_;
v___y_6436_ = v___y_6464_;
v___y_6437_ = v___y_6465_;
v___y_6438_ = v___y_6466_;
v___y_6439_ = v___y_6467_;
v___y_6440_ = v___y_6468_;
v___y_6441_ = v___x_6479_;
v___y_6442_ = v___y_6469_;
v___y_6443_ = v___y_6470_;
v___y_6444_ = v_a_6476_;
v___y_6445_ = v___y_6471_;
v___y_6446_ = v___y_6472_;
v___y_6447_ = v___y_6473_;
v___y_6448_ = v___y_6474_;
v_a_6449_ = v___x_6494_;
goto v___jp_6434_;
}
}
}
}
else
{
lean_object* v___x_6497_; lean_object* v___x_6498_; 
v___x_6497_ = lean_io_get_num_heartbeats();
v___x_6498_ = l_Lean_Compiler_LCNF_UnreachableBranches_inferMain(v___x_6461_, v___y_6473_, v___y_6474_, v_a_6365_, v_a_6366_, v_a_6367_, v_a_6368_);
if (lean_ptr_tag(v___x_6498_) == 0)
{
lean_object* v_a_6499_; lean_object* v___x_6501_; uint8_t v_isShared_6502_; uint8_t v_isSharedCheck_6506_; 
v_a_6499_ = lean_ctor_get(v___x_6498_, 0);
v_isSharedCheck_6506_ = !lean_is_exclusive(v___x_6498_);
if (v_isSharedCheck_6506_ == 0)
{
v___x_6501_ = v___x_6498_;
v_isShared_6502_ = v_isSharedCheck_6506_;
goto v_resetjp_6500_;
}
else
{
lean_inc(v_a_6499_);
lean_dec(v___x_6498_);
v___x_6501_ = lean_box(0);
v_isShared_6502_ = v_isSharedCheck_6506_;
goto v_resetjp_6500_;
}
v_resetjp_6500_:
{
lean_object* v___x_6504_; 
if (v_isShared_6502_ == 0)
{
lean_ctor_set_tag(v___x_6501_, 1);
v___x_6504_ = v___x_6501_;
goto v_reusejp_6503_;
}
else
{
lean_object* v_reuseFailAlloc_6505_; 
v_reuseFailAlloc_6505_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6505_, 0, v_a_6499_);
v___x_6504_ = v_reuseFailAlloc_6505_;
goto v_reusejp_6503_;
}
v_reusejp_6503_:
{
v___y_6411_ = v___y_6463_;
v___y_6412_ = v___y_6464_;
v___y_6413_ = v___y_6465_;
v___y_6414_ = v___y_6466_;
v___y_6415_ = v___y_6467_;
v___y_6416_ = v___y_6468_;
v___y_6417_ = v___y_6469_;
v___y_6418_ = v___x_6497_;
v___y_6419_ = v___y_6470_;
v___y_6420_ = v_a_6476_;
v___y_6421_ = v___y_6471_;
v___y_6422_ = v___y_6472_;
v___y_6423_ = v___y_6473_;
v___y_6424_ = v___y_6474_;
v_a_6425_ = v___x_6504_;
goto v___jp_6410_;
}
}
}
else
{
lean_object* v_a_6507_; lean_object* v___x_6509_; uint8_t v_isShared_6510_; uint8_t v_isSharedCheck_6514_; 
v_a_6507_ = lean_ctor_get(v___x_6498_, 0);
v_isSharedCheck_6514_ = !lean_is_exclusive(v___x_6498_);
if (v_isSharedCheck_6514_ == 0)
{
v___x_6509_ = v___x_6498_;
v_isShared_6510_ = v_isSharedCheck_6514_;
goto v_resetjp_6508_;
}
else
{
lean_inc(v_a_6507_);
lean_dec(v___x_6498_);
v___x_6509_ = lean_box(0);
v_isShared_6510_ = v_isSharedCheck_6514_;
goto v_resetjp_6508_;
}
v_resetjp_6508_:
{
lean_object* v___x_6512_; 
if (v_isShared_6510_ == 0)
{
lean_ctor_set_tag(v___x_6509_, 0);
v___x_6512_ = v___x_6509_;
goto v_reusejp_6511_;
}
else
{
lean_object* v_reuseFailAlloc_6513_; 
v_reuseFailAlloc_6513_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6513_, 0, v_a_6507_);
v___x_6512_ = v_reuseFailAlloc_6513_;
goto v_reusejp_6511_;
}
v_reusejp_6511_:
{
v___y_6411_ = v___y_6463_;
v___y_6412_ = v___y_6464_;
v___y_6413_ = v___y_6465_;
v___y_6414_ = v___y_6466_;
v___y_6415_ = v___y_6467_;
v___y_6416_ = v___y_6468_;
v___y_6417_ = v___y_6469_;
v___y_6418_ = v___x_6497_;
v___y_6419_ = v___y_6470_;
v___y_6420_ = v_a_6476_;
v___y_6421_ = v___y_6471_;
v___y_6422_ = v___y_6472_;
v___y_6423_ = v___y_6473_;
v___y_6424_ = v___y_6474_;
v_a_6425_ = v___x_6512_;
goto v___jp_6410_;
}
}
}
}
}
v___jp_6515_:
{
lean_object* v___f_6517_; size_t v_sz_6518_; size_t v___x_6519_; lean_object* v_assignments_6520_; lean_object* v___x_6521_; lean_object* v___x_6522_; lean_object* v_funVals_6523_; lean_object* v_ctx_6524_; lean_object* v_state_6525_; lean_object* v___x_6526_; uint8_t v___x_6527_; lean_object* v___x_6528_; lean_object* v___x_6529_; lean_object* v_toCold_6530_; lean_object* v_options_6531_; uint8_t v_hasTrace_6532_; 
lean_inc_ref_n(v___y_6516_, 3);
v___f_6517_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Decl_elimDeadBranches___lam__0___boxed), 9, 1);
lean_closure_set(v___f_6517_, 0, v___y_6516_);
v_sz_6518_ = lean_array_size(v___y_6516_);
v___x_6519_ = ((size_t)0ULL);
v_assignments_6520_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__0(v_sz_6518_, v___x_6519_, v___y_6516_);
v___x_6521_ = lean_array_get_size(v___y_6516_);
v___x_6522_ = ((lean_object*)(l_Lean_Compiler_LCNF_Decl_elimDeadBranches___closed__2));
v_funVals_6523_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__2___redArg(v___y_6516_, v___x_6521_, v___x_6521_, v___x_6522_);
v_ctx_6524_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_ctx_6524_, 0, v___y_6516_);
lean_ctor_set(v_ctx_6524_, 1, v___x_6461_);
v_state_6525_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_state_6525_, 0, v_assignments_6520_);
lean_ctor_set(v_state_6525_, 1, v_funVals_6523_);
v___x_6526_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__2));
v___x_6527_ = 1;
v___x_6528_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__3));
v___x_6529_ = lean_st_mk_ref(v_state_6525_);
v_toCold_6530_ = lean_ctor_get(v_a_6367_, 0);
v_options_6531_ = lean_ctor_get(v_toCold_6530_, 2);
v_hasTrace_6532_ = lean_ctor_get_uint8(v_options_6531_, sizeof(void*)*1);
if (v_hasTrace_6532_ == 0)
{
lean_object* v___x_6533_; 
lean_dec_ref(v___f_6517_);
v___x_6533_ = l_Lean_Compiler_LCNF_UnreachableBranches_inferMain(v___x_6461_, v_ctx_6524_, v___x_6529_, v_a_6365_, v_a_6366_, v_a_6367_, v_a_6368_);
lean_dec_ref_known(v_ctx_6524_, 2);
v___y_6371_ = v___x_6519_;
v___y_6372_ = v___x_6521_;
v___y_6373_ = v___y_6516_;
v___y_6374_ = v_sz_6518_;
v___y_6375_ = v___x_6529_;
v___y_6376_ = v___x_6533_;
goto v___jp_6370_;
}
else
{
lean_object* v_inheritedTraceOptions_6534_; lean_object* v___x_6535_; uint8_t v___x_6536_; 
v_inheritedTraceOptions_6534_ = lean_ctor_get(v_toCold_6530_, 11);
v___x_6535_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__6, &l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__6_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__6);
v___x_6536_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_6534_, v_options_6531_, v___x_6535_);
if (v___x_6536_ == 0)
{
lean_object* v___x_6537_; uint8_t v___x_6538_; 
v___x_6537_ = l_Lean_trace_profiler;
v___x_6538_ = l_Lean_Option_get___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__1(v_options_6531_, v___x_6537_);
if (v___x_6538_ == 0)
{
lean_object* v___x_6539_; 
lean_dec_ref(v___f_6517_);
v___x_6539_ = l_Lean_Compiler_LCNF_UnreachableBranches_inferMain(v___x_6461_, v_ctx_6524_, v___x_6529_, v_a_6365_, v_a_6366_, v_a_6367_, v_a_6368_);
lean_dec_ref_known(v_ctx_6524_, 2);
v___y_6371_ = v___x_6519_;
v___y_6372_ = v___x_6521_;
v___y_6373_ = v___y_6516_;
v___y_6374_ = v_sz_6518_;
v___y_6375_ = v___x_6529_;
v___y_6376_ = v___x_6539_;
goto v___jp_6370_;
}
else
{
v___y_6463_ = v___f_6517_;
v___y_6464_ = v___x_6521_;
v___y_6465_ = v___x_6519_;
v___y_6466_ = v___x_6536_;
v___y_6467_ = v___x_6527_;
v___y_6468_ = v___x_6526_;
v___y_6469_ = v___y_6516_;
v___y_6470_ = v_options_6531_;
v___y_6471_ = v_sz_6518_;
v___y_6472_ = v___x_6528_;
v___y_6473_ = v_ctx_6524_;
v___y_6474_ = v___x_6529_;
goto v___jp_6462_;
}
}
else
{
v___y_6463_ = v___f_6517_;
v___y_6464_ = v___x_6521_;
v___y_6465_ = v___x_6519_;
v___y_6466_ = v___x_6536_;
v___y_6467_ = v___x_6527_;
v___y_6468_ = v___x_6526_;
v___y_6469_ = v___y_6516_;
v___y_6470_ = v_options_6531_;
v___y_6471_ = v_sz_6518_;
v___y_6472_ = v___x_6528_;
v___y_6473_ = v_ctx_6524_;
v___y_6474_ = v___x_6529_;
goto v___jp_6462_;
}
}
}
v___jp_6541_:
{
lean_object* v___x_6544_; 
v___x_6544_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5___redArg(v___x_6540_, v_decls_6364_, v___y_6542_, v___y_6543_);
lean_dec(v___y_6543_);
v___y_6516_ = v___x_6544_;
goto v___jp_6515_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Decl_elimDeadBranches___boxed(lean_object* v_decls_6552_, lean_object* v_a_6553_, lean_object* v_a_6554_, lean_object* v_a_6555_, lean_object* v_a_6556_, lean_object* v_a_6557_){
_start:
{
lean_object* v_res_6558_; 
v_res_6558_ = l_Lean_Compiler_LCNF_Decl_elimDeadBranches(v_decls_6552_, v_a_6553_, v_a_6554_, v_a_6555_, v_a_6556_);
lean_dec(v_a_6556_);
lean_dec_ref(v_a_6555_);
lean_dec(v_a_6554_);
lean_dec_ref(v_a_6553_);
return v_res_6558_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__2(lean_object* v___y_6559_, lean_object* v_n_6560_, lean_object* v_j_6561_, lean_object* v_a_6562_, lean_object* v_a_6563_){
_start:
{
lean_object* v___x_6564_; 
v___x_6564_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__2___redArg(v___y_6559_, v_n_6560_, v_j_6561_, v_a_6563_);
return v___x_6564_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__2___boxed(lean_object* v___y_6565_, lean_object* v_n_6566_, lean_object* v_j_6567_, lean_object* v_a_6568_, lean_object* v_a_6569_){
_start:
{
lean_object* v_res_6570_; 
v_res_6570_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__2(v___y_6565_, v_n_6566_, v_j_6567_, v_a_6568_, v_a_6569_);
lean_dec(v_n_6566_);
lean_dec_ref(v___y_6565_);
return v_res_6570_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__3(lean_object* v___y_6571_, lean_object* v___x_6572_, lean_object* v_n_6573_, lean_object* v_j_6574_, lean_object* v_a_6575_, lean_object* v_a_6576_){
_start:
{
lean_object* v___x_6577_; 
v___x_6577_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__3___redArg(v___y_6571_, v___x_6572_, v_n_6573_, v_j_6574_, v_a_6576_);
return v___x_6577_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__3___boxed(lean_object* v___y_6578_, lean_object* v___x_6579_, lean_object* v_n_6580_, lean_object* v_j_6581_, lean_object* v_a_6582_, lean_object* v_a_6583_){
_start:
{
lean_object* v_res_6584_; 
v_res_6584_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__3(v___y_6578_, v___x_6579_, v_n_6580_, v_j_6581_, v_a_6582_, v_a_6583_);
lean_dec(v_n_6580_);
lean_dec_ref(v___x_6579_);
lean_dec_ref(v___y_6578_);
return v_res_6584_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__4(lean_object* v___x_6585_, lean_object* v_as_6586_, size_t v_sz_6587_, size_t v_i_6588_, lean_object* v_bs_6589_, lean_object* v___y_6590_, lean_object* v___y_6591_, lean_object* v___y_6592_, lean_object* v___y_6593_){
_start:
{
lean_object* v___x_6595_; 
v___x_6595_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__4___redArg(v___x_6585_, v_sz_6587_, v_i_6588_, v_bs_6589_, v___y_6590_, v___y_6591_, v___y_6592_, v___y_6593_);
return v___x_6595_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__4___boxed(lean_object* v___x_6596_, lean_object* v_as_6597_, lean_object* v_sz_6598_, lean_object* v_i_6599_, lean_object* v_bs_6600_, lean_object* v___y_6601_, lean_object* v___y_6602_, lean_object* v___y_6603_, lean_object* v___y_6604_, lean_object* v___y_6605_){
_start:
{
size_t v_sz_boxed_6606_; size_t v_i_boxed_6607_; lean_object* v_res_6608_; 
v_sz_boxed_6606_ = lean_unbox_usize(v_sz_6598_);
lean_dec(v_sz_6598_);
v_i_boxed_6607_ = lean_unbox_usize(v_i_6599_);
lean_dec(v_i_6599_);
v_res_6608_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__4(v___x_6596_, v_as_6597_, v_sz_boxed_6606_, v_i_boxed_6607_, v_bs_6600_, v___y_6601_, v___y_6602_, v___y_6603_, v___y_6604_);
lean_dec(v___y_6604_);
lean_dec_ref(v___y_6603_);
lean_dec(v___y_6602_);
lean_dec_ref(v___y_6601_);
lean_dec_ref(v_as_6597_);
lean_dec_ref(v___x_6596_);
return v_res_6608_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5(lean_object* v_n_6609_, lean_object* v_as_6610_, lean_object* v_lo_6611_, lean_object* v_hi_6612_, lean_object* v_w_6613_, lean_object* v_hlo_6614_, lean_object* v_hhi_6615_){
_start:
{
lean_object* v___x_6616_; 
v___x_6616_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5___redArg(v_n_6609_, v_as_6610_, v_lo_6611_, v_hi_6612_);
return v___x_6616_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5___boxed(lean_object* v_n_6617_, lean_object* v_as_6618_, lean_object* v_lo_6619_, lean_object* v_hi_6620_, lean_object* v_w_6621_, lean_object* v_hlo_6622_, lean_object* v_hhi_6623_){
_start:
{
lean_object* v_res_6624_; 
v_res_6624_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5(v_n_6617_, v_as_6618_, v_lo_6619_, v_hi_6620_, v_w_6621_, v_hlo_6622_, v_hhi_6623_);
lean_dec(v_hi_6620_);
lean_dec(v_n_6617_);
return v_res_6624_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5_spec__5(lean_object* v_n_6625_, lean_object* v_lo_6626_, lean_object* v_hi_6627_, lean_object* v_hhi_6628_, lean_object* v_pivot_6629_, lean_object* v_as_6630_, lean_object* v_i_6631_, lean_object* v_k_6632_, lean_object* v_ilo_6633_, lean_object* v_ik_6634_, lean_object* v_w_6635_){
_start:
{
lean_object* v___x_6636_; 
v___x_6636_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5_spec__5___redArg(v_hi_6627_, v_pivot_6629_, v_as_6630_, v_i_6631_, v_k_6632_);
return v___x_6636_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5_spec__5___boxed(lean_object* v_n_6637_, lean_object* v_lo_6638_, lean_object* v_hi_6639_, lean_object* v_hhi_6640_, lean_object* v_pivot_6641_, lean_object* v_as_6642_, lean_object* v_i_6643_, lean_object* v_k_6644_, lean_object* v_ilo_6645_, lean_object* v_ik_6646_, lean_object* v_w_6647_){
_start:
{
lean_object* v_res_6648_; 
v_res_6648_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5_spec__5(v_n_6637_, v_lo_6638_, v_hi_6639_, v_hhi_6640_, v_pivot_6641_, v_as_6642_, v_i_6643_, v_k_6644_, v_ilo_6645_, v_ik_6646_, v_w_6647_);
lean_dec(v_hi_6639_);
lean_dec(v_lo_6638_);
lean_dec(v_n_6637_);
return v_res_6648_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_6708_; lean_object* v___x_6709_; lean_object* v___x_6710_; 
v___x_6708_ = lean_unsigned_to_nat(3955956072u);
v___x_6709_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__18_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_));
v___x_6710_ = l_Lean_Name_num___override(v___x_6709_, v___x_6708_);
return v___x_6710_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_6712_; lean_object* v___x_6713_; lean_object* v___x_6714_; 
v___x_6712_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__20_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_));
v___x_6713_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_);
v___x_6714_ = l_Lean_Name_str___override(v___x_6713_, v___x_6712_);
return v___x_6714_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_6716_; lean_object* v___x_6717_; lean_object* v___x_6718_; 
v___x_6716_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_));
v___x_6717_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_);
v___x_6718_ = l_Lean_Name_str___override(v___x_6717_, v___x_6716_);
return v___x_6718_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_6719_; lean_object* v___x_6720_; lean_object* v___x_6721_; 
v___x_6719_ = lean_unsigned_to_nat(2u);
v___x_6720_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_);
v___x_6721_ = l_Lean_Name_num___override(v___x_6720_, v___x_6719_);
return v___x_6721_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_6723_; uint8_t v___x_6724_; lean_object* v___x_6725_; lean_object* v___x_6726_; 
v___x_6723_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__2));
v___x_6724_ = 1;
v___x_6725_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_);
v___x_6726_ = l_Lean_registerTraceClass(v___x_6723_, v___x_6724_, v___x_6725_);
return v___x_6726_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2____boxed(lean_object* v_a_6727_){
_start:
{
lean_object* v_res_6728_; 
v_res_6728_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_();
return v_res_6728_;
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
