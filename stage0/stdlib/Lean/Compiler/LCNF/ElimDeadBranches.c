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
uint8_t lean_usize_dec_lt(size_t, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uswap(lean_object*, size_t, size_t);
uint8_t lean_usize_dec_le(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Lean_Compiler_LCNF_Decl_size(uint8_t, lean_object*);
lean_object* l_instDecidableEqNat___boxed(lean_object*, lean_object*);
lean_object* l_Nat_decLt___boxed(lean_object*, lean_object*);
lean_object* l_String_decidableLT___boxed(lean_object*, lean_object*);
lean_object* l_Lean_Name_toString(lean_object*, uint8_t);
uint8_t l_Prod_Lex_instDecidableRelOfDecidableEq___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_shift_right(size_t, size_t);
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
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_mul(size_t, size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l_Lean_SimplePersistentEnvExtension_replayOfFilter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Name_quickLt(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_array_mk(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_registerSimplePersistentEnvExtension___redArg(lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Std_Format_join(lean_object*);
lean_object* lean_string_length(lean_object*);
lean_object* lean_nat_to_int(lean_object*);
uint64_t l_Lean_instHashableFVarId_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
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
lean_object* lean_array_uget(lean_object*, size_t);
uint8_t l_Lean_NameSet_contains(lean_object*, lean_object*);
lean_object* l_Lean_NameSet_insert(lean_object*, lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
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
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0_spec__0___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__1_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__1_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2____boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__2_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__2_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2____boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7_spec__10___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7_spec__10___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7_spec__9___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__2___redArg(lean_object*, size_t, size_t, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__3___closed__0_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__3___closed__0_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__3___closed__0_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__3_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__3_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2____boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__4___closed__0_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__4___closed__0_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__4___closed__1_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__4___closed__1_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__4_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__4_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__5_spec__8_spec__10___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__5_spec__8___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__5___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__5___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__5___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__5_spec__9___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__5_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__5_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_(lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__0_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__1_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2____boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__2_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2____boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__3_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__3_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2____boxed, .m_arity = 4, .m_num_fixed = 1, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value)} };
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__3_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__3_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__4_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2____boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__5_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__5_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__5_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__5_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Compiler"};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__8_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "LCNF"};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__8_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__8_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__9_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "UnreachableBranches"};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__9_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__9_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__10_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "functionSummariesExt"};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__10_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__10_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__11_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__11_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__11_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value_aux_0),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(68, 195, 72, 11, 109, 136, 143, 118)}};
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__11_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__11_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value_aux_1),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__8_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(229, 76, 245, 57, 5, 8, 44, 184)}};
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__11_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__11_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value_aux_2),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__9_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(198, 130, 135, 69, 155, 14, 96, 131)}};
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__11_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__11_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value_aux_3),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__10_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(210, 217, 249, 17, 195, 152, 212, 89)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__11_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__11_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__12_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__3_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__12_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__12_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__13_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*4, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_SimplePersistentEnvExtension_replayOfFilter___boxed, .m_arity = 7, .m_num_fixed = 4, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__5_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value)} };
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__13_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__13_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__14_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__13_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__14_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__14_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__15_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*7 + 8, .m_other = 7, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__11_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__5_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__12_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__14_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__15_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__15_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__2(lean_object*, lean_object*, size_t, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__5(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__5_spec__8(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__5_spec__9(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__5_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__5_spec__8_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_functionSummariesExt;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_addFunctionSummary___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_addFunctionSummary(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(253, 55, 142, 128, 91, 63, 88, 28)}};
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
static const lean_closure_object l_Lean_Compiler_LCNF_Decl_elimDeadBranches___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Nat_decLt___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_Decl_elimDeadBranches___lam__1___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_Decl_elimDeadBranches___lam__1___closed__0_value;
static const lean_closure_object l_Lean_Compiler_LCNF_Decl_elimDeadBranches___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_String_decidableLT___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_Decl_elimDeadBranches___lam__1___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_Decl_elimDeadBranches___lam__1___closed__1_value;
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_Decl_elimDeadBranches___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Decl_elimDeadBranches___lam__1___boxed(lean_object*, lean_object*);
static lean_once_cell_t l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__2___redArg___closed__0;
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__4___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5___redArg___lam__0(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5___redArg(lean_object*, size_t, size_t, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Compiler_LCNF_Decl_elimDeadBranches___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_Decl_elimDeadBranches___closed__0;
static lean_once_cell_t l_Lean_Compiler_LCNF_Decl_elimDeadBranches___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_Decl_elimDeadBranches___closed__1;
static const lean_array_object l_Lean_Compiler_LCNF_Decl_elimDeadBranches___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Compiler_LCNF_Decl_elimDeadBranches___closed__2 = (const lean_object*)&l_Lean_Compiler_LCNF_Decl_elimDeadBranches___closed__2_value;
static const lean_closure_object l_Lean_Compiler_LCNF_Decl_elimDeadBranches___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_Decl_elimDeadBranches___lam__1___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_Decl_elimDeadBranches___closed__3 = (const lean_object*)&l_Lean_Compiler_LCNF_Decl_elimDeadBranches___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Decl_elimDeadBranches(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Decl_elimDeadBranches___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__4(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5(lean_object*, lean_object*, size_t, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(72, 245, 227, 28, 172, 102, 215, 20)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__8_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(225, 25, 15, 1, 146, 18, 87, 58)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "ElimDeadBranches"};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(61, 48, 204, 64, 9, 167, 133, 249)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(200, 150, 161, 93, 149, 239, 245, 119)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(161, 115, 55, 70, 37, 185, 29, 189)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(207, 112, 73, 71, 157, 233, 191, 127)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__8_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(162, 232, 253, 11, 187, 111, 207, 156)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "initFn"};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(23, 23, 231, 170, 231, 155, 87, 99)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_@"};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(210, 213, 22, 254, 230, 125, 90, 112)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(211, 11, 80, 195, 104, 227, 74, 88)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(181, 249, 148, 177, 5, 97, 125, 57)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__17_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__8_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(96, 90, 29, 229, 248, 57, 61, 64)}};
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
case 3:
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
default: LEAN_UNREACHABLE();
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
case 3:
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
default: LEAN_UNREACHABLE();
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
case 3:
{
lean_object* v_vs_558_; lean_object* v___x_559_; lean_object* v___x_560_; 
v_vs_558_ = lean_ctor_get(v_v2_514_, 0);
lean_inc(v_vs_558_);
lean_dec_ref_known(v_v2_514_, 1);
v___x_559_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice(v_env_512_, v_vs_558_, v_v1_513_);
v___x_560_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_merge_cleanup(v_env_512_, v___x_559_);
return v___x_560_;
}
default: LEAN_UNREACHABLE();
}
}
case 3:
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
default: LEAN_UNREACHABLE();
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
v___y_1119_ = v___y_1165_;
v___y_1120_ = v___y_1168_;
v___y_1121_ = v___y_1167_;
v___y_1122_ = v_ctorName_1164_;
v___y_1123_ = v___y_1166_;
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
v___y_1119_ = v___y_1165_;
v___y_1120_ = v___y_1168_;
v___y_1121_ = v___y_1167_;
v___y_1122_ = v_ctorName_1164_;
v___y_1123_ = v___y_1166_;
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
lean_ctor_set(v___x_1128_, 0, v___y_1122_);
lean_ctor_set(v___x_1128_, 1, v___x_1127_);
lean_ctor_set(v___x_1128_, 2, v_snd_1125_);
v___x_1129_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go___closed__1));
v___x_1130_ = l_Lean_Compiler_LCNF_mkAuxLetDecl(v___x_1126_, v___x_1128_, v___x_1129_, v___y_1119_, v___y_1123_, v___y_1121_, v___y_1120_);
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
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0_spec__0_spec__1___redArg(lean_object* v_keys_1402_, lean_object* v_k_1403_, uint8_t v_miss_1404_, size_t v_i_1405_){
_start:
{
size_t v___x_1406_; uint8_t v___x_1407_; 
v___x_1406_ = lean_array_size(v_keys_1402_);
v___x_1407_ = lean_usize_dec_lt(v_i_1405_, v___x_1406_);
if (v___x_1407_ == 0)
{
return v_miss_1404_;
}
else
{
lean_object* v_key_1408_; uint8_t v___x_1409_; 
v_key_1408_ = lean_array_uget_borrowed(v_keys_1402_, v_i_1405_);
v___x_1409_ = lean_name_eq(v_k_1403_, v_key_1408_);
if (v___x_1409_ == 0)
{
size_t v___x_1410_; size_t v___x_1411_; 
v___x_1410_ = ((size_t)1ULL);
v___x_1411_ = lean_usize_add(v_i_1405_, v___x_1410_);
v_i_1405_ = v___x_1411_;
goto _start;
}
else
{
return v___x_1409_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_1413_, lean_object* v_k_1414_, lean_object* v_miss_1415_, lean_object* v_i_1416_){
_start:
{
uint8_t v_miss_boxed_1417_; size_t v_i_boxed_1418_; uint8_t v_res_1419_; lean_object* v_r_1420_; 
v_miss_boxed_1417_ = lean_unbox(v_miss_1415_);
v_i_boxed_1418_ = lean_unbox_usize(v_i_1416_);
lean_dec(v_i_1416_);
v_res_1419_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0_spec__0_spec__1___redArg(v_keys_1413_, v_k_1414_, v_miss_boxed_1417_, v_i_boxed_1418_);
lean_dec(v_k_1414_);
lean_dec_ref(v_keys_1413_);
v_r_1420_ = lean_box(v_res_1419_);
return v_r_1420_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0_spec__0___redArg(lean_object* v_x_1421_, size_t v_x_1422_, lean_object* v_x_1423_){
_start:
{
if (lean_ptr_tag(v_x_1421_) == 0)
{
lean_object* v_es_1424_; lean_object* v___x_1425_; size_t v___x_1426_; size_t v___x_1427_; lean_object* v_j_1428_; lean_object* v___x_1429_; 
v_es_1424_ = lean_ctor_get(v_x_1421_, 0);
v___x_1425_ = lean_box(2);
v___x_1426_ = ((size_t)31ULL);
v___x_1427_ = lean_usize_land(v_x_1422_, v___x_1426_);
v_j_1428_ = lean_usize_to_nat(v___x_1427_);
v___x_1429_ = lean_array_get_borrowed(v___x_1425_, v_es_1424_, v_j_1428_);
lean_dec(v_j_1428_);
switch(lean_obj_tag(v___x_1429_))
{
case 0:
{
lean_object* v_key_1430_; uint8_t v___x_1431_; 
v_key_1430_ = lean_ctor_get(v___x_1429_, 0);
v___x_1431_ = lean_name_eq(v_x_1423_, v_key_1430_);
return v___x_1431_;
}
case 1:
{
lean_object* v_node_1432_; size_t v___x_1433_; size_t v___x_1434_; 
v_node_1432_ = lean_ctor_get(v___x_1429_, 0);
v___x_1433_ = ((size_t)5ULL);
v___x_1434_ = lean_usize_shift_right(v_x_1422_, v___x_1433_);
v_x_1421_ = v_node_1432_;
v_x_1422_ = v___x_1434_;
goto _start;
}
case 2:
{
uint8_t v___x_1436_; 
v___x_1436_ = 0;
return v___x_1436_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_1437_; uint8_t v___x_1438_; size_t v_i_1439_; uint8_t v___x_1440_; 
v_ks_1437_ = lean_ctor_get(v_x_1421_, 0);
v___x_1438_ = 0;
v_i_1439_ = ((size_t)0ULL);
v___x_1440_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0_spec__0_spec__1___redArg(v_ks_1437_, v_x_1423_, v___x_1438_, v_i_1439_);
return v___x_1440_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0_spec__0___redArg___boxed(lean_object* v_x_1441_, lean_object* v_x_1442_, lean_object* v_x_1443_){
_start:
{
size_t v_x_997__boxed_1444_; uint8_t v_res_1445_; lean_object* v_r_1446_; 
v_x_997__boxed_1444_ = lean_unbox_usize(v_x_1442_);
lean_dec(v_x_1442_);
v_res_1445_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0_spec__0___redArg(v_x_1441_, v_x_997__boxed_1444_, v_x_1443_);
lean_dec(v_x_1443_);
lean_dec_ref(v_x_1441_);
v_r_1446_ = lean_box(v_res_1445_);
return v_r_1446_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0___redArg(lean_object* v_x_1447_, lean_object* v_x_1448_){
_start:
{
uint64_t v___y_1450_; 
if (lean_obj_tag(v_x_1448_) == 0)
{
uint64_t v___x_1453_; 
v___x_1453_ = 1723ULL;
v___y_1450_ = v___x_1453_;
goto v___jp_1449_;
}
else
{
uint64_t v_hash_1454_; 
v_hash_1454_ = lean_ctor_get_uint64(v_x_1448_, sizeof(void*)*2);
v___y_1450_ = v_hash_1454_;
goto v___jp_1449_;
}
v___jp_1449_:
{
size_t v___x_1451_; uint8_t v___x_1452_; 
v___x_1451_ = lean_uint64_to_usize(v___y_1450_);
v___x_1452_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0_spec__0___redArg(v_x_1447_, v___x_1451_, v_x_1448_);
return v___x_1452_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0___redArg___boxed(lean_object* v_x_1455_, lean_object* v_x_1456_){
_start:
{
uint8_t v_res_1457_; lean_object* v_r_1458_; 
v_res_1457_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0___redArg(v_x_1455_, v_x_1456_);
lean_dec(v_x_1456_);
lean_dec_ref(v_x_1455_);
v_r_1458_ = lean_box(v_res_1457_);
return v_r_1458_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__1_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_(lean_object* v_x1_1459_, lean_object* v_x2_1460_){
_start:
{
lean_object* v_fst_1461_; uint8_t v___x_1462_; 
v_fst_1461_ = lean_ctor_get(v_x2_1460_, 0);
v___x_1462_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0___redArg(v_x1_1459_, v_fst_1461_);
if (v___x_1462_ == 0)
{
uint8_t v___x_1463_; 
v___x_1463_ = 1;
return v___x_1463_;
}
else
{
uint8_t v___x_1464_; 
v___x_1464_ = 0;
return v___x_1464_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__1_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2____boxed(lean_object* v_x1_1465_, lean_object* v_x2_1466_){
_start:
{
uint8_t v_res_1467_; lean_object* v_r_1468_; 
v_res_1467_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__1_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_(v_x1_1465_, v_x2_1466_);
lean_dec_ref(v_x2_1466_);
lean_dec_ref(v_x1_1465_);
v_r_1468_ = lean_box(v_res_1467_);
return v_r_1468_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__2_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_(lean_object* v___y_1469_, lean_object* v___y_1470_){
_start:
{
lean_object* v_fst_1471_; lean_object* v_fst_1472_; uint8_t v___x_1473_; 
v_fst_1471_ = lean_ctor_get(v___y_1469_, 0);
v_fst_1472_ = lean_ctor_get(v___y_1470_, 0);
v___x_1473_ = l_Lean_Name_quickLt(v_fst_1471_, v_fst_1472_);
return v___x_1473_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__2_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2____boxed(lean_object* v___y_1474_, lean_object* v___y_1475_){
_start:
{
uint8_t v_res_1476_; lean_object* v_r_1477_; 
v_res_1476_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__2_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_(v___y_1474_, v___y_1475_);
lean_dec_ref(v___y_1475_);
lean_dec_ref(v___y_1474_);
v_r_1477_ = lean_box(v_res_1476_);
return v_r_1477_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7_spec__10___redArg(lean_object* v_f_1478_, lean_object* v_keys_1479_, lean_object* v_vals_1480_, lean_object* v_i_1481_, lean_object* v_acc_1482_){
_start:
{
lean_object* v___x_1483_; uint8_t v___x_1484_; 
v___x_1483_ = lean_array_get_size(v_keys_1479_);
v___x_1484_ = lean_nat_dec_lt(v_i_1481_, v___x_1483_);
if (v___x_1484_ == 0)
{
lean_dec(v_i_1481_);
lean_dec(v_f_1478_);
return v_acc_1482_;
}
else
{
lean_object* v_k_1485_; lean_object* v_v_1486_; lean_object* v___x_1487_; lean_object* v___x_1488_; lean_object* v___x_1489_; 
v_k_1485_ = lean_array_fget_borrowed(v_keys_1479_, v_i_1481_);
v_v_1486_ = lean_array_fget_borrowed(v_vals_1480_, v_i_1481_);
lean_inc(v_f_1478_);
lean_inc(v_v_1486_);
lean_inc(v_k_1485_);
v___x_1487_ = lean_apply_3(v_f_1478_, v_acc_1482_, v_k_1485_, v_v_1486_);
v___x_1488_ = lean_unsigned_to_nat(1u);
v___x_1489_ = lean_nat_add(v_i_1481_, v___x_1488_);
lean_dec(v_i_1481_);
v_i_1481_ = v___x_1489_;
v_acc_1482_ = v___x_1487_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7_spec__10___redArg___boxed(lean_object* v_f_1491_, lean_object* v_keys_1492_, lean_object* v_vals_1493_, lean_object* v_i_1494_, lean_object* v_acc_1495_){
_start:
{
lean_object* v_res_1496_; 
v_res_1496_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7_spec__10___redArg(v_f_1491_, v_keys_1492_, v_vals_1493_, v_i_1494_, v_acc_1495_);
lean_dec_ref(v_vals_1493_);
lean_dec_ref(v_keys_1492_);
return v_res_1496_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7_spec__9___redArg(lean_object* v_f_1497_, lean_object* v_as_1498_, size_t v_i_1499_, size_t v_stop_1500_, lean_object* v_b_1501_){
_start:
{
lean_object* v___y_1503_; uint8_t v___x_1507_; 
v___x_1507_ = lean_usize_dec_eq(v_i_1499_, v_stop_1500_);
if (v___x_1507_ == 0)
{
lean_object* v___x_1508_; 
v___x_1508_ = lean_array_uget_borrowed(v_as_1498_, v_i_1499_);
switch(lean_obj_tag(v___x_1508_))
{
case 0:
{
lean_object* v_key_1509_; lean_object* v_val_1510_; lean_object* v___x_1511_; 
v_key_1509_ = lean_ctor_get(v___x_1508_, 0);
v_val_1510_ = lean_ctor_get(v___x_1508_, 1);
lean_inc(v_f_1497_);
lean_inc(v_val_1510_);
lean_inc(v_key_1509_);
v___x_1511_ = lean_apply_3(v_f_1497_, v_b_1501_, v_key_1509_, v_val_1510_);
v___y_1503_ = v___x_1511_;
goto v___jp_1502_;
}
case 1:
{
lean_object* v_node_1512_; lean_object* v___x_1513_; 
v_node_1512_ = lean_ctor_get(v___x_1508_, 0);
lean_inc(v_f_1497_);
v___x_1513_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7___redArg(v_f_1497_, v_node_1512_, v_b_1501_);
v___y_1503_ = v___x_1513_;
goto v___jp_1502_;
}
case 2:
{
v___y_1503_ = v_b_1501_;
goto v___jp_1502_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_dec(v_f_1497_);
return v_b_1501_;
}
v___jp_1502_:
{
size_t v___x_1504_; size_t v___x_1505_; 
v___x_1504_ = ((size_t)1ULL);
v___x_1505_ = lean_usize_add(v_i_1499_, v___x_1504_);
v_i_1499_ = v___x_1505_;
v_b_1501_ = v___y_1503_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7___redArg(lean_object* v_f_1514_, lean_object* v_x_1515_, lean_object* v_x_1516_){
_start:
{
if (lean_ptr_tag(v_x_1515_) == 0)
{
lean_object* v_es_1517_; lean_object* v___x_1518_; lean_object* v___x_1519_; uint8_t v___x_1520_; 
v_es_1517_ = lean_ctor_get(v_x_1515_, 0);
v___x_1518_ = lean_unsigned_to_nat(0u);
v___x_1519_ = lean_array_get_size(v_es_1517_);
v___x_1520_ = lean_nat_dec_lt(v___x_1518_, v___x_1519_);
if (v___x_1520_ == 0)
{
lean_dec(v_f_1514_);
return v_x_1516_;
}
else
{
size_t v___x_1521_; size_t v___x_1522_; lean_object* v___x_1523_; 
v___x_1521_ = ((size_t)0ULL);
v___x_1522_ = lean_usize_of_nat(v___x_1519_);
v___x_1523_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7_spec__9___redArg(v_f_1514_, v_es_1517_, v___x_1521_, v___x_1522_, v_x_1516_);
return v___x_1523_;
}
}
else
{
lean_object* v_ks_1524_; lean_object* v_vs_1525_; lean_object* v___x_1526_; lean_object* v___x_1527_; 
v_ks_1524_ = lean_ctor_get(v_x_1515_, 0);
v_vs_1525_ = lean_ctor_get(v_x_1515_, 1);
v___x_1526_ = lean_unsigned_to_nat(0u);
v___x_1527_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7_spec__10___redArg(v_f_1514_, v_ks_1524_, v_vs_1525_, v___x_1526_, v_x_1516_);
return v___x_1527_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7___redArg___boxed(lean_object* v_f_1528_, lean_object* v_x_1529_, lean_object* v_x_1530_){
_start:
{
lean_object* v_res_1531_; 
v_res_1531_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7___redArg(v_f_1528_, v_x_1529_, v_x_1530_);
lean_dec_ref(v_x_1529_);
return v_res_1531_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7_spec__9___redArg___boxed(lean_object* v_f_1532_, lean_object* v_as_1533_, lean_object* v_i_1534_, lean_object* v_stop_1535_, lean_object* v_b_1536_){
_start:
{
size_t v_i_boxed_1537_; size_t v_stop_boxed_1538_; lean_object* v_res_1539_; 
v_i_boxed_1537_ = lean_unbox_usize(v_i_1534_);
lean_dec(v_i_1534_);
v_stop_boxed_1538_ = lean_unbox_usize(v_stop_1535_);
lean_dec(v_stop_1535_);
v_res_1539_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7_spec__9___redArg(v_f_1532_, v_as_1533_, v_i_boxed_1537_, v_stop_boxed_1538_, v_b_1536_);
lean_dec_ref(v_as_1533_);
return v_res_1539_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2___redArg___lam__0(lean_object* v_f_1540_, lean_object* v_x1_1541_, lean_object* v_x2_1542_, lean_object* v_x3_1543_){
_start:
{
lean_object* v___x_1544_; 
v___x_1544_ = lean_apply_3(v_f_1540_, v_x1_1541_, v_x2_1542_, v_x3_1543_);
return v___x_1544_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2___redArg(lean_object* v_map_1545_, lean_object* v_f_1546_, lean_object* v_init_1547_){
_start:
{
lean_object* v___f_1548_; lean_object* v___x_1549_; 
v___f_1548_ = lean_alloc_closure((void*)(l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2___redArg___lam__0), 4, 1);
lean_closure_set(v___f_1548_, 0, v_f_1546_);
v___x_1549_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7___redArg(v___f_1548_, v_map_1545_, v_init_1547_);
return v___x_1549_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2___redArg___boxed(lean_object* v_map_1550_, lean_object* v_f_1551_, lean_object* v_init_1552_){
_start:
{
lean_object* v_res_1553_; 
v_res_1553_ = l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2___redArg(v_map_1550_, v_f_1551_, v_init_1552_);
lean_dec_ref(v_map_1550_);
return v_res_1553_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1___redArg___lam__0(lean_object* v_ps_1554_, lean_object* v_k_1555_, lean_object* v_v_1556_){
_start:
{
lean_object* v___x_1557_; lean_object* v___x_1558_; 
v___x_1557_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1557_, 0, v_k_1555_);
lean_ctor_set(v___x_1557_, 1, v_v_1556_);
v___x_1558_ = lean_array_push(v_ps_1554_, v___x_1557_);
return v___x_1558_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1___redArg(lean_object* v_m_1562_){
_start:
{
lean_object* v___f_1563_; lean_object* v___x_1564_; lean_object* v___x_1565_; 
v___f_1563_ = ((lean_object*)(l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1___redArg___closed__0));
v___x_1564_ = ((lean_object*)(l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1___redArg___closed__1));
v___x_1565_ = l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2___redArg(v_m_1562_, v___f_1563_, v___x_1564_);
return v___x_1565_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1___redArg___boxed(lean_object* v_m_1566_){
_start:
{
lean_object* v_res_1567_; 
v_res_1567_ = l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1___redArg(v_m_1566_);
lean_dec_ref(v_m_1566_);
return v_res_1567_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__2___redArg(lean_object* v_as_1568_, size_t v_lo_1569_, size_t v_hi_1570_, size_t v_i_1571_, size_t v_k_1572_){
_start:
{
uint8_t v___x_1573_; 
v___x_1573_ = lean_usize_dec_lt(v_k_1572_, v_hi_1570_);
if (v___x_1573_ == 0)
{
uint8_t v___x_1574_; 
v___x_1574_ = lean_usize_dec_eq(v_lo_1569_, v_hi_1570_);
if (v___x_1574_ == 0)
{
lean_object* v_as_1575_; uint8_t v___x_1576_; 
v_as_1575_ = lean_array_uswap(v_as_1568_, v_i_1571_, v_hi_1570_);
v___x_1576_ = lean_usize_dec_le(v_hi_1570_, v_i_1571_);
if (v___x_1576_ == 0)
{
lean_object* v___x_1577_; size_t v___x_1578_; size_t v___x_1579_; 
v___x_1577_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__2___redArg(v_as_1575_, v_lo_1569_, v_i_1571_, v_lo_1569_, v_lo_1569_);
v___x_1578_ = ((size_t)1ULL);
v___x_1579_ = lean_usize_add(v_i_1571_, v___x_1578_);
v_as_1568_ = v___x_1577_;
v_lo_1569_ = v___x_1579_;
v_i_1571_ = v___x_1579_;
v_k_1572_ = v___x_1579_;
goto _start;
}
else
{
return v_as_1575_;
}
}
else
{
return v_as_1568_;
}
}
else
{
lean_object* v___y_1582_; uint8_t v___x_1594_; 
v___x_1594_ = lean_usize_dec_eq(v_k_1572_, v_lo_1569_);
if (v___x_1594_ == 0)
{
v___y_1582_ = v_as_1568_;
goto v___jp_1581_;
}
else
{
size_t v___x_1595_; size_t v___x_1596_; size_t v___x_1597_; size_t v_mid_1598_; lean_object* v___y_1600_; lean_object* v___y_1606_; lean_object* v___x_1611_; lean_object* v___x_1612_; uint8_t v___x_1613_; 
v___x_1595_ = lean_usize_sub(v_hi_1570_, v_lo_1569_);
v___x_1596_ = ((size_t)1ULL);
v___x_1597_ = lean_usize_shift_right(v___x_1595_, v___x_1596_);
v_mid_1598_ = lean_usize_add(v_lo_1569_, v___x_1597_);
v___x_1611_ = lean_array_uget_borrowed(v_as_1568_, v_mid_1598_);
v___x_1612_ = lean_array_uget_borrowed(v_as_1568_, v_lo_1569_);
v___x_1613_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__2_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_(v___x_1611_, v___x_1612_);
if (v___x_1613_ == 0)
{
v___y_1606_ = v_as_1568_;
goto v___jp_1605_;
}
else
{
lean_object* v___x_1614_; 
v___x_1614_ = lean_array_uswap(v_as_1568_, v_lo_1569_, v_mid_1598_);
v___y_1606_ = v___x_1614_;
goto v___jp_1605_;
}
v___jp_1599_:
{
lean_object* v___x_1601_; lean_object* v___x_1602_; uint8_t v___x_1603_; 
v___x_1601_ = lean_array_uget_borrowed(v___y_1600_, v_mid_1598_);
v___x_1602_ = lean_array_uget_borrowed(v___y_1600_, v_hi_1570_);
v___x_1603_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__2_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_(v___x_1601_, v___x_1602_);
if (v___x_1603_ == 0)
{
v___y_1582_ = v___y_1600_;
goto v___jp_1581_;
}
else
{
lean_object* v___x_1604_; 
v___x_1604_ = lean_array_uswap(v___y_1600_, v_mid_1598_, v_hi_1570_);
v___y_1582_ = v___x_1604_;
goto v___jp_1581_;
}
}
v___jp_1605_:
{
lean_object* v___x_1607_; lean_object* v___x_1608_; uint8_t v___x_1609_; 
v___x_1607_ = lean_array_uget_borrowed(v___y_1606_, v_hi_1570_);
v___x_1608_ = lean_array_uget_borrowed(v___y_1606_, v_lo_1569_);
v___x_1609_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__2_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_(v___x_1607_, v___x_1608_);
if (v___x_1609_ == 0)
{
v___y_1600_ = v___y_1606_;
goto v___jp_1599_;
}
else
{
lean_object* v___x_1610_; 
v___x_1610_ = lean_array_uswap(v___y_1606_, v_lo_1569_, v_hi_1570_);
v___y_1600_ = v___x_1610_;
goto v___jp_1599_;
}
}
}
v___jp_1581_:
{
lean_object* v___x_1583_; lean_object* v___x_1584_; uint8_t v___x_1585_; 
v___x_1583_ = lean_array_uget_borrowed(v___y_1582_, v_k_1572_);
v___x_1584_ = lean_array_uget_borrowed(v___y_1582_, v_hi_1570_);
v___x_1585_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__2_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_(v___x_1583_, v___x_1584_);
if (v___x_1585_ == 0)
{
size_t v___x_1586_; size_t v___x_1587_; 
v___x_1586_ = ((size_t)1ULL);
v___x_1587_ = lean_usize_add(v_k_1572_, v___x_1586_);
v_as_1568_ = v___y_1582_;
v_k_1572_ = v___x_1587_;
goto _start;
}
else
{
lean_object* v___x_1589_; size_t v___x_1590_; size_t v___x_1591_; size_t v___x_1592_; 
v___x_1589_ = lean_array_uswap(v___y_1582_, v_i_1571_, v_k_1572_);
v___x_1590_ = ((size_t)1ULL);
v___x_1591_ = lean_usize_add(v_i_1571_, v___x_1590_);
v___x_1592_ = lean_usize_add(v_k_1572_, v___x_1590_);
v_as_1568_ = v___x_1589_;
v_i_1571_ = v___x_1591_;
v_k_1572_ = v___x_1592_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__2___redArg___boxed(lean_object* v_as_1615_, lean_object* v_lo_1616_, lean_object* v_hi_1617_, lean_object* v_i_1618_, lean_object* v_k_1619_){
_start:
{
size_t v_lo_boxed_1620_; size_t v_hi_boxed_1621_; size_t v_i_boxed_1622_; size_t v_k_boxed_1623_; lean_object* v_res_1624_; 
v_lo_boxed_1620_ = lean_unbox_usize(v_lo_1616_);
lean_dec(v_lo_1616_);
v_hi_boxed_1621_ = lean_unbox_usize(v_hi_1617_);
lean_dec(v_hi_1617_);
v_i_boxed_1622_ = lean_unbox_usize(v_i_1618_);
lean_dec(v_i_1618_);
v_k_boxed_1623_ = lean_unbox_usize(v_k_1619_);
lean_dec(v_k_1619_);
v_res_1624_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__2___redArg(v_as_1615_, v_lo_boxed_1620_, v_hi_boxed_1621_, v_i_boxed_1622_, v_k_boxed_1623_);
return v_res_1624_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__3_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_(lean_object* v___f_1627_, lean_object* v_x_1628_, lean_object* v_s_1629_, lean_object* v_x_1630_){
_start:
{
lean_object* v___x_1631_; lean_object* v___x_1632_; lean_object* v___x_1633_; lean_object* v___x_1634_; lean_object* v___y_1636_; lean_object* v___y_1637_; uint8_t v___x_1647_; 
v___x_1631_ = lean_unsigned_to_nat(0u);
v___x_1632_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__3___closed__0_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_));
v___x_1633_ = l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1___redArg(v_s_1629_);
v___x_1634_ = lean_array_get_size(v___x_1633_);
v___x_1647_ = lean_nat_dec_eq(v___x_1634_, v___x_1631_);
if (v___x_1647_ == 0)
{
lean_object* v___x_1648_; lean_object* v___x_1649_; lean_object* v___y_1651_; uint8_t v___x_1653_; 
v___x_1648_ = lean_unsigned_to_nat(1u);
v___x_1649_ = lean_nat_sub(v___x_1634_, v___x_1648_);
v___x_1653_ = lean_nat_dec_le(v___x_1631_, v___x_1649_);
if (v___x_1653_ == 0)
{
lean_inc(v___x_1649_);
v___y_1651_ = v___x_1649_;
goto v___jp_1650_;
}
else
{
v___y_1651_ = v___x_1631_;
goto v___jp_1650_;
}
v___jp_1650_:
{
uint8_t v___x_1652_; 
v___x_1652_ = lean_nat_dec_le(v___y_1651_, v___x_1649_);
if (v___x_1652_ == 0)
{
lean_dec(v___x_1649_);
lean_inc(v___y_1651_);
v___y_1636_ = v___y_1651_;
v___y_1637_ = v___y_1651_;
goto v___jp_1635_;
}
else
{
v___y_1636_ = v___y_1651_;
v___y_1637_ = v___x_1649_;
goto v___jp_1635_;
}
}
}
else
{
lean_object* v___x_1654_; 
lean_dec_ref(v___f_1627_);
v___x_1654_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1654_, 0, v___x_1632_);
lean_ctor_set(v___x_1654_, 1, v___x_1632_);
lean_ctor_set(v___x_1654_, 2, v___x_1633_);
return v___x_1654_;
}
v___jp_1635_:
{
size_t v___x_1638_; lean_object* v___x_1639_; uint8_t v___x_1640_; 
v___x_1638_ = lean_usize_of_nat(v___x_1634_);
v___x_1639_ = lean_usize_to_nat(v___x_1638_);
v___x_1640_ = lean_nat_dec_eq(v___x_1639_, v___x_1634_);
lean_dec(v___x_1639_);
if (v___x_1640_ == 0)
{
lean_object* v___x_1641_; lean_object* v___x_1642_; 
v___x_1641_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_1627_, v___x_1634_, v___x_1633_, v___y_1636_, v___y_1637_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_1637_);
v___x_1642_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1642_, 0, v___x_1632_);
lean_ctor_set(v___x_1642_, 1, v___x_1632_);
lean_ctor_set(v___x_1642_, 2, v___x_1641_);
return v___x_1642_;
}
else
{
size_t v_lo_1643_; size_t v_hi_1644_; lean_object* v___x_1645_; lean_object* v___x_1646_; 
lean_dec_ref(v___f_1627_);
v_lo_1643_ = lean_usize_of_nat(v___y_1636_);
lean_dec(v___y_1636_);
v_hi_1644_ = lean_usize_of_nat(v___y_1637_);
lean_dec(v___y_1637_);
v___x_1645_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__2___redArg(v___x_1633_, v_lo_1643_, v_hi_1644_, v_lo_1643_, v_lo_1643_);
v___x_1646_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1646_, 0, v___x_1632_);
lean_ctor_set(v___x_1646_, 1, v___x_1632_);
lean_ctor_set(v___x_1646_, 2, v___x_1645_);
return v___x_1646_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__3_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2____boxed(lean_object* v___f_1655_, lean_object* v_x_1656_, lean_object* v_s_1657_, lean_object* v_x_1658_){
_start:
{
lean_object* v_res_1659_; 
v_res_1659_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__3_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_(v___f_1655_, v_x_1656_, v_s_1657_, v_x_1658_);
lean_dec(v_x_1658_);
lean_dec_ref(v_s_1657_);
lean_dec_ref(v_x_1656_);
return v_res_1659_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__4___closed__0_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_1660_; 
v___x_1660_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_1660_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__4___closed__1_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_1661_; lean_object* v___x_1662_; 
v___x_1661_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__4___closed__0_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__4___closed__0_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__4___closed__0_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_);
v___x_1662_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1662_, 0, v___x_1661_);
return v___x_1662_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__4_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_(lean_object* v_x_1663_){
_start:
{
lean_object* v___x_1664_; 
v___x_1664_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__4___closed__1_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__4___closed__1_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__4___closed__1_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_);
return v___x_1664_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__4_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2____boxed(lean_object* v_x_1665_){
_start:
{
lean_object* v_res_1666_; 
v_res_1666_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__4_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_(v_x_1665_);
lean_dec_ref(v_x_1665_);
return v_res_1666_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__5_spec__8_spec__10___redArg(lean_object* v_x_1667_, lean_object* v_x_1668_, lean_object* v_x_1669_, lean_object* v_x_1670_){
_start:
{
lean_object* v_ks_1671_; lean_object* v_vs_1672_; lean_object* v___x_1674_; uint8_t v_isShared_1675_; uint8_t v_isSharedCheck_1696_; 
v_ks_1671_ = lean_ctor_get(v_x_1667_, 0);
v_vs_1672_ = lean_ctor_get(v_x_1667_, 1);
v_isSharedCheck_1696_ = !lean_is_exclusive(v_x_1667_);
if (v_isSharedCheck_1696_ == 0)
{
v___x_1674_ = v_x_1667_;
v_isShared_1675_ = v_isSharedCheck_1696_;
goto v_resetjp_1673_;
}
else
{
lean_inc(v_vs_1672_);
lean_inc(v_ks_1671_);
lean_dec(v_x_1667_);
v___x_1674_ = lean_box(0);
v_isShared_1675_ = v_isSharedCheck_1696_;
goto v_resetjp_1673_;
}
v_resetjp_1673_:
{
lean_object* v___x_1676_; uint8_t v___x_1677_; 
v___x_1676_ = lean_array_get_size(v_ks_1671_);
v___x_1677_ = lean_nat_dec_lt(v_x_1668_, v___x_1676_);
if (v___x_1677_ == 0)
{
lean_object* v___x_1678_; lean_object* v___x_1679_; lean_object* v___x_1681_; 
lean_dec(v_x_1668_);
v___x_1678_ = lean_array_push(v_ks_1671_, v_x_1669_);
v___x_1679_ = lean_array_push(v_vs_1672_, v_x_1670_);
if (v_isShared_1675_ == 0)
{
lean_ctor_set(v___x_1674_, 1, v___x_1679_);
lean_ctor_set(v___x_1674_, 0, v___x_1678_);
v___x_1681_ = v___x_1674_;
goto v_reusejp_1680_;
}
else
{
lean_object* v_reuseFailAlloc_1682_; 
v_reuseFailAlloc_1682_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1682_, 0, v___x_1678_);
lean_ctor_set(v_reuseFailAlloc_1682_, 1, v___x_1679_);
v___x_1681_ = v_reuseFailAlloc_1682_;
goto v_reusejp_1680_;
}
v_reusejp_1680_:
{
return v___x_1681_;
}
}
else
{
lean_object* v_k_x27_1683_; uint8_t v___x_1684_; 
v_k_x27_1683_ = lean_array_fget_borrowed(v_ks_1671_, v_x_1668_);
v___x_1684_ = lean_name_eq(v_x_1669_, v_k_x27_1683_);
if (v___x_1684_ == 0)
{
lean_object* v___x_1686_; 
if (v_isShared_1675_ == 0)
{
v___x_1686_ = v___x_1674_;
goto v_reusejp_1685_;
}
else
{
lean_object* v_reuseFailAlloc_1690_; 
v_reuseFailAlloc_1690_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1690_, 0, v_ks_1671_);
lean_ctor_set(v_reuseFailAlloc_1690_, 1, v_vs_1672_);
v___x_1686_ = v_reuseFailAlloc_1690_;
goto v_reusejp_1685_;
}
v_reusejp_1685_:
{
lean_object* v___x_1687_; lean_object* v___x_1688_; 
v___x_1687_ = lean_unsigned_to_nat(1u);
v___x_1688_ = lean_nat_add(v_x_1668_, v___x_1687_);
lean_dec(v_x_1668_);
v_x_1667_ = v___x_1686_;
v_x_1668_ = v___x_1688_;
goto _start;
}
}
else
{
lean_object* v___x_1691_; lean_object* v___x_1692_; lean_object* v___x_1694_; 
v___x_1691_ = lean_array_fset(v_ks_1671_, v_x_1668_, v_x_1669_);
v___x_1692_ = lean_array_fset(v_vs_1672_, v_x_1668_, v_x_1670_);
lean_dec(v_x_1668_);
if (v_isShared_1675_ == 0)
{
lean_ctor_set(v___x_1674_, 1, v___x_1692_);
lean_ctor_set(v___x_1674_, 0, v___x_1691_);
v___x_1694_ = v___x_1674_;
goto v_reusejp_1693_;
}
else
{
lean_object* v_reuseFailAlloc_1695_; 
v_reuseFailAlloc_1695_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1695_, 0, v___x_1691_);
lean_ctor_set(v_reuseFailAlloc_1695_, 1, v___x_1692_);
v___x_1694_ = v_reuseFailAlloc_1695_;
goto v_reusejp_1693_;
}
v_reusejp_1693_:
{
return v___x_1694_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__5_spec__8___redArg(lean_object* v_n_1697_, lean_object* v_k_1698_, lean_object* v_v_1699_){
_start:
{
lean_object* v___x_1700_; lean_object* v___x_1701_; 
v___x_1700_ = lean_unsigned_to_nat(0u);
v___x_1701_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__5_spec__8_spec__10___redArg(v_n_1697_, v___x_1700_, v_k_1698_, v_v_1699_);
return v___x_1701_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__5___redArg___closed__0(void){
_start:
{
lean_object* v___x_1702_; 
v___x_1702_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_1702_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__5___redArg(lean_object* v_x_1703_, size_t v_x_1704_, size_t v_x_1705_, lean_object* v_x_1706_, lean_object* v_x_1707_){
_start:
{
if (lean_ptr_tag(v_x_1703_) == 0)
{
lean_object* v_es_1708_; size_t v___x_1709_; size_t v___x_1710_; lean_object* v_j_1711_; lean_object* v___x_1712_; uint8_t v___x_1713_; 
v_es_1708_ = lean_ctor_get(v_x_1703_, 0);
v___x_1709_ = ((size_t)31ULL);
v___x_1710_ = lean_usize_land(v_x_1704_, v___x_1709_);
v_j_1711_ = lean_usize_to_nat(v___x_1710_);
v___x_1712_ = lean_array_get_size(v_es_1708_);
v___x_1713_ = lean_nat_dec_lt(v_j_1711_, v___x_1712_);
if (v___x_1713_ == 0)
{
lean_dec(v_j_1711_);
lean_dec(v_x_1707_);
lean_dec(v_x_1706_);
return v_x_1703_;
}
else
{
lean_object* v___x_1715_; uint8_t v_isShared_1716_; uint8_t v_isSharedCheck_1753_; 
lean_inc_ref(v_es_1708_);
v_isSharedCheck_1753_ = !lean_is_exclusive(v_x_1703_);
if (v_isSharedCheck_1753_ == 0)
{
lean_object* v_unused_1754_; 
v_unused_1754_ = lean_ctor_get(v_x_1703_, 0);
lean_dec(v_unused_1754_);
v___x_1715_ = v_x_1703_;
v_isShared_1716_ = v_isSharedCheck_1753_;
goto v_resetjp_1714_;
}
else
{
lean_dec(v_x_1703_);
v___x_1715_ = lean_box(0);
v_isShared_1716_ = v_isSharedCheck_1753_;
goto v_resetjp_1714_;
}
v_resetjp_1714_:
{
lean_object* v_xs_1717_; lean_object* v_v_1718_; lean_object* v___x_1719_; lean_object* v_xs_x27_1720_; lean_object* v___y_1722_; 
v_xs_1717_ = lean_ensure_exclusive_array(v_es_1708_);
v_v_1718_ = lean_array_fget_borrowed(v_xs_1717_, v_j_1711_);
v___x_1719_ = lean_box(0);
v_xs_x27_1720_ = lean_array_fset_exclusive_no_dec(v_xs_1717_, v_j_1711_, v___x_1719_);
switch(lean_obj_tag(v_v_1718_))
{
case 0:
{
lean_object* v_key_1727_; lean_object* v_val_1728_; lean_object* v___x_1730_; uint8_t v_isShared_1731_; uint8_t v_isSharedCheck_1738_; 
v_key_1727_ = lean_ctor_get(v_v_1718_, 0);
v_val_1728_ = lean_ctor_get(v_v_1718_, 1);
v_isSharedCheck_1738_ = !lean_is_exclusive(v_v_1718_);
if (v_isSharedCheck_1738_ == 0)
{
v___x_1730_ = v_v_1718_;
v_isShared_1731_ = v_isSharedCheck_1738_;
goto v_resetjp_1729_;
}
else
{
lean_inc(v_val_1728_);
lean_inc(v_key_1727_);
lean_dec(v_v_1718_);
v___x_1730_ = lean_box(0);
v_isShared_1731_ = v_isSharedCheck_1738_;
goto v_resetjp_1729_;
}
v_resetjp_1729_:
{
uint8_t v___x_1732_; 
v___x_1732_ = lean_name_eq(v_x_1706_, v_key_1727_);
if (v___x_1732_ == 0)
{
lean_object* v___x_1733_; lean_object* v___x_1734_; 
lean_del_object(v___x_1730_);
v___x_1733_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_1727_, v_val_1728_, v_x_1706_, v_x_1707_);
v___x_1734_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1734_, 0, v___x_1733_);
v___y_1722_ = v___x_1734_;
goto v___jp_1721_;
}
else
{
lean_object* v___x_1736_; 
lean_dec(v_val_1728_);
lean_dec(v_key_1727_);
if (v_isShared_1731_ == 0)
{
lean_ctor_set(v___x_1730_, 1, v_x_1707_);
lean_ctor_set(v___x_1730_, 0, v_x_1706_);
v___x_1736_ = v___x_1730_;
goto v_reusejp_1735_;
}
else
{
lean_object* v_reuseFailAlloc_1737_; 
v_reuseFailAlloc_1737_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1737_, 0, v_x_1706_);
lean_ctor_set(v_reuseFailAlloc_1737_, 1, v_x_1707_);
v___x_1736_ = v_reuseFailAlloc_1737_;
goto v_reusejp_1735_;
}
v_reusejp_1735_:
{
v___y_1722_ = v___x_1736_;
goto v___jp_1721_;
}
}
}
}
case 1:
{
lean_object* v_node_1739_; lean_object* v___x_1741_; uint8_t v_isShared_1742_; uint8_t v_isSharedCheck_1751_; 
v_node_1739_ = lean_ctor_get(v_v_1718_, 0);
v_isSharedCheck_1751_ = !lean_is_exclusive(v_v_1718_);
if (v_isSharedCheck_1751_ == 0)
{
v___x_1741_ = v_v_1718_;
v_isShared_1742_ = v_isSharedCheck_1751_;
goto v_resetjp_1740_;
}
else
{
lean_inc(v_node_1739_);
lean_dec(v_v_1718_);
v___x_1741_ = lean_box(0);
v_isShared_1742_ = v_isSharedCheck_1751_;
goto v_resetjp_1740_;
}
v_resetjp_1740_:
{
size_t v___x_1743_; size_t v___x_1744_; size_t v___x_1745_; size_t v___x_1746_; lean_object* v___x_1747_; lean_object* v___x_1749_; 
v___x_1743_ = ((size_t)5ULL);
v___x_1744_ = lean_usize_shift_right(v_x_1704_, v___x_1743_);
v___x_1745_ = ((size_t)1ULL);
v___x_1746_ = lean_usize_add(v_x_1705_, v___x_1745_);
v___x_1747_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__5___redArg(v_node_1739_, v___x_1744_, v___x_1746_, v_x_1706_, v_x_1707_);
if (v_isShared_1742_ == 0)
{
lean_ctor_set(v___x_1741_, 0, v___x_1747_);
v___x_1749_ = v___x_1741_;
goto v_reusejp_1748_;
}
else
{
lean_object* v_reuseFailAlloc_1750_; 
v_reuseFailAlloc_1750_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1750_, 0, v___x_1747_);
v___x_1749_ = v_reuseFailAlloc_1750_;
goto v_reusejp_1748_;
}
v_reusejp_1748_:
{
v___y_1722_ = v___x_1749_;
goto v___jp_1721_;
}
}
}
case 2:
{
lean_object* v___x_1752_; 
v___x_1752_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1752_, 0, v_x_1706_);
lean_ctor_set(v___x_1752_, 1, v_x_1707_);
v___y_1722_ = v___x_1752_;
goto v___jp_1721_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1721_:
{
lean_object* v___x_1723_; lean_object* v___x_1725_; 
v___x_1723_ = lean_array_fset(v_xs_x27_1720_, v_j_1711_, v___y_1722_);
lean_dec(v_j_1711_);
if (v_isShared_1716_ == 0)
{
lean_ctor_set(v___x_1715_, 0, v___x_1723_);
v___x_1725_ = v___x_1715_;
goto v_reusejp_1724_;
}
else
{
lean_object* v_reuseFailAlloc_1726_; 
v_reuseFailAlloc_1726_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1726_, 0, v___x_1723_);
v___x_1725_ = v_reuseFailAlloc_1726_;
goto v_reusejp_1724_;
}
v_reusejp_1724_:
{
return v___x_1725_;
}
}
}
}
}
else
{
lean_object* v_ks_1755_; lean_object* v_vs_1756_; lean_object* v___x_1758_; uint8_t v_isShared_1759_; uint8_t v_isSharedCheck_1774_; 
v_ks_1755_ = lean_ctor_get(v_x_1703_, 0);
v_vs_1756_ = lean_ctor_get(v_x_1703_, 1);
v_isSharedCheck_1774_ = !lean_is_exclusive(v_x_1703_);
if (v_isSharedCheck_1774_ == 0)
{
v___x_1758_ = v_x_1703_;
v_isShared_1759_ = v_isSharedCheck_1774_;
goto v_resetjp_1757_;
}
else
{
lean_inc(v_vs_1756_);
lean_inc(v_ks_1755_);
lean_dec(v_x_1703_);
v___x_1758_ = lean_box(0);
v_isShared_1759_ = v_isSharedCheck_1774_;
goto v_resetjp_1757_;
}
v_resetjp_1757_:
{
lean_object* v___x_1761_; 
if (v_isShared_1759_ == 0)
{
v___x_1761_ = v___x_1758_;
goto v_reusejp_1760_;
}
else
{
lean_object* v_reuseFailAlloc_1773_; 
v_reuseFailAlloc_1773_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1773_, 0, v_ks_1755_);
lean_ctor_set(v_reuseFailAlloc_1773_, 1, v_vs_1756_);
v___x_1761_ = v_reuseFailAlloc_1773_;
goto v_reusejp_1760_;
}
v_reusejp_1760_:
{
lean_object* v_newNode_1762_; size_t v___x_1763_; uint8_t v___x_1764_; 
v_newNode_1762_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__5_spec__8___redArg(v___x_1761_, v_x_1706_, v_x_1707_);
v___x_1763_ = ((size_t)7ULL);
v___x_1764_ = lean_usize_dec_le(v___x_1763_, v_x_1705_);
if (v___x_1764_ == 0)
{
lean_object* v___x_1765_; lean_object* v___x_1766_; uint8_t v___x_1767_; 
v___x_1765_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_1762_);
v___x_1766_ = lean_unsigned_to_nat(4u);
v___x_1767_ = lean_nat_dec_lt(v___x_1765_, v___x_1766_);
lean_dec(v___x_1765_);
if (v___x_1767_ == 0)
{
lean_object* v_ks_1768_; lean_object* v_vs_1769_; lean_object* v___x_1770_; lean_object* v___x_1771_; lean_object* v___x_1772_; 
v_ks_1768_ = lean_ctor_get(v_newNode_1762_, 0);
lean_inc_ref(v_ks_1768_);
v_vs_1769_ = lean_ctor_get(v_newNode_1762_, 1);
lean_inc_ref(v_vs_1769_);
lean_dec_ref(v_newNode_1762_);
v___x_1770_ = lean_unsigned_to_nat(0u);
v___x_1771_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__5___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__5___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__5___redArg___closed__0);
v___x_1772_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__5_spec__9___redArg(v_x_1705_, v_ks_1768_, v_vs_1769_, v___x_1770_, v___x_1771_);
lean_dec_ref(v_vs_1769_);
lean_dec_ref(v_ks_1768_);
return v___x_1772_;
}
else
{
return v_newNode_1762_;
}
}
else
{
return v_newNode_1762_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__5_spec__9___redArg(size_t v_depth_1775_, lean_object* v_keys_1776_, lean_object* v_vals_1777_, lean_object* v_i_1778_, lean_object* v_entries_1779_){
_start:
{
lean_object* v___x_1780_; uint8_t v___x_1781_; 
v___x_1780_ = lean_array_get_size(v_keys_1776_);
v___x_1781_ = lean_nat_dec_lt(v_i_1778_, v___x_1780_);
if (v___x_1781_ == 0)
{
lean_dec(v_i_1778_);
return v_entries_1779_;
}
else
{
lean_object* v_k_1782_; lean_object* v_v_1783_; uint64_t v___y_1785_; 
v_k_1782_ = lean_array_fget_borrowed(v_keys_1776_, v_i_1778_);
v_v_1783_ = lean_array_fget_borrowed(v_vals_1777_, v_i_1778_);
if (lean_obj_tag(v_k_1782_) == 0)
{
uint64_t v___x_1796_; 
v___x_1796_ = 1723ULL;
v___y_1785_ = v___x_1796_;
goto v___jp_1784_;
}
else
{
uint64_t v_hash_1797_; 
v_hash_1797_ = lean_ctor_get_uint64(v_k_1782_, sizeof(void*)*2);
v___y_1785_ = v_hash_1797_;
goto v___jp_1784_;
}
v___jp_1784_:
{
size_t v_h_1786_; size_t v___x_1787_; lean_object* v___x_1788_; size_t v___x_1789_; size_t v___x_1790_; size_t v___x_1791_; size_t v_h_1792_; lean_object* v___x_1793_; lean_object* v___x_1794_; 
v_h_1786_ = lean_uint64_to_usize(v___y_1785_);
v___x_1787_ = ((size_t)5ULL);
v___x_1788_ = lean_unsigned_to_nat(1u);
v___x_1789_ = ((size_t)1ULL);
v___x_1790_ = lean_usize_sub(v_depth_1775_, v___x_1789_);
v___x_1791_ = lean_usize_mul(v___x_1787_, v___x_1790_);
v_h_1792_ = lean_usize_shift_right(v_h_1786_, v___x_1791_);
v___x_1793_ = lean_nat_add(v_i_1778_, v___x_1788_);
lean_dec(v_i_1778_);
lean_inc(v_v_1783_);
lean_inc(v_k_1782_);
v___x_1794_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__5___redArg(v_entries_1779_, v_h_1792_, v_depth_1775_, v_k_1782_, v_v_1783_);
v_i_1778_ = v___x_1793_;
v_entries_1779_ = v___x_1794_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__5_spec__9___redArg___boxed(lean_object* v_depth_1798_, lean_object* v_keys_1799_, lean_object* v_vals_1800_, lean_object* v_i_1801_, lean_object* v_entries_1802_){
_start:
{
size_t v_depth_boxed_1803_; lean_object* v_res_1804_; 
v_depth_boxed_1803_ = lean_unbox_usize(v_depth_1798_);
lean_dec(v_depth_1798_);
v_res_1804_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__5_spec__9___redArg(v_depth_boxed_1803_, v_keys_1799_, v_vals_1800_, v_i_1801_, v_entries_1802_);
lean_dec_ref(v_vals_1800_);
lean_dec_ref(v_keys_1799_);
return v_res_1804_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__5___redArg___boxed(lean_object* v_x_1805_, lean_object* v_x_1806_, lean_object* v_x_1807_, lean_object* v_x_1808_, lean_object* v_x_1809_){
_start:
{
size_t v_x_1400__boxed_1810_; size_t v_x_1401__boxed_1811_; lean_object* v_res_1812_; 
v_x_1400__boxed_1810_ = lean_unbox_usize(v_x_1806_);
lean_dec(v_x_1806_);
v_x_1401__boxed_1811_ = lean_unbox_usize(v_x_1807_);
lean_dec(v_x_1807_);
v_res_1812_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__5___redArg(v_x_1805_, v_x_1400__boxed_1810_, v_x_1401__boxed_1811_, v_x_1808_, v_x_1809_);
return v_res_1812_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3___redArg(lean_object* v_x_1813_, lean_object* v_x_1814_, lean_object* v_x_1815_){
_start:
{
uint64_t v___y_1817_; 
if (lean_obj_tag(v_x_1814_) == 0)
{
uint64_t v___x_1821_; 
v___x_1821_ = 1723ULL;
v___y_1817_ = v___x_1821_;
goto v___jp_1816_;
}
else
{
uint64_t v_hash_1822_; 
v_hash_1822_ = lean_ctor_get_uint64(v_x_1814_, sizeof(void*)*2);
v___y_1817_ = v_hash_1822_;
goto v___jp_1816_;
}
v___jp_1816_:
{
size_t v___x_1818_; size_t v___x_1819_; lean_object* v___x_1820_; 
v___x_1818_ = lean_uint64_to_usize(v___y_1817_);
v___x_1819_ = ((size_t)1ULL);
v___x_1820_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__5___redArg(v_x_1813_, v___x_1818_, v___x_1819_, v_x_1814_, v_x_1815_);
return v___x_1820_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__5_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_(lean_object* v_s_1823_, lean_object* v_x_1824_){
_start:
{
lean_object* v_fst_1825_; lean_object* v_snd_1826_; lean_object* v___x_1827_; 
v_fst_1825_ = lean_ctor_get(v_x_1824_, 0);
lean_inc(v_fst_1825_);
v_snd_1826_ = lean_ctor_get(v_x_1824_, 1);
lean_inc(v_snd_1826_);
lean_dec_ref(v_x_1824_);
v___x_1827_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3___redArg(v_s_1823_, v_fst_1825_, v_snd_1826_);
return v___x_1827_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_1863_; lean_object* v___x_1864_; 
v___x_1863_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__15_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_));
v___x_1864_ = l_Lean_registerSimplePersistentEnvExtension___redArg(v___x_1863_);
return v___x_1864_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2____boxed(lean_object* v_a_1865_){
_start:
{
lean_object* v_res_1866_; 
v_res_1866_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_();
return v_res_1866_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0(lean_object* v_00_u03b2_1867_, lean_object* v_x_1868_, lean_object* v_x_1869_){
_start:
{
uint8_t v___x_1870_; 
v___x_1870_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0___redArg(v_x_1868_, v_x_1869_);
return v___x_1870_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0___boxed(lean_object* v_00_u03b2_1871_, lean_object* v_x_1872_, lean_object* v_x_1873_){
_start:
{
uint8_t v_res_1874_; lean_object* v_r_1875_; 
v_res_1874_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0(v_00_u03b2_1871_, v_x_1872_, v_x_1873_);
lean_dec(v_x_1873_);
lean_dec_ref(v_x_1872_);
v_r_1875_ = lean_box(v_res_1874_);
return v_r_1875_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1(lean_object* v_00_u03b2_1876_, lean_object* v_m_1877_){
_start:
{
lean_object* v___x_1878_; 
v___x_1878_ = l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1___redArg(v_m_1877_);
return v___x_1878_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1___boxed(lean_object* v_00_u03b2_1879_, lean_object* v_m_1880_){
_start:
{
lean_object* v_res_1881_; 
v_res_1881_ = l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1(v_00_u03b2_1879_, v_m_1880_);
lean_dec_ref(v_m_1880_);
return v_res_1881_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__2(lean_object* v_n_1882_, lean_object* v_as_1883_, size_t v_lo_1884_, size_t v_hi_1885_, size_t v_i_1886_, size_t v_k_1887_, lean_object* v_hli_1888_, lean_object* v_hik_1889_, lean_object* v_hkh_1890_, lean_object* v_hhn_1891_){
_start:
{
lean_object* v___x_1892_; 
v___x_1892_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__2___redArg(v_as_1883_, v_lo_1884_, v_hi_1885_, v_i_1886_, v_k_1887_);
return v___x_1892_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__2___boxed(lean_object* v_n_1893_, lean_object* v_as_1894_, lean_object* v_lo_1895_, lean_object* v_hi_1896_, lean_object* v_i_1897_, lean_object* v_k_1898_, lean_object* v_hli_1899_, lean_object* v_hik_1900_, lean_object* v_hkh_1901_, lean_object* v_hhn_1902_){
_start:
{
size_t v_lo_boxed_1903_; size_t v_hi_boxed_1904_; size_t v_i_boxed_1905_; size_t v_k_boxed_1906_; lean_object* v_res_1907_; 
v_lo_boxed_1903_ = lean_unbox_usize(v_lo_1895_);
lean_dec(v_lo_1895_);
v_hi_boxed_1904_ = lean_unbox_usize(v_hi_1896_);
lean_dec(v_hi_1896_);
v_i_boxed_1905_ = lean_unbox_usize(v_i_1897_);
lean_dec(v_i_1897_);
v_k_boxed_1906_ = lean_unbox_usize(v_k_1898_);
lean_dec(v_k_1898_);
v_res_1907_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__2(v_n_1893_, v_as_1894_, v_lo_boxed_1903_, v_hi_boxed_1904_, v_i_boxed_1905_, v_k_boxed_1906_, v_hli_1899_, v_hik_1900_, v_hkh_1901_, v_hhn_1902_);
lean_dec(v_n_1893_);
return v_res_1907_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3(lean_object* v_00_u03b2_1908_, lean_object* v_x_1909_, lean_object* v_x_1910_, lean_object* v_x_1911_){
_start:
{
lean_object* v___x_1912_; 
v___x_1912_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3___redArg(v_x_1909_, v_x_1910_, v_x_1911_);
return v___x_1912_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0_spec__0(lean_object* v_00_u03b2_1913_, lean_object* v_x_1914_, size_t v_x_1915_, lean_object* v_x_1916_){
_start:
{
uint8_t v___x_1917_; 
v___x_1917_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0_spec__0___redArg(v_x_1914_, v_x_1915_, v_x_1916_);
return v___x_1917_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object* v_00_u03b2_1918_, lean_object* v_x_1919_, lean_object* v_x_1920_, lean_object* v_x_1921_){
_start:
{
size_t v_x_1711__boxed_1922_; uint8_t v_res_1923_; lean_object* v_r_1924_; 
v_x_1711__boxed_1922_ = lean_unbox_usize(v_x_1920_);
lean_dec(v_x_1920_);
v_res_1923_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0_spec__0(v_00_u03b2_1918_, v_x_1919_, v_x_1711__boxed_1922_, v_x_1921_);
lean_dec(v_x_1921_);
lean_dec_ref(v_x_1919_);
v_r_1924_ = lean_box(v_res_1923_);
return v_r_1924_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2(lean_object* v_00_u03c3_1925_, lean_object* v_00_u03b2_1926_, lean_object* v_map_1927_, lean_object* v_f_1928_, lean_object* v_init_1929_){
_start:
{
lean_object* v___x_1930_; 
v___x_1930_ = l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2___redArg(v_map_1927_, v_f_1928_, v_init_1929_);
return v___x_1930_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2___boxed(lean_object* v_00_u03c3_1931_, lean_object* v_00_u03b2_1932_, lean_object* v_map_1933_, lean_object* v_f_1934_, lean_object* v_init_1935_){
_start:
{
lean_object* v_res_1936_; 
v_res_1936_ = l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2(v_00_u03c3_1931_, v_00_u03b2_1932_, v_map_1933_, v_f_1934_, v_init_1935_);
lean_dec_ref(v_map_1933_);
return v_res_1936_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__5(lean_object* v_00_u03b2_1937_, lean_object* v_x_1938_, size_t v_x_1939_, size_t v_x_1940_, lean_object* v_x_1941_, lean_object* v_x_1942_){
_start:
{
lean_object* v___x_1943_; 
v___x_1943_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__5___redArg(v_x_1938_, v_x_1939_, v_x_1940_, v_x_1941_, v_x_1942_);
return v___x_1943_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__5___boxed(lean_object* v_00_u03b2_1944_, lean_object* v_x_1945_, lean_object* v_x_1946_, lean_object* v_x_1947_, lean_object* v_x_1948_, lean_object* v_x_1949_){
_start:
{
size_t v_x_1724__boxed_1950_; size_t v_x_1725__boxed_1951_; lean_object* v_res_1952_; 
v_x_1724__boxed_1950_ = lean_unbox_usize(v_x_1946_);
lean_dec(v_x_1946_);
v_x_1725__boxed_1951_ = lean_unbox_usize(v_x_1947_);
lean_dec(v_x_1947_);
v_res_1952_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__5(v_00_u03b2_1944_, v_x_1945_, v_x_1724__boxed_1950_, v_x_1725__boxed_1951_, v_x_1948_, v_x_1949_);
return v_res_1952_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1953_, lean_object* v_keys_1954_, lean_object* v_vals_1955_, lean_object* v_heq_1956_, lean_object* v_k_1957_, uint8_t v_miss_1958_, size_t v_i_1959_){
_start:
{
uint8_t v___x_1960_; 
v___x_1960_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0_spec__0_spec__1___redArg(v_keys_1954_, v_k_1957_, v_miss_1958_, v_i_1959_);
return v___x_1960_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_1961_, lean_object* v_keys_1962_, lean_object* v_vals_1963_, lean_object* v_heq_1964_, lean_object* v_k_1965_, lean_object* v_miss_1966_, lean_object* v_i_1967_){
_start:
{
uint8_t v_miss_boxed_1968_; size_t v_i_boxed_1969_; uint8_t v_res_1970_; lean_object* v_r_1971_; 
v_miss_boxed_1968_ = lean_unbox(v_miss_1966_);
v_i_boxed_1969_ = lean_unbox_usize(v_i_1967_);
lean_dec(v_i_1967_);
v_res_1970_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0_spec__0_spec__1(v_00_u03b2_1961_, v_keys_1962_, v_vals_1963_, v_heq_1964_, v_k_1965_, v_miss_boxed_1968_, v_i_boxed_1969_);
lean_dec(v_k_1965_);
lean_dec_ref(v_vals_1963_);
lean_dec_ref(v_keys_1962_);
v_r_1971_ = lean_box(v_res_1970_);
return v_r_1971_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4___redArg(lean_object* v_map_1972_, lean_object* v_f_1973_, lean_object* v_init_1974_){
_start:
{
lean_object* v___x_1975_; 
v___x_1975_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7___redArg(v_f_1973_, v_map_1972_, v_init_1974_);
return v___x_1975_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4___redArg___boxed(lean_object* v_map_1976_, lean_object* v_f_1977_, lean_object* v_init_1978_){
_start:
{
lean_object* v_res_1979_; 
v_res_1979_ = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4___redArg(v_map_1976_, v_f_1977_, v_init_1978_);
lean_dec_ref(v_map_1976_);
return v_res_1979_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4(lean_object* v_00_u03c3_1980_, lean_object* v_00_u03b2_1981_, lean_object* v_map_1982_, lean_object* v_f_1983_, lean_object* v_init_1984_){
_start:
{
lean_object* v___x_1985_; 
v___x_1985_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7___redArg(v_f_1983_, v_map_1982_, v_init_1984_);
return v___x_1985_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4___boxed(lean_object* v_00_u03c3_1986_, lean_object* v_00_u03b2_1987_, lean_object* v_map_1988_, lean_object* v_f_1989_, lean_object* v_init_1990_){
_start:
{
lean_object* v_res_1991_; 
v_res_1991_ = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4(v_00_u03c3_1986_, v_00_u03b2_1987_, v_map_1988_, v_f_1989_, v_init_1990_);
lean_dec_ref(v_map_1988_);
return v_res_1991_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__5_spec__8(lean_object* v_00_u03b2_1992_, lean_object* v_n_1993_, lean_object* v_k_1994_, lean_object* v_v_1995_){
_start:
{
lean_object* v___x_1996_; 
v___x_1996_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__5_spec__8___redArg(v_n_1993_, v_k_1994_, v_v_1995_);
return v___x_1996_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__5_spec__9(lean_object* v_00_u03b2_1997_, size_t v_depth_1998_, lean_object* v_keys_1999_, lean_object* v_vals_2000_, lean_object* v_heq_2001_, lean_object* v_i_2002_, lean_object* v_entries_2003_){
_start:
{
lean_object* v___x_2004_; 
v___x_2004_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__5_spec__9___redArg(v_depth_1998_, v_keys_1999_, v_vals_2000_, v_i_2002_, v_entries_2003_);
return v___x_2004_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__5_spec__9___boxed(lean_object* v_00_u03b2_2005_, lean_object* v_depth_2006_, lean_object* v_keys_2007_, lean_object* v_vals_2008_, lean_object* v_heq_2009_, lean_object* v_i_2010_, lean_object* v_entries_2011_){
_start:
{
size_t v_depth_boxed_2012_; lean_object* v_res_2013_; 
v_depth_boxed_2012_ = lean_unbox_usize(v_depth_2006_);
lean_dec(v_depth_2006_);
v_res_2013_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__5_spec__9(v_00_u03b2_2005_, v_depth_boxed_2012_, v_keys_2007_, v_vals_2008_, v_heq_2009_, v_i_2010_, v_entries_2011_);
lean_dec_ref(v_vals_2008_);
lean_dec_ref(v_keys_2007_);
return v_res_2013_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7(lean_object* v_00_u03c3_2014_, lean_object* v_00_u03b1_2015_, lean_object* v_00_u03b2_2016_, lean_object* v_f_2017_, lean_object* v_x_2018_, lean_object* v_x_2019_){
_start:
{
lean_object* v___x_2020_; 
v___x_2020_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7___redArg(v_f_2017_, v_x_2018_, v_x_2019_);
return v___x_2020_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7___boxed(lean_object* v_00_u03c3_2021_, lean_object* v_00_u03b1_2022_, lean_object* v_00_u03b2_2023_, lean_object* v_f_2024_, lean_object* v_x_2025_, lean_object* v_x_2026_){
_start:
{
lean_object* v_res_2027_; 
v_res_2027_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7(v_00_u03c3_2021_, v_00_u03b1_2022_, v_00_u03b2_2023_, v_f_2024_, v_x_2025_, v_x_2026_);
lean_dec_ref(v_x_2025_);
return v_res_2027_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__5_spec__8_spec__10(lean_object* v_00_u03b2_2028_, lean_object* v_x_2029_, lean_object* v_x_2030_, lean_object* v_x_2031_, lean_object* v_x_2032_){
_start:
{
lean_object* v___x_2033_; 
v___x_2033_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__5_spec__8_spec__10___redArg(v_x_2029_, v_x_2030_, v_x_2031_, v_x_2032_);
return v___x_2033_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7_spec__9(lean_object* v_00_u03b1_2034_, lean_object* v_00_u03b2_2035_, lean_object* v_00_u03c3_2036_, lean_object* v_f_2037_, lean_object* v_as_2038_, size_t v_i_2039_, size_t v_stop_2040_, lean_object* v_b_2041_){
_start:
{
lean_object* v___x_2042_; 
v___x_2042_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7_spec__9___redArg(v_f_2037_, v_as_2038_, v_i_2039_, v_stop_2040_, v_b_2041_);
return v___x_2042_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7_spec__9___boxed(lean_object* v_00_u03b1_2043_, lean_object* v_00_u03b2_2044_, lean_object* v_00_u03c3_2045_, lean_object* v_f_2046_, lean_object* v_as_2047_, lean_object* v_i_2048_, lean_object* v_stop_2049_, lean_object* v_b_2050_){
_start:
{
size_t v_i_boxed_2051_; size_t v_stop_boxed_2052_; lean_object* v_res_2053_; 
v_i_boxed_2051_ = lean_unbox_usize(v_i_2048_);
lean_dec(v_i_2048_);
v_stop_boxed_2052_ = lean_unbox_usize(v_stop_2049_);
lean_dec(v_stop_2049_);
v_res_2053_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7_spec__9(v_00_u03b1_2043_, v_00_u03b2_2044_, v_00_u03c3_2045_, v_f_2046_, v_as_2047_, v_i_boxed_2051_, v_stop_boxed_2052_, v_b_2050_);
lean_dec_ref(v_as_2047_);
return v_res_2053_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7_spec__10(lean_object* v_00_u03c3_2054_, lean_object* v_00_u03b1_2055_, lean_object* v_00_u03b2_2056_, lean_object* v_f_2057_, lean_object* v_keys_2058_, lean_object* v_vals_2059_, lean_object* v_heq_2060_, lean_object* v_i_2061_, lean_object* v_acc_2062_){
_start:
{
lean_object* v___x_2063_; 
v___x_2063_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7_spec__10___redArg(v_f_2057_, v_keys_2058_, v_vals_2059_, v_i_2061_, v_acc_2062_);
return v___x_2063_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7_spec__10___boxed(lean_object* v_00_u03c3_2064_, lean_object* v_00_u03b1_2065_, lean_object* v_00_u03b2_2066_, lean_object* v_f_2067_, lean_object* v_keys_2068_, lean_object* v_vals_2069_, lean_object* v_heq_2070_, lean_object* v_i_2071_, lean_object* v_acc_2072_){
_start:
{
lean_object* v_res_2073_; 
v_res_2073_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7_spec__10(v_00_u03c3_2064_, v_00_u03b1_2065_, v_00_u03b2_2066_, v_f_2067_, v_keys_2068_, v_vals_2069_, v_heq_2070_, v_i_2071_, v_acc_2072_);
lean_dec_ref(v_vals_2069_);
lean_dec_ref(v_keys_2068_);
return v_res_2073_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_addFunctionSummary___lam__0(lean_object* v_addEntryFn_2074_, lean_object* v___x_2075_, lean_object* v_s_2076_){
_start:
{
lean_object* v_importedEntries_2077_; lean_object* v_state_2078_; lean_object* v___x_2080_; uint8_t v_isShared_2081_; uint8_t v_isSharedCheck_2086_; 
v_importedEntries_2077_ = lean_ctor_get(v_s_2076_, 0);
v_state_2078_ = lean_ctor_get(v_s_2076_, 1);
v_isSharedCheck_2086_ = !lean_is_exclusive(v_s_2076_);
if (v_isSharedCheck_2086_ == 0)
{
v___x_2080_ = v_s_2076_;
v_isShared_2081_ = v_isSharedCheck_2086_;
goto v_resetjp_2079_;
}
else
{
lean_inc(v_state_2078_);
lean_inc(v_importedEntries_2077_);
lean_dec(v_s_2076_);
v___x_2080_ = lean_box(0);
v_isShared_2081_ = v_isSharedCheck_2086_;
goto v_resetjp_2079_;
}
v_resetjp_2079_:
{
lean_object* v_state_2082_; lean_object* v___x_2084_; 
v_state_2082_ = lean_apply_2(v_addEntryFn_2074_, v_state_2078_, v___x_2075_);
if (v_isShared_2081_ == 0)
{
lean_ctor_set(v___x_2080_, 1, v_state_2082_);
v___x_2084_ = v___x_2080_;
goto v_reusejp_2083_;
}
else
{
lean_object* v_reuseFailAlloc_2085_; 
v_reuseFailAlloc_2085_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2085_, 0, v_importedEntries_2077_);
lean_ctor_set(v_reuseFailAlloc_2085_, 1, v_state_2082_);
v___x_2084_ = v_reuseFailAlloc_2085_;
goto v_reusejp_2083_;
}
v_reusejp_2083_:
{
return v___x_2084_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_addFunctionSummary(lean_object* v_env_2087_, lean_object* v_fid_2088_, lean_object* v_v_2089_){
_start:
{
lean_object* v___x_2090_; lean_object* v_toEnvExtension_2091_; lean_object* v_addEntryFn_2092_; lean_object* v_asyncMode_2093_; uint8_t v_logWrites_2094_; lean_object* v___x_2095_; lean_object* v___f_2096_; lean_object* v___x_2097_; uint8_t v___x_2098_; 
v___x_2090_ = l_Lean_Compiler_LCNF_UnreachableBranches_functionSummariesExt;
v_toEnvExtension_2091_ = lean_ctor_get(v___x_2090_, 0);
v_addEntryFn_2092_ = lean_ctor_get(v___x_2090_, 3);
v_asyncMode_2093_ = lean_ctor_get(v_toEnvExtension_2091_, 2);
v_logWrites_2094_ = lean_ctor_get_uint8(v_toEnvExtension_2091_, sizeof(void*)*6);
v___x_2095_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2095_, 0, v_fid_2088_);
lean_ctor_set(v___x_2095_, 1, v_v_2089_);
lean_inc(v_addEntryFn_2092_);
v___f_2096_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_UnreachableBranches_addFunctionSummary___lam__0), 3, 2);
lean_closure_set(v___f_2096_, 0, v_addEntryFn_2092_);
lean_closure_set(v___f_2096_, 1, v___x_2095_);
v___x_2097_ = lean_box(0);
v___x_2098_ = 1;
if (v_logWrites_2094_ == 0)
{
lean_object* v___x_2099_; 
lean_inc_ref(v_toEnvExtension_2091_);
v___x_2099_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2091_, v_env_2087_, v___f_2096_, v_asyncMode_2093_, v___x_2097_, v___x_2098_);
return v___x_2099_;
}
else
{
lean_object* v___x_2100_; lean_object* v___x_2101_; 
lean_inc_ref_n(v_toEnvExtension_2091_, 2);
v___x_2100_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_2091_, v_env_2087_);
lean_dec_ref(v_env_2087_);
v___x_2101_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2091_, v___x_2100_, v___f_2096_, v_asyncMode_2093_, v___x_2097_, v___x_2098_);
return v___x_2101_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_2102_, lean_object* v_vals_2103_, lean_object* v_k_2104_, lean_object* v_miss_2105_, size_t v_i_2106_){
_start:
{
size_t v___x_2107_; uint8_t v___x_2108_; 
v___x_2107_ = lean_array_size(v_keys_2102_);
v___x_2108_ = lean_usize_dec_lt(v_i_2106_, v___x_2107_);
if (v___x_2108_ == 0)
{
lean_inc(v_miss_2105_);
return v_miss_2105_;
}
else
{
lean_object* v_key_2109_; uint8_t v___x_2110_; 
v_key_2109_ = lean_array_uget_borrowed(v_keys_2102_, v_i_2106_);
v___x_2110_ = lean_name_eq(v_k_2104_, v_key_2109_);
if (v___x_2110_ == 0)
{
size_t v___x_2111_; size_t v___x_2112_; 
v___x_2111_ = ((size_t)1ULL);
v___x_2112_ = lean_usize_add(v_i_2106_, v___x_2111_);
v_i_2106_ = v___x_2112_;
goto _start;
}
else
{
lean_object* v___x_2114_; lean_object* v___x_2115_; 
v___x_2114_ = lean_array_uget_borrowed(v_vals_2103_, v_i_2106_);
lean_inc(v___x_2114_);
v___x_2115_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2115_, 0, v___x_2114_);
return v___x_2115_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_2116_, lean_object* v_vals_2117_, lean_object* v_k_2118_, lean_object* v_miss_2119_, lean_object* v_i_2120_){
_start:
{
size_t v_i_boxed_2121_; lean_object* v_res_2122_; 
v_i_boxed_2121_ = lean_unbox_usize(v_i_2120_);
lean_dec(v_i_2120_);
v_res_2122_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0_spec__0_spec__1___redArg(v_keys_2116_, v_vals_2117_, v_k_2118_, v_miss_2119_, v_i_boxed_2121_);
lean_dec(v_miss_2119_);
lean_dec(v_k_2118_);
lean_dec_ref(v_vals_2117_);
lean_dec_ref(v_keys_2116_);
return v_res_2122_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0_spec__0___redArg(lean_object* v_x_2123_, size_t v_x_2124_, lean_object* v_x_2125_){
_start:
{
if (lean_ptr_tag(v_x_2123_) == 0)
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
case 2:
{
lean_object* v___x_2141_; 
v___x_2141_ = lean_box(0);
return v___x_2141_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_2142_; lean_object* v_vs_2143_; lean_object* v___x_2144_; size_t v_i_2145_; lean_object* v___x_2146_; 
v_ks_2142_ = lean_ctor_get(v_x_2123_, 0);
v_vs_2143_ = lean_ctor_get(v_x_2123_, 1);
v___x_2144_ = lean_box(0);
v_i_2145_ = ((size_t)0ULL);
v___x_2146_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0_spec__0_spec__1___redArg(v_ks_2142_, v_vs_2143_, v_x_2125_, v___x_2144_, v_i_2145_);
return v___x_2146_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0_spec__0___redArg___boxed(lean_object* v_x_2147_, lean_object* v_x_2148_, lean_object* v_x_2149_){
_start:
{
size_t v_x_428__boxed_2150_; lean_object* v_res_2151_; 
v_x_428__boxed_2150_ = lean_unbox_usize(v_x_2148_);
lean_dec(v_x_2148_);
v_res_2151_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0_spec__0___redArg(v_x_2147_, v_x_428__boxed_2150_, v_x_2149_);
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
v___x_2171_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__2_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_(v_a_2170_, v_k_2164_);
if (v___x_2171_ == 0)
{
uint8_t v___x_2172_; 
lean_dec(v_x_2166_);
v___x_2172_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__2_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_(v_k_2164_, v_a_2170_);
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
size_t v_x_670__boxed_2287_; lean_object* v_res_2288_; 
v_x_670__boxed_2287_ = lean_unbox_usize(v_x_2285_);
lean_dec(v_x_2285_);
v_res_2288_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0_spec__0(v_00_u03b2_2283_, v_x_2284_, v_x_670__boxed_2287_, v_x_2286_);
lean_dec(v_x_2286_);
lean_dec_ref(v_x_2284_);
return v_res_2288_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_2289_, lean_object* v_keys_2290_, lean_object* v_vals_2291_, lean_object* v_heq_2292_, lean_object* v_k_2293_, lean_object* v_miss_2294_, size_t v_i_2295_){
_start:
{
lean_object* v___x_2296_; 
v___x_2296_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0_spec__0_spec__1___redArg(v_keys_2290_, v_vals_2291_, v_k_2293_, v_miss_2294_, v_i_2295_);
return v___x_2296_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_2297_, lean_object* v_keys_2298_, lean_object* v_vals_2299_, lean_object* v_heq_2300_, lean_object* v_k_2301_, lean_object* v_miss_2302_, lean_object* v_i_2303_){
_start:
{
size_t v_i_boxed_2304_; lean_object* v_res_2305_; 
v_i_boxed_2304_ = lean_unbox_usize(v_i_2303_);
lean_dec(v_i_2303_);
v_res_2305_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0_spec__0_spec__1(v_00_u03b2_2297_, v_keys_2298_, v_vals_2299_, v_heq_2300_, v_k_2301_, v_miss_2302_, v_i_boxed_2304_);
lean_dec(v_miss_2302_);
lean_dec(v_k_2301_);
lean_dec_ref(v_vals_2299_);
lean_dec_ref(v_keys_2298_);
return v_res_2305_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_UnreachableBranches_getAssignment___redArg___closed__0(void){
_start:
{
lean_object* v___x_2306_; 
v___x_2306_ = l_Std_HashMap_instInhabited___redArg();
return v___x_2306_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_getAssignment___redArg(lean_object* v_a_2307_, lean_object* v_a_2308_){
_start:
{
lean_object* v___x_2310_; lean_object* v___x_2311_; lean_object* v_assignments_2312_; lean_object* v_currFnIdx_2313_; lean_object* v___x_2314_; lean_object* v___x_2315_; 
v___x_2310_ = lean_obj_once(&l_Lean_Compiler_LCNF_UnreachableBranches_getAssignment___redArg___closed__0, &l_Lean_Compiler_LCNF_UnreachableBranches_getAssignment___redArg___closed__0_once, _init_l_Lean_Compiler_LCNF_UnreachableBranches_getAssignment___redArg___closed__0);
v___x_2311_ = lean_st_ref_get(v_a_2308_);
v_assignments_2312_ = lean_ctor_get(v___x_2311_, 0);
lean_inc_ref(v_assignments_2312_);
lean_dec(v___x_2311_);
v_currFnIdx_2313_ = lean_ctor_get(v_a_2307_, 1);
v___x_2314_ = lean_array_get(v___x_2310_, v_assignments_2312_, v_currFnIdx_2313_);
lean_dec_ref(v_assignments_2312_);
v___x_2315_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2315_, 0, v___x_2314_);
return v___x_2315_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_getAssignment___redArg___boxed(lean_object* v_a_2316_, lean_object* v_a_2317_, lean_object* v_a_2318_){
_start:
{
lean_object* v_res_2319_; 
v_res_2319_ = l_Lean_Compiler_LCNF_UnreachableBranches_getAssignment___redArg(v_a_2316_, v_a_2317_);
lean_dec(v_a_2317_);
lean_dec_ref(v_a_2316_);
return v_res_2319_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_getAssignment(lean_object* v_a_2320_, lean_object* v_a_2321_, lean_object* v_a_2322_, lean_object* v_a_2323_, lean_object* v_a_2324_, lean_object* v_a_2325_){
_start:
{
lean_object* v___x_2327_; 
v___x_2327_ = l_Lean_Compiler_LCNF_UnreachableBranches_getAssignment___redArg(v_a_2320_, v_a_2321_);
return v___x_2327_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_getAssignment___boxed(lean_object* v_a_2328_, lean_object* v_a_2329_, lean_object* v_a_2330_, lean_object* v_a_2331_, lean_object* v_a_2332_, lean_object* v_a_2333_, lean_object* v_a_2334_){
_start:
{
lean_object* v_res_2335_; 
v_res_2335_ = l_Lean_Compiler_LCNF_UnreachableBranches_getAssignment(v_a_2328_, v_a_2329_, v_a_2330_, v_a_2331_, v_a_2332_, v_a_2333_);
lean_dec(v_a_2333_);
lean_dec_ref(v_a_2332_);
lean_dec(v_a_2331_);
lean_dec_ref(v_a_2330_);
lean_dec(v_a_2329_);
lean_dec_ref(v_a_2328_);
return v_res_2335_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_getFunVal___redArg(lean_object* v_funIdx_2336_, lean_object* v_a_2337_){
_start:
{
lean_object* v___x_2339_; lean_object* v___x_2340_; lean_object* v_funVals_2341_; lean_object* v___x_2342_; lean_object* v___x_2343_; 
v___x_2339_ = lean_box(0);
v___x_2340_ = lean_st_ref_get(v_a_2337_);
v_funVals_2341_ = lean_ctor_get(v___x_2340_, 1);
lean_inc_ref(v_funVals_2341_);
lean_dec(v___x_2340_);
v___x_2342_ = lean_array_get(v___x_2339_, v_funVals_2341_, v_funIdx_2336_);
lean_dec_ref(v_funVals_2341_);
v___x_2343_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2343_, 0, v___x_2342_);
return v___x_2343_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_getFunVal___redArg___boxed(lean_object* v_funIdx_2344_, lean_object* v_a_2345_, lean_object* v_a_2346_){
_start:
{
lean_object* v_res_2347_; 
v_res_2347_ = l_Lean_Compiler_LCNF_UnreachableBranches_getFunVal___redArg(v_funIdx_2344_, v_a_2345_);
lean_dec(v_a_2345_);
lean_dec(v_funIdx_2344_);
return v_res_2347_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_getFunVal(lean_object* v_funIdx_2348_, lean_object* v_a_2349_, lean_object* v_a_2350_, lean_object* v_a_2351_, lean_object* v_a_2352_, lean_object* v_a_2353_, lean_object* v_a_2354_){
_start:
{
lean_object* v___x_2356_; 
v___x_2356_ = l_Lean_Compiler_LCNF_UnreachableBranches_getFunVal___redArg(v_funIdx_2348_, v_a_2350_);
return v___x_2356_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_getFunVal___boxed(lean_object* v_funIdx_2357_, lean_object* v_a_2358_, lean_object* v_a_2359_, lean_object* v_a_2360_, lean_object* v_a_2361_, lean_object* v_a_2362_, lean_object* v_a_2363_, lean_object* v_a_2364_){
_start:
{
lean_object* v_res_2365_; 
v_res_2365_ = l_Lean_Compiler_LCNF_UnreachableBranches_getFunVal(v_funIdx_2357_, v_a_2358_, v_a_2359_, v_a_2360_, v_a_2361_, v_a_2362_, v_a_2363_);
lean_dec(v_a_2363_);
lean_dec_ref(v_a_2362_);
lean_dec(v_a_2361_);
lean_dec_ref(v_a_2360_);
lean_dec(v_a_2359_);
lean_dec_ref(v_a_2358_);
lean_dec(v_funIdx_2357_);
return v_res_2365_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_findFunVal_x3f_spec__0(lean_object* v_declName_2366_, lean_object* v_as_2367_, lean_object* v_j_2368_){
_start:
{
lean_object* v___x_2369_; uint8_t v___x_2370_; 
v___x_2369_ = lean_array_get_size(v_as_2367_);
v___x_2370_ = lean_nat_dec_lt(v_j_2368_, v___x_2369_);
if (v___x_2370_ == 0)
{
lean_object* v___x_2371_; 
lean_dec(v_j_2368_);
v___x_2371_ = lean_box(0);
return v___x_2371_;
}
else
{
lean_object* v___x_2372_; lean_object* v_toSignature_2373_; lean_object* v_name_2374_; uint8_t v___x_2375_; 
v___x_2372_ = lean_array_fget_borrowed(v_as_2367_, v_j_2368_);
v_toSignature_2373_ = lean_ctor_get(v___x_2372_, 0);
v_name_2374_ = lean_ctor_get(v_toSignature_2373_, 0);
v___x_2375_ = lean_name_eq(v_name_2374_, v_declName_2366_);
if (v___x_2375_ == 0)
{
lean_object* v___x_2376_; lean_object* v___x_2377_; 
v___x_2376_ = lean_unsigned_to_nat(1u);
v___x_2377_ = lean_nat_add(v_j_2368_, v___x_2376_);
lean_dec(v_j_2368_);
v_j_2368_ = v___x_2377_;
goto _start;
}
else
{
lean_object* v___x_2379_; 
v___x_2379_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2379_, 0, v_j_2368_);
return v___x_2379_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_findFunVal_x3f_spec__0___boxed(lean_object* v_declName_2380_, lean_object* v_as_2381_, lean_object* v_j_2382_){
_start:
{
lean_object* v_res_2383_; 
v_res_2383_ = l_Array_findIdx_x3f_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_findFunVal_x3f_spec__0(v_declName_2380_, v_as_2381_, v_j_2382_);
lean_dec_ref(v_as_2381_);
lean_dec(v_declName_2380_);
return v_res_2383_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_findFunVal_x3f___redArg(lean_object* v_declName_2384_, lean_object* v_a_2385_, lean_object* v_a_2386_){
_start:
{
lean_object* v_decls_2388_; lean_object* v___x_2389_; lean_object* v___x_2390_; 
v_decls_2388_ = lean_ctor_get(v_a_2385_, 0);
v___x_2389_ = lean_unsigned_to_nat(0u);
v___x_2390_ = l_Array_findIdx_x3f_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_findFunVal_x3f_spec__0(v_declName_2384_, v_decls_2388_, v___x_2389_);
if (!lean_is_scalar(v___x_2390_))
{
lean_object* v_val_2393_; lean_object* v___x_2395_; uint8_t v_isShared_2396_; uint8_t v_isSharedCheck_2409_; 
v_val_2393_ = lean_ctor_get(v___x_2390_, 0);
v_isSharedCheck_2409_ = !lean_is_exclusive(v___x_2390_);
if (v_isSharedCheck_2409_ == 0)
{
v___x_2395_ = v___x_2390_;
v_isShared_2396_ = v_isSharedCheck_2409_;
goto v_resetjp_2394_;
}
else
{
lean_inc(v_val_2393_);
lean_dec(v___x_2390_);
v___x_2395_ = lean_box(0);
v_isShared_2396_ = v_isSharedCheck_2409_;
goto v_resetjp_2394_;
}
v_resetjp_2394_:
{
lean_object* v___x_2397_; lean_object* v_a_2398_; lean_object* v___x_2400_; uint8_t v_isShared_2401_; uint8_t v_isSharedCheck_2408_; 
v___x_2397_ = l_Lean_Compiler_LCNF_UnreachableBranches_getFunVal___redArg(v_val_2393_, v_a_2386_);
lean_dec(v_val_2393_);
v_a_2398_ = lean_ctor_get(v___x_2397_, 0);
v_isSharedCheck_2408_ = !lean_is_exclusive(v___x_2397_);
if (v_isSharedCheck_2408_ == 0)
{
v___x_2400_ = v___x_2397_;
v_isShared_2401_ = v_isSharedCheck_2408_;
goto v_resetjp_2399_;
}
else
{
lean_inc(v_a_2398_);
lean_dec(v___x_2397_);
v___x_2400_ = lean_box(0);
v_isShared_2401_ = v_isSharedCheck_2408_;
goto v_resetjp_2399_;
}
v_resetjp_2399_:
{
lean_object* v___x_2403_; 
if (v_isShared_2396_ == 0)
{
lean_ctor_set(v___x_2395_, 0, v_a_2398_);
v___x_2403_ = v___x_2395_;
goto v_reusejp_2402_;
}
else
{
lean_object* v_reuseFailAlloc_2407_; 
v_reuseFailAlloc_2407_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2407_, 0, v_a_2398_);
v___x_2403_ = v_reuseFailAlloc_2407_;
goto v_reusejp_2402_;
}
v_reusejp_2402_:
{
lean_object* v___x_2405_; 
if (v_isShared_2401_ == 0)
{
lean_ctor_set(v___x_2400_, 0, v___x_2403_);
v___x_2405_ = v___x_2400_;
goto v_reusejp_2404_;
}
else
{
lean_object* v_reuseFailAlloc_2406_; 
v_reuseFailAlloc_2406_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2406_, 0, v___x_2403_);
v___x_2405_ = v_reuseFailAlloc_2406_;
goto v_reusejp_2404_;
}
v_reusejp_2404_:
{
return v___x_2405_;
}
}
}
}
}
else
{
lean_object* v___x_2391_; lean_object* v___x_2392_; 
v___x_2391_ = lean_box(0);
v___x_2392_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2392_, 0, v___x_2391_);
return v___x_2392_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_findFunVal_x3f___redArg___boxed(lean_object* v_declName_2410_, lean_object* v_a_2411_, lean_object* v_a_2412_, lean_object* v_a_2413_){
_start:
{
lean_object* v_res_2414_; 
v_res_2414_ = l_Lean_Compiler_LCNF_UnreachableBranches_findFunVal_x3f___redArg(v_declName_2410_, v_a_2411_, v_a_2412_);
lean_dec(v_a_2412_);
lean_dec_ref(v_a_2411_);
lean_dec(v_declName_2410_);
return v_res_2414_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_findFunVal_x3f(lean_object* v_declName_2415_, lean_object* v_a_2416_, lean_object* v_a_2417_, lean_object* v_a_2418_, lean_object* v_a_2419_, lean_object* v_a_2420_, lean_object* v_a_2421_){
_start:
{
lean_object* v___x_2423_; 
v___x_2423_ = l_Lean_Compiler_LCNF_UnreachableBranches_findFunVal_x3f___redArg(v_declName_2415_, v_a_2416_, v_a_2417_);
return v___x_2423_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_findFunVal_x3f___boxed(lean_object* v_declName_2424_, lean_object* v_a_2425_, lean_object* v_a_2426_, lean_object* v_a_2427_, lean_object* v_a_2428_, lean_object* v_a_2429_, lean_object* v_a_2430_, lean_object* v_a_2431_){
_start:
{
lean_object* v_res_2432_; 
v_res_2432_ = l_Lean_Compiler_LCNF_UnreachableBranches_findFunVal_x3f(v_declName_2424_, v_a_2425_, v_a_2426_, v_a_2427_, v_a_2428_, v_a_2429_, v_a_2430_);
lean_dec(v_a_2430_);
lean_dec_ref(v_a_2429_);
lean_dec(v_a_2428_);
lean_dec_ref(v_a_2427_);
lean_dec(v_a_2426_);
lean_dec_ref(v_a_2425_);
lean_dec(v_declName_2424_);
return v_res_2432_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_modifyAssignment___redArg(lean_object* v_f_2433_, lean_object* v_a_2434_, lean_object* v_a_2435_){
_start:
{
lean_object* v_currFnIdx_2437_; lean_object* v___x_2438_; lean_object* v_assignments_2439_; lean_object* v_funVals_2440_; lean_object* v___x_2442_; uint8_t v_isShared_2443_; uint8_t v_isSharedCheck_2459_; 
v_currFnIdx_2437_ = lean_ctor_get(v_a_2434_, 1);
v___x_2438_ = lean_st_ref_take(v_a_2435_);
v_assignments_2439_ = lean_ctor_get(v___x_2438_, 0);
v_funVals_2440_ = lean_ctor_get(v___x_2438_, 1);
v_isSharedCheck_2459_ = !lean_is_exclusive(v___x_2438_);
if (v_isSharedCheck_2459_ == 0)
{
v___x_2442_ = v___x_2438_;
v_isShared_2443_ = v_isSharedCheck_2459_;
goto v_resetjp_2441_;
}
else
{
lean_inc(v_funVals_2440_);
lean_inc(v_assignments_2439_);
lean_dec(v___x_2438_);
v___x_2442_ = lean_box(0);
v_isShared_2443_ = v_isSharedCheck_2459_;
goto v_resetjp_2441_;
}
v_resetjp_2441_:
{
lean_object* v___x_2444_; lean_object* v___y_2446_; lean_object* v___x_2452_; uint8_t v___x_2453_; 
v___x_2444_ = lean_box(0);
v___x_2452_ = lean_array_get_size(v_assignments_2439_);
v___x_2453_ = lean_nat_dec_lt(v_currFnIdx_2437_, v___x_2452_);
if (v___x_2453_ == 0)
{
lean_dec_ref(v_f_2433_);
v___y_2446_ = v_assignments_2439_;
goto v___jp_2445_;
}
else
{
lean_object* v_xs_2454_; lean_object* v_v_2455_; lean_object* v_xs_x27_2456_; lean_object* v___x_2457_; lean_object* v___x_2458_; 
v_xs_2454_ = lean_ensure_exclusive_array(v_assignments_2439_);
v_v_2455_ = lean_array_fget_borrowed(v_xs_2454_, v_currFnIdx_2437_);
v_xs_x27_2456_ = lean_array_fset_exclusive_no_dec(v_xs_2454_, v_currFnIdx_2437_, v___x_2444_);
v___x_2457_ = lean_apply_1(v_f_2433_, v_v_2455_);
v___x_2458_ = lean_array_fset(v_xs_x27_2456_, v_currFnIdx_2437_, v___x_2457_);
v___y_2446_ = v___x_2458_;
goto v___jp_2445_;
}
v___jp_2445_:
{
lean_object* v___x_2448_; 
if (v_isShared_2443_ == 0)
{
lean_ctor_set(v___x_2442_, 0, v___y_2446_);
v___x_2448_ = v___x_2442_;
goto v_reusejp_2447_;
}
else
{
lean_object* v_reuseFailAlloc_2451_; 
v_reuseFailAlloc_2451_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2451_, 0, v___y_2446_);
lean_ctor_set(v_reuseFailAlloc_2451_, 1, v_funVals_2440_);
v___x_2448_ = v_reuseFailAlloc_2451_;
goto v_reusejp_2447_;
}
v_reusejp_2447_:
{
lean_object* v___x_2449_; lean_object* v___x_2450_; 
v___x_2449_ = lean_st_ref_put(v_a_2435_, v___x_2448_);
v___x_2450_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2450_, 0, v___x_2444_);
return v___x_2450_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_modifyAssignment___redArg___boxed(lean_object* v_f_2460_, lean_object* v_a_2461_, lean_object* v_a_2462_, lean_object* v_a_2463_){
_start:
{
lean_object* v_res_2464_; 
v_res_2464_ = l_Lean_Compiler_LCNF_UnreachableBranches_modifyAssignment___redArg(v_f_2460_, v_a_2461_, v_a_2462_);
lean_dec(v_a_2462_);
lean_dec_ref(v_a_2461_);
return v_res_2464_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_modifyAssignment(lean_object* v_f_2465_, lean_object* v_a_2466_, lean_object* v_a_2467_, lean_object* v_a_2468_, lean_object* v_a_2469_, lean_object* v_a_2470_, lean_object* v_a_2471_){
_start:
{
lean_object* v___x_2473_; 
v___x_2473_ = l_Lean_Compiler_LCNF_UnreachableBranches_modifyAssignment___redArg(v_f_2465_, v_a_2466_, v_a_2467_);
return v___x_2473_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_modifyAssignment___boxed(lean_object* v_f_2474_, lean_object* v_a_2475_, lean_object* v_a_2476_, lean_object* v_a_2477_, lean_object* v_a_2478_, lean_object* v_a_2479_, lean_object* v_a_2480_, lean_object* v_a_2481_){
_start:
{
lean_object* v_res_2482_; 
v_res_2482_ = l_Lean_Compiler_LCNF_UnreachableBranches_modifyAssignment(v_f_2474_, v_a_2475_, v_a_2476_, v_a_2477_, v_a_2478_, v_a_2479_, v_a_2480_);
lean_dec(v_a_2480_);
lean_dec_ref(v_a_2479_);
lean_dec(v_a_2478_);
lean_dec_ref(v_a_2477_);
lean_dec(v_a_2476_);
lean_dec_ref(v_a_2475_);
return v_res_2482_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0_spec__0___redArg(lean_object* v_a_2483_, lean_object* v_fallback_2484_, lean_object* v_x_2485_){
_start:
{
if (!lean_is_scalar(v_x_2485_))
{
lean_object* v_key_2486_; lean_object* v_value_2487_; lean_object* v_tail_2488_; uint8_t v___x_2489_; 
v_key_2486_ = lean_ctor_get(v_x_2485_, 0);
v_value_2487_ = lean_ctor_get(v_x_2485_, 1);
v_tail_2488_ = lean_ctor_get(v_x_2485_, 2);
v___x_2489_ = l_Lean_instBEqFVarId_beq(v_key_2486_, v_a_2483_);
if (v___x_2489_ == 0)
{
v_x_2485_ = v_tail_2488_;
goto _start;
}
else
{
lean_inc(v_value_2487_);
return v_value_2487_;
}
}
else
{
lean_inc(v_fallback_2484_);
return v_fallback_2484_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0_spec__0___redArg___boxed(lean_object* v_a_2491_, lean_object* v_fallback_2492_, lean_object* v_x_2493_){
_start:
{
lean_object* v_res_2494_; 
v_res_2494_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0_spec__0___redArg(v_a_2491_, v_fallback_2492_, v_x_2493_);
lean_dec(v_x_2493_);
lean_dec(v_fallback_2492_);
lean_dec(v_a_2491_);
return v_res_2494_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0___redArg(lean_object* v_m_2495_, lean_object* v_a_2496_, lean_object* v_fallback_2497_){
_start:
{
lean_object* v_buckets_2498_; lean_object* v___x_2499_; uint64_t v___x_2500_; uint64_t v___x_2501_; uint64_t v___x_2502_; uint64_t v_fold_2503_; uint64_t v___x_2504_; uint64_t v___x_2505_; uint64_t v___x_2506_; size_t v___x_2507_; size_t v___x_2508_; size_t v___x_2509_; size_t v___x_2510_; size_t v___x_2511_; lean_object* v___x_2512_; lean_object* v___x_2513_; 
v_buckets_2498_ = lean_ctor_get(v_m_2495_, 1);
v___x_2499_ = lean_array_get_size(v_buckets_2498_);
v___x_2500_ = l_Lean_instHashableFVarId_hash(v_a_2496_);
v___x_2501_ = 32ULL;
v___x_2502_ = lean_uint64_shift_right(v___x_2500_, v___x_2501_);
v_fold_2503_ = lean_uint64_xor(v___x_2500_, v___x_2502_);
v___x_2504_ = 16ULL;
v___x_2505_ = lean_uint64_shift_right(v_fold_2503_, v___x_2504_);
v___x_2506_ = lean_uint64_xor(v_fold_2503_, v___x_2505_);
v___x_2507_ = lean_uint64_to_usize(v___x_2506_);
v___x_2508_ = lean_usize_of_nat(v___x_2499_);
v___x_2509_ = ((size_t)1ULL);
v___x_2510_ = lean_usize_sub(v___x_2508_, v___x_2509_);
v___x_2511_ = lean_usize_land(v___x_2507_, v___x_2510_);
v___x_2512_ = lean_array_uget_borrowed(v_buckets_2498_, v___x_2511_);
v___x_2513_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0_spec__0___redArg(v_a_2496_, v_fallback_2497_, v___x_2512_);
return v___x_2513_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0___redArg___boxed(lean_object* v_m_2514_, lean_object* v_a_2515_, lean_object* v_fallback_2516_){
_start:
{
lean_object* v_res_2517_; 
v_res_2517_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0___redArg(v_m_2514_, v_a_2515_, v_fallback_2516_);
lean_dec(v_fallback_2516_);
lean_dec(v_a_2515_);
lean_dec_ref(v_m_2514_);
return v_res_2517_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_findVarValue___redArg(lean_object* v_var_2518_, lean_object* v_a_2519_, lean_object* v_a_2520_){
_start:
{
lean_object* v___x_2522_; lean_object* v_a_2523_; lean_object* v___x_2525_; uint8_t v_isShared_2526_; uint8_t v_isSharedCheck_2532_; 
v___x_2522_ = l_Lean_Compiler_LCNF_UnreachableBranches_getAssignment___redArg(v_a_2519_, v_a_2520_);
v_a_2523_ = lean_ctor_get(v___x_2522_, 0);
v_isSharedCheck_2532_ = !lean_is_exclusive(v___x_2522_);
if (v_isSharedCheck_2532_ == 0)
{
v___x_2525_ = v___x_2522_;
v_isShared_2526_ = v_isSharedCheck_2532_;
goto v_resetjp_2524_;
}
else
{
lean_inc(v_a_2523_);
lean_dec(v___x_2522_);
v___x_2525_ = lean_box(0);
v_isShared_2526_ = v_isSharedCheck_2532_;
goto v_resetjp_2524_;
}
v_resetjp_2524_:
{
lean_object* v___x_2527_; lean_object* v___x_2528_; lean_object* v___x_2530_; 
v___x_2527_ = lean_box(0);
v___x_2528_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0___redArg(v_a_2523_, v_var_2518_, v___x_2527_);
lean_dec(v_a_2523_);
if (v_isShared_2526_ == 0)
{
lean_ctor_set(v___x_2525_, 0, v___x_2528_);
v___x_2530_ = v___x_2525_;
goto v_reusejp_2529_;
}
else
{
lean_object* v_reuseFailAlloc_2531_; 
v_reuseFailAlloc_2531_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2531_, 0, v___x_2528_);
v___x_2530_ = v_reuseFailAlloc_2531_;
goto v_reusejp_2529_;
}
v_reusejp_2529_:
{
return v___x_2530_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_findVarValue___redArg___boxed(lean_object* v_var_2533_, lean_object* v_a_2534_, lean_object* v_a_2535_, lean_object* v_a_2536_){
_start:
{
lean_object* v_res_2537_; 
v_res_2537_ = l_Lean_Compiler_LCNF_UnreachableBranches_findVarValue___redArg(v_var_2533_, v_a_2534_, v_a_2535_);
lean_dec(v_a_2535_);
lean_dec_ref(v_a_2534_);
lean_dec(v_var_2533_);
return v_res_2537_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_findVarValue(lean_object* v_var_2538_, lean_object* v_a_2539_, lean_object* v_a_2540_, lean_object* v_a_2541_, lean_object* v_a_2542_, lean_object* v_a_2543_, lean_object* v_a_2544_){
_start:
{
lean_object* v___x_2546_; 
v___x_2546_ = l_Lean_Compiler_LCNF_UnreachableBranches_findVarValue___redArg(v_var_2538_, v_a_2539_, v_a_2540_);
return v___x_2546_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_findVarValue___boxed(lean_object* v_var_2547_, lean_object* v_a_2548_, lean_object* v_a_2549_, lean_object* v_a_2550_, lean_object* v_a_2551_, lean_object* v_a_2552_, lean_object* v_a_2553_, lean_object* v_a_2554_){
_start:
{
lean_object* v_res_2555_; 
v_res_2555_ = l_Lean_Compiler_LCNF_UnreachableBranches_findVarValue(v_var_2547_, v_a_2548_, v_a_2549_, v_a_2550_, v_a_2551_, v_a_2552_, v_a_2553_);
lean_dec(v_a_2553_);
lean_dec_ref(v_a_2552_);
lean_dec(v_a_2551_);
lean_dec_ref(v_a_2550_);
lean_dec(v_a_2549_);
lean_dec_ref(v_a_2548_);
lean_dec(v_var_2547_);
return v_res_2555_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0(lean_object* v_00_u03b2_2556_, lean_object* v_m_2557_, lean_object* v_a_2558_, lean_object* v_fallback_2559_){
_start:
{
lean_object* v___x_2560_; 
v___x_2560_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0___redArg(v_m_2557_, v_a_2558_, v_fallback_2559_);
return v___x_2560_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0___boxed(lean_object* v_00_u03b2_2561_, lean_object* v_m_2562_, lean_object* v_a_2563_, lean_object* v_fallback_2564_){
_start:
{
lean_object* v_res_2565_; 
v_res_2565_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0(v_00_u03b2_2561_, v_m_2562_, v_a_2563_, v_fallback_2564_);
lean_dec(v_fallback_2564_);
lean_dec(v_a_2563_);
lean_dec_ref(v_m_2562_);
return v_res_2565_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0_spec__0(lean_object* v_00_u03b2_2566_, lean_object* v_a_2567_, lean_object* v_fallback_2568_, lean_object* v_x_2569_){
_start:
{
lean_object* v___x_2570_; 
v___x_2570_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0_spec__0___redArg(v_a_2567_, v_fallback_2568_, v_x_2569_);
return v___x_2570_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0_spec__0___boxed(lean_object* v_00_u03b2_2571_, lean_object* v_a_2572_, lean_object* v_fallback_2573_, lean_object* v_x_2574_){
_start:
{
lean_object* v_res_2575_; 
v_res_2575_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0_spec__0(v_00_u03b2_2571_, v_a_2572_, v_fallback_2573_, v_x_2574_);
lean_dec(v_x_2574_);
lean_dec(v_fallback_2573_);
lean_dec(v_a_2572_);
return v_res_2575_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_findArgValue___redArg(lean_object* v_arg_2576_, lean_object* v_a_2577_, lean_object* v_a_2578_){
_start:
{
if (lean_obj_tag(v_arg_2576_) == 1)
{
lean_object* v_fvarId_2580_; lean_object* v___x_2581_; 
v_fvarId_2580_ = lean_ctor_get(v_arg_2576_, 0);
v___x_2581_ = l_Lean_Compiler_LCNF_UnreachableBranches_findVarValue___redArg(v_fvarId_2580_, v_a_2577_, v_a_2578_);
return v___x_2581_;
}
else
{
lean_object* v___x_2582_; lean_object* v___x_2583_; 
v___x_2582_ = lean_box(1);
v___x_2583_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2583_, 0, v___x_2582_);
return v___x_2583_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_findArgValue___redArg___boxed(lean_object* v_arg_2584_, lean_object* v_a_2585_, lean_object* v_a_2586_, lean_object* v_a_2587_){
_start:
{
lean_object* v_res_2588_; 
v_res_2588_ = l_Lean_Compiler_LCNF_UnreachableBranches_findArgValue___redArg(v_arg_2584_, v_a_2585_, v_a_2586_);
lean_dec(v_a_2586_);
lean_dec_ref(v_a_2585_);
lean_dec(v_arg_2584_);
return v_res_2588_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_findArgValue(lean_object* v_arg_2589_, lean_object* v_a_2590_, lean_object* v_a_2591_, lean_object* v_a_2592_, lean_object* v_a_2593_, lean_object* v_a_2594_, lean_object* v_a_2595_){
_start:
{
lean_object* v___x_2597_; 
v___x_2597_ = l_Lean_Compiler_LCNF_UnreachableBranches_findArgValue___redArg(v_arg_2589_, v_a_2590_, v_a_2591_);
return v___x_2597_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_findArgValue___boxed(lean_object* v_arg_2598_, lean_object* v_a_2599_, lean_object* v_a_2600_, lean_object* v_a_2601_, lean_object* v_a_2602_, lean_object* v_a_2603_, lean_object* v_a_2604_, lean_object* v_a_2605_){
_start:
{
lean_object* v_res_2606_; 
v_res_2606_ = l_Lean_Compiler_LCNF_UnreachableBranches_findArgValue(v_arg_2598_, v_a_2599_, v_a_2600_, v_a_2601_, v_a_2602_, v_a_2603_, v_a_2604_);
lean_dec(v_a_2604_);
lean_dec_ref(v_a_2603_);
lean_dec(v_a_2602_);
lean_dec_ref(v_a_2601_);
lean_dec(v_a_2600_);
lean_dec_ref(v_a_2599_);
lean_dec(v_arg_2598_);
return v_res_2606_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__2___redArg(lean_object* v_a_2607_, lean_object* v_b_2608_, lean_object* v_x_2609_){
_start:
{
if (!lean_is_scalar(v_x_2609_))
{
lean_object* v_key_2610_; lean_object* v_value_2611_; lean_object* v_tail_2612_; lean_object* v___x_2614_; uint8_t v_isShared_2615_; uint8_t v_isSharedCheck_2624_; 
v_key_2610_ = lean_ctor_get(v_x_2609_, 0);
v_value_2611_ = lean_ctor_get(v_x_2609_, 1);
v_tail_2612_ = lean_ctor_get(v_x_2609_, 2);
v_isSharedCheck_2624_ = !lean_is_exclusive(v_x_2609_);
if (v_isSharedCheck_2624_ == 0)
{
v___x_2614_ = v_x_2609_;
v_isShared_2615_ = v_isSharedCheck_2624_;
goto v_resetjp_2613_;
}
else
{
lean_inc(v_tail_2612_);
lean_inc(v_value_2611_);
lean_inc(v_key_2610_);
lean_dec(v_x_2609_);
v___x_2614_ = lean_box(0);
v_isShared_2615_ = v_isSharedCheck_2624_;
goto v_resetjp_2613_;
}
v_resetjp_2613_:
{
uint8_t v___x_2616_; 
v___x_2616_ = l_Lean_instBEqFVarId_beq(v_key_2610_, v_a_2607_);
if (v___x_2616_ == 0)
{
lean_object* v___x_2617_; lean_object* v___x_2619_; 
v___x_2617_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__2___redArg(v_a_2607_, v_b_2608_, v_tail_2612_);
if (v_isShared_2615_ == 0)
{
lean_ctor_set(v___x_2614_, 2, v___x_2617_);
v___x_2619_ = v___x_2614_;
goto v_reusejp_2618_;
}
else
{
lean_object* v_reuseFailAlloc_2620_; 
v_reuseFailAlloc_2620_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2620_, 0, v_key_2610_);
lean_ctor_set(v_reuseFailAlloc_2620_, 1, v_value_2611_);
lean_ctor_set(v_reuseFailAlloc_2620_, 2, v___x_2617_);
v___x_2619_ = v_reuseFailAlloc_2620_;
goto v_reusejp_2618_;
}
v_reusejp_2618_:
{
return v___x_2619_;
}
}
else
{
lean_object* v___x_2622_; 
lean_dec(v_value_2611_);
lean_dec(v_key_2610_);
if (v_isShared_2615_ == 0)
{
lean_ctor_set(v___x_2614_, 1, v_b_2608_);
lean_ctor_set(v___x_2614_, 0, v_a_2607_);
v___x_2622_ = v___x_2614_;
goto v_reusejp_2621_;
}
else
{
lean_object* v_reuseFailAlloc_2623_; 
v_reuseFailAlloc_2623_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2623_, 0, v_a_2607_);
lean_ctor_set(v_reuseFailAlloc_2623_, 1, v_b_2608_);
lean_ctor_set(v_reuseFailAlloc_2623_, 2, v_tail_2612_);
v___x_2622_ = v_reuseFailAlloc_2623_;
goto v_reusejp_2621_;
}
v_reusejp_2621_:
{
return v___x_2622_;
}
}
}
}
else
{
lean_dec(v_b_2608_);
lean_dec(v_a_2607_);
return v_x_2609_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__1_spec__2_spec__3___redArg(lean_object* v_x_2625_, lean_object* v_x_2626_){
_start:
{
if (!lean_is_scalar(v_x_2626_))
{
lean_object* v_key_2627_; lean_object* v_value_2628_; lean_object* v_tail_2629_; lean_object* v___x_2631_; uint8_t v_isShared_2632_; uint8_t v_isSharedCheck_2652_; 
v_key_2627_ = lean_ctor_get(v_x_2626_, 0);
v_value_2628_ = lean_ctor_get(v_x_2626_, 1);
v_tail_2629_ = lean_ctor_get(v_x_2626_, 2);
v_isSharedCheck_2652_ = !lean_is_exclusive(v_x_2626_);
if (v_isSharedCheck_2652_ == 0)
{
v___x_2631_ = v_x_2626_;
v_isShared_2632_ = v_isSharedCheck_2652_;
goto v_resetjp_2630_;
}
else
{
lean_inc(v_tail_2629_);
lean_inc(v_value_2628_);
lean_inc(v_key_2627_);
lean_dec(v_x_2626_);
v___x_2631_ = lean_box(0);
v_isShared_2632_ = v_isSharedCheck_2652_;
goto v_resetjp_2630_;
}
v_resetjp_2630_:
{
lean_object* v___x_2633_; uint64_t v___x_2634_; uint64_t v___x_2635_; uint64_t v___x_2636_; uint64_t v_fold_2637_; uint64_t v___x_2638_; uint64_t v___x_2639_; uint64_t v___x_2640_; size_t v___x_2641_; size_t v___x_2642_; size_t v___x_2643_; size_t v___x_2644_; size_t v___x_2645_; lean_object* v___x_2646_; lean_object* v___x_2648_; 
v___x_2633_ = lean_array_get_size(v_x_2625_);
v___x_2634_ = l_Lean_instHashableFVarId_hash(v_key_2627_);
v___x_2635_ = 32ULL;
v___x_2636_ = lean_uint64_shift_right(v___x_2634_, v___x_2635_);
v_fold_2637_ = lean_uint64_xor(v___x_2634_, v___x_2636_);
v___x_2638_ = 16ULL;
v___x_2639_ = lean_uint64_shift_right(v_fold_2637_, v___x_2638_);
v___x_2640_ = lean_uint64_xor(v_fold_2637_, v___x_2639_);
v___x_2641_ = lean_uint64_to_usize(v___x_2640_);
v___x_2642_ = lean_usize_of_nat(v___x_2633_);
v___x_2643_ = ((size_t)1ULL);
v___x_2644_ = lean_usize_sub(v___x_2642_, v___x_2643_);
v___x_2645_ = lean_usize_land(v___x_2641_, v___x_2644_);
v___x_2646_ = lean_array_uget_borrowed(v_x_2625_, v___x_2645_);
lean_inc(v___x_2646_);
if (v_isShared_2632_ == 0)
{
lean_ctor_set(v___x_2631_, 2, v___x_2646_);
v___x_2648_ = v___x_2631_;
goto v_reusejp_2647_;
}
else
{
lean_object* v_reuseFailAlloc_2651_; 
v_reuseFailAlloc_2651_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2651_, 0, v_key_2627_);
lean_ctor_set(v_reuseFailAlloc_2651_, 1, v_value_2628_);
lean_ctor_set(v_reuseFailAlloc_2651_, 2, v___x_2646_);
v___x_2648_ = v_reuseFailAlloc_2651_;
goto v_reusejp_2647_;
}
v_reusejp_2647_:
{
lean_object* v___x_2649_; 
v___x_2649_ = lean_array_uset(v_x_2625_, v___x_2645_, v___x_2648_);
v_x_2625_ = v___x_2649_;
v_x_2626_ = v_tail_2629_;
goto _start;
}
}
}
else
{
return v_x_2625_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__1_spec__2___redArg(lean_object* v_i_2653_, lean_object* v_source_2654_, lean_object* v_target_2655_){
_start:
{
lean_object* v___x_2656_; uint8_t v___x_2657_; 
v___x_2656_ = lean_array_get_size(v_source_2654_);
v___x_2657_ = lean_nat_dec_lt(v_i_2653_, v___x_2656_);
if (v___x_2657_ == 0)
{
lean_dec_ref(v_source_2654_);
lean_dec(v_i_2653_);
return v_target_2655_;
}
else
{
lean_object* v_xs_2658_; lean_object* v_es_2659_; lean_object* v___x_2660_; lean_object* v_source_2661_; lean_object* v_target_2662_; lean_object* v___x_2663_; lean_object* v___x_2664_; 
v_xs_2658_ = lean_ensure_exclusive_array(v_source_2654_);
v_es_2659_ = lean_array_fget_borrowed(v_xs_2658_, v_i_2653_);
v___x_2660_ = lean_box(0);
v_source_2661_ = lean_array_fset_exclusive_no_dec(v_xs_2658_, v_i_2653_, v___x_2660_);
v_target_2662_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__1_spec__2_spec__3___redArg(v_target_2655_, v_es_2659_);
v___x_2663_ = lean_unsigned_to_nat(1u);
v___x_2664_ = lean_nat_add(v_i_2653_, v___x_2663_);
lean_dec(v_i_2653_);
v_i_2653_ = v___x_2664_;
v_source_2654_ = v_source_2661_;
v_target_2655_ = v_target_2662_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__1___redArg(lean_object* v_data_2666_){
_start:
{
lean_object* v___x_2667_; lean_object* v___x_2668_; lean_object* v_nbuckets_2669_; lean_object* v___x_2670_; lean_object* v___x_2671_; lean_object* v___x_2672_; lean_object* v___x_2673_; lean_object* v___x_2674_; 
v___x_2667_ = lean_array_get_size(v_data_2666_);
v___x_2668_ = lean_unsigned_to_nat(2u);
v_nbuckets_2669_ = lean_nat_mul(v___x_2667_, v___x_2668_);
v___x_2670_ = lean_unsigned_to_nat(0u);
v___x_2671_ = lean_box(0);
v___x_2672_ = lean_mk_array(v_nbuckets_2669_, v___x_2671_);
v___x_2673_ = lean_array_propagate_mark(v_data_2666_, v___x_2672_);
v___x_2674_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__1_spec__2___redArg(v___x_2670_, v_data_2666_, v___x_2673_);
return v___x_2674_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__0___redArg(lean_object* v_a_2675_, lean_object* v_x_2676_){
_start:
{
if (!lean_is_scalar(v_x_2676_))
{
lean_object* v_key_2678_; lean_object* v_tail_2679_; uint8_t v___x_2680_; 
v_key_2678_ = lean_ctor_get(v_x_2676_, 0);
v_tail_2679_ = lean_ctor_get(v_x_2676_, 2);
v___x_2680_ = l_Lean_instBEqFVarId_beq(v_key_2678_, v_a_2675_);
if (v___x_2680_ == 0)
{
v_x_2676_ = v_tail_2679_;
goto _start;
}
else
{
return v___x_2680_;
}
}
else
{
uint8_t v___x_2677_; 
v___x_2677_ = 0;
return v___x_2677_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__0___redArg___boxed(lean_object* v_a_2682_, lean_object* v_x_2683_){
_start:
{
uint8_t v_res_2684_; lean_object* v_r_2685_; 
v_res_2684_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__0___redArg(v_a_2682_, v_x_2683_);
lean_dec(v_x_2683_);
lean_dec(v_a_2682_);
v_r_2685_ = lean_box(v_res_2684_);
return v_r_2685_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0___redArg(lean_object* v_m_2686_, lean_object* v_a_2687_, lean_object* v_b_2688_){
_start:
{
lean_object* v_size_2689_; lean_object* v_buckets_2690_; lean_object* v___x_2692_; uint8_t v_isShared_2693_; uint8_t v_isSharedCheck_2733_; 
v_size_2689_ = lean_ctor_get(v_m_2686_, 0);
v_buckets_2690_ = lean_ctor_get(v_m_2686_, 1);
v_isSharedCheck_2733_ = !lean_is_exclusive(v_m_2686_);
if (v_isSharedCheck_2733_ == 0)
{
v___x_2692_ = v_m_2686_;
v_isShared_2693_ = v_isSharedCheck_2733_;
goto v_resetjp_2691_;
}
else
{
lean_inc(v_buckets_2690_);
lean_inc(v_size_2689_);
lean_dec(v_m_2686_);
v___x_2692_ = lean_box(0);
v_isShared_2693_ = v_isSharedCheck_2733_;
goto v_resetjp_2691_;
}
v_resetjp_2691_:
{
lean_object* v___x_2694_; uint64_t v___x_2695_; uint64_t v___x_2696_; uint64_t v___x_2697_; uint64_t v_fold_2698_; uint64_t v___x_2699_; uint64_t v___x_2700_; uint64_t v___x_2701_; size_t v___x_2702_; size_t v___x_2703_; size_t v___x_2704_; size_t v___x_2705_; size_t v___x_2706_; lean_object* v_bkt_2707_; uint8_t v___x_2708_; 
v___x_2694_ = lean_array_get_size(v_buckets_2690_);
v___x_2695_ = l_Lean_instHashableFVarId_hash(v_a_2687_);
v___x_2696_ = 32ULL;
v___x_2697_ = lean_uint64_shift_right(v___x_2695_, v___x_2696_);
v_fold_2698_ = lean_uint64_xor(v___x_2695_, v___x_2697_);
v___x_2699_ = 16ULL;
v___x_2700_ = lean_uint64_shift_right(v_fold_2698_, v___x_2699_);
v___x_2701_ = lean_uint64_xor(v_fold_2698_, v___x_2700_);
v___x_2702_ = lean_uint64_to_usize(v___x_2701_);
v___x_2703_ = lean_usize_of_nat(v___x_2694_);
v___x_2704_ = ((size_t)1ULL);
v___x_2705_ = lean_usize_sub(v___x_2703_, v___x_2704_);
v___x_2706_ = lean_usize_land(v___x_2702_, v___x_2705_);
v_bkt_2707_ = lean_array_uget_borrowed(v_buckets_2690_, v___x_2706_);
v___x_2708_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__0___redArg(v_a_2687_, v_bkt_2707_);
if (v___x_2708_ == 0)
{
lean_object* v___x_2709_; lean_object* v_size_x27_2710_; lean_object* v___x_2711_; lean_object* v_buckets_x27_2712_; lean_object* v___x_2713_; lean_object* v___x_2714_; lean_object* v___x_2715_; lean_object* v___x_2716_; lean_object* v___x_2717_; uint8_t v___x_2718_; 
v___x_2709_ = lean_unsigned_to_nat(1u);
v_size_x27_2710_ = lean_nat_add(v_size_2689_, v___x_2709_);
lean_dec(v_size_2689_);
lean_inc(v_bkt_2707_);
v___x_2711_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2711_, 0, v_a_2687_);
lean_ctor_set(v___x_2711_, 1, v_b_2688_);
lean_ctor_set(v___x_2711_, 2, v_bkt_2707_);
v_buckets_x27_2712_ = lean_array_uset(v_buckets_2690_, v___x_2706_, v___x_2711_);
v___x_2713_ = lean_unsigned_to_nat(4u);
v___x_2714_ = lean_nat_mul(v_size_x27_2710_, v___x_2713_);
v___x_2715_ = lean_unsigned_to_nat(3u);
v___x_2716_ = lean_nat_div(v___x_2714_, v___x_2715_);
lean_dec(v___x_2714_);
v___x_2717_ = lean_array_get_size(v_buckets_x27_2712_);
v___x_2718_ = lean_nat_dec_le(v___x_2716_, v___x_2717_);
lean_dec(v___x_2716_);
if (v___x_2718_ == 0)
{
lean_object* v_val_2719_; lean_object* v___x_2721_; 
v_val_2719_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__1___redArg(v_buckets_x27_2712_);
if (v_isShared_2693_ == 0)
{
lean_ctor_set(v___x_2692_, 1, v_val_2719_);
lean_ctor_set(v___x_2692_, 0, v_size_x27_2710_);
v___x_2721_ = v___x_2692_;
goto v_reusejp_2720_;
}
else
{
lean_object* v_reuseFailAlloc_2722_; 
v_reuseFailAlloc_2722_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2722_, 0, v_size_x27_2710_);
lean_ctor_set(v_reuseFailAlloc_2722_, 1, v_val_2719_);
v___x_2721_ = v_reuseFailAlloc_2722_;
goto v_reusejp_2720_;
}
v_reusejp_2720_:
{
return v___x_2721_;
}
}
else
{
lean_object* v___x_2724_; 
if (v_isShared_2693_ == 0)
{
lean_ctor_set(v___x_2692_, 1, v_buckets_x27_2712_);
lean_ctor_set(v___x_2692_, 0, v_size_x27_2710_);
v___x_2724_ = v___x_2692_;
goto v_reusejp_2723_;
}
else
{
lean_object* v_reuseFailAlloc_2725_; 
v_reuseFailAlloc_2725_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2725_, 0, v_size_x27_2710_);
lean_ctor_set(v_reuseFailAlloc_2725_, 1, v_buckets_x27_2712_);
v___x_2724_ = v_reuseFailAlloc_2725_;
goto v_reusejp_2723_;
}
v_reusejp_2723_:
{
return v___x_2724_;
}
}
}
else
{
lean_object* v___x_2726_; lean_object* v_buckets_x27_2727_; lean_object* v___x_2728_; lean_object* v___x_2729_; lean_object* v___x_2731_; 
lean_inc(v_bkt_2707_);
v___x_2726_ = lean_box(0);
v_buckets_x27_2727_ = lean_array_uset(v_buckets_2690_, v___x_2706_, v___x_2726_);
v___x_2728_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__2___redArg(v_a_2687_, v_b_2688_, v_bkt_2707_);
v___x_2729_ = lean_array_uset(v_buckets_x27_2727_, v___x_2706_, v___x_2728_);
if (v_isShared_2693_ == 0)
{
lean_ctor_set(v___x_2692_, 1, v___x_2729_);
v___x_2731_ = v___x_2692_;
goto v_reusejp_2730_;
}
else
{
lean_object* v_reuseFailAlloc_2732_; 
v_reuseFailAlloc_2732_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2732_, 0, v_size_2689_);
lean_ctor_set(v_reuseFailAlloc_2732_, 1, v___x_2729_);
v___x_2731_ = v_reuseFailAlloc_2732_;
goto v_reusejp_2730_;
}
v_reusejp_2730_:
{
return v___x_2731_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment___redArg___lam__0(lean_object* v_var_2734_, lean_object* v___x_2735_, lean_object* v_x_2736_){
_start:
{
lean_object* v___x_2737_; 
v___x_2737_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0___redArg(v_x_2736_, v_var_2734_, v___x_2735_);
return v___x_2737_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment___redArg(lean_object* v_var_2738_, lean_object* v_newVal_2739_, lean_object* v_a_2740_, lean_object* v_a_2741_, lean_object* v_a_2742_){
_start:
{
lean_object* v___x_2744_; lean_object* v_env_2745_; lean_object* v___x_2746_; 
v___x_2744_ = lean_st_ref_get(v_a_2742_);
v_env_2745_ = lean_ctor_get(v___x_2744_, 0);
lean_inc_ref(v_env_2745_);
lean_dec(v___x_2744_);
v___x_2746_ = l_Lean_Compiler_LCNF_UnreachableBranches_findVarValue___redArg(v_var_2738_, v_a_2740_, v_a_2741_);
if (lean_ptr_tag(v___x_2746_) == 0)
{
lean_object* v_a_2747_; lean_object* v___x_2748_; lean_object* v___f_2749_; lean_object* v___x_2750_; 
v_a_2747_ = lean_ctor_get(v___x_2746_, 0);
lean_inc(v_a_2747_);
lean_dec_ref_known(v___x_2746_, 1);
v___x_2748_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_widening(v_env_2745_, v_a_2747_, v_newVal_2739_);
lean_dec_ref(v_env_2745_);
v___f_2749_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2749_, 0, v_var_2738_);
lean_closure_set(v___f_2749_, 1, v___x_2748_);
v___x_2750_ = l_Lean_Compiler_LCNF_UnreachableBranches_modifyAssignment___redArg(v___f_2749_, v_a_2740_, v_a_2741_);
return v___x_2750_;
}
else
{
lean_object* v_a_2751_; lean_object* v___x_2753_; uint8_t v_isShared_2754_; uint8_t v_isSharedCheck_2758_; 
lean_dec_ref(v_env_2745_);
lean_dec(v_newVal_2739_);
lean_dec(v_var_2738_);
v_a_2751_ = lean_ctor_get(v___x_2746_, 0);
v_isSharedCheck_2758_ = !lean_is_exclusive(v___x_2746_);
if (v_isSharedCheck_2758_ == 0)
{
v___x_2753_ = v___x_2746_;
v_isShared_2754_ = v_isSharedCheck_2758_;
goto v_resetjp_2752_;
}
else
{
lean_inc(v_a_2751_);
lean_dec(v___x_2746_);
v___x_2753_ = lean_box(0);
v_isShared_2754_ = v_isSharedCheck_2758_;
goto v_resetjp_2752_;
}
v_resetjp_2752_:
{
lean_object* v___x_2756_; 
if (v_isShared_2754_ == 0)
{
v___x_2756_ = v___x_2753_;
goto v_reusejp_2755_;
}
else
{
lean_object* v_reuseFailAlloc_2757_; 
v_reuseFailAlloc_2757_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2757_, 0, v_a_2751_);
v___x_2756_ = v_reuseFailAlloc_2757_;
goto v_reusejp_2755_;
}
v_reusejp_2755_:
{
return v___x_2756_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment___redArg___boxed(lean_object* v_var_2759_, lean_object* v_newVal_2760_, lean_object* v_a_2761_, lean_object* v_a_2762_, lean_object* v_a_2763_, lean_object* v_a_2764_){
_start:
{
lean_object* v_res_2765_; 
v_res_2765_ = l_Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment___redArg(v_var_2759_, v_newVal_2760_, v_a_2761_, v_a_2762_, v_a_2763_);
lean_dec(v_a_2763_);
lean_dec(v_a_2762_);
lean_dec_ref(v_a_2761_);
return v_res_2765_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment(lean_object* v_var_2766_, lean_object* v_newVal_2767_, lean_object* v_a_2768_, lean_object* v_a_2769_, lean_object* v_a_2770_, lean_object* v_a_2771_, lean_object* v_a_2772_, lean_object* v_a_2773_){
_start:
{
lean_object* v___x_2775_; 
v___x_2775_ = l_Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment___redArg(v_var_2766_, v_newVal_2767_, v_a_2768_, v_a_2769_, v_a_2773_);
return v___x_2775_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment___boxed(lean_object* v_var_2776_, lean_object* v_newVal_2777_, lean_object* v_a_2778_, lean_object* v_a_2779_, lean_object* v_a_2780_, lean_object* v_a_2781_, lean_object* v_a_2782_, lean_object* v_a_2783_, lean_object* v_a_2784_){
_start:
{
lean_object* v_res_2785_; 
v_res_2785_ = l_Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment(v_var_2776_, v_newVal_2777_, v_a_2778_, v_a_2779_, v_a_2780_, v_a_2781_, v_a_2782_, v_a_2783_);
lean_dec(v_a_2783_);
lean_dec_ref(v_a_2782_);
lean_dec(v_a_2781_);
lean_dec_ref(v_a_2780_);
lean_dec(v_a_2779_);
lean_dec_ref(v_a_2778_);
return v_res_2785_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0(lean_object* v_00_u03b2_2786_, lean_object* v_m_2787_, lean_object* v_a_2788_, lean_object* v_b_2789_){
_start:
{
lean_object* v___x_2790_; 
v___x_2790_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0___redArg(v_m_2787_, v_a_2788_, v_b_2789_);
return v___x_2790_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__0(lean_object* v_00_u03b2_2791_, lean_object* v_a_2792_, lean_object* v_x_2793_){
_start:
{
uint8_t v___x_2794_; 
v___x_2794_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__0___redArg(v_a_2792_, v_x_2793_);
return v___x_2794_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__0___boxed(lean_object* v_00_u03b2_2795_, lean_object* v_a_2796_, lean_object* v_x_2797_){
_start:
{
uint8_t v_res_2798_; lean_object* v_r_2799_; 
v_res_2798_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__0(v_00_u03b2_2795_, v_a_2796_, v_x_2797_);
lean_dec(v_x_2797_);
lean_dec(v_a_2796_);
v_r_2799_ = lean_box(v_res_2798_);
return v_r_2799_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__1(lean_object* v_00_u03b2_2800_, lean_object* v_data_2801_){
_start:
{
lean_object* v___x_2802_; 
v___x_2802_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__1___redArg(v_data_2801_);
return v___x_2802_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__2(lean_object* v_00_u03b2_2803_, lean_object* v_a_2804_, lean_object* v_b_2805_, lean_object* v_x_2806_){
_start:
{
lean_object* v___x_2807_; 
v___x_2807_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__2___redArg(v_a_2804_, v_b_2805_, v_x_2806_);
return v___x_2807_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_2808_, lean_object* v_i_2809_, lean_object* v_source_2810_, lean_object* v_target_2811_){
_start:
{
lean_object* v___x_2812_; 
v___x_2812_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__1_spec__2___redArg(v_i_2809_, v_source_2810_, v_target_2811_);
return v___x_2812_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_2813_, lean_object* v_x_2814_, lean_object* v_x_2815_){
_start:
{
lean_object* v___x_2816_; 
v___x_2816_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__1_spec__2_spec__3___redArg(v_x_2814_, v_x_2815_);
return v___x_2816_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_resetVarAssignment___redArg___lam__0(lean_object* v_var_2817_, lean_object* v_x_2818_){
_start:
{
lean_object* v___x_2819_; lean_object* v___x_2820_; 
v___x_2819_ = lean_box(0);
v___x_2820_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0___redArg(v_x_2818_, v_var_2817_, v___x_2819_);
return v___x_2820_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_resetVarAssignment___redArg(lean_object* v_var_2821_, lean_object* v_a_2822_, lean_object* v_a_2823_){
_start:
{
lean_object* v___f_2825_; lean_object* v___x_2826_; 
v___f_2825_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_UnreachableBranches_resetVarAssignment___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2825_, 0, v_var_2821_);
v___x_2826_ = l_Lean_Compiler_LCNF_UnreachableBranches_modifyAssignment___redArg(v___f_2825_, v_a_2822_, v_a_2823_);
return v___x_2826_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_resetVarAssignment___redArg___boxed(lean_object* v_var_2827_, lean_object* v_a_2828_, lean_object* v_a_2829_, lean_object* v_a_2830_){
_start:
{
lean_object* v_res_2831_; 
v_res_2831_ = l_Lean_Compiler_LCNF_UnreachableBranches_resetVarAssignment___redArg(v_var_2827_, v_a_2828_, v_a_2829_);
lean_dec(v_a_2829_);
lean_dec_ref(v_a_2828_);
return v_res_2831_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_resetVarAssignment(lean_object* v_var_2832_, lean_object* v_a_2833_, lean_object* v_a_2834_, lean_object* v_a_2835_, lean_object* v_a_2836_, lean_object* v_a_2837_, lean_object* v_a_2838_){
_start:
{
lean_object* v___x_2840_; 
v___x_2840_ = l_Lean_Compiler_LCNF_UnreachableBranches_resetVarAssignment___redArg(v_var_2832_, v_a_2833_, v_a_2834_);
return v___x_2840_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_resetVarAssignment___boxed(lean_object* v_var_2841_, lean_object* v_a_2842_, lean_object* v_a_2843_, lean_object* v_a_2844_, lean_object* v_a_2845_, lean_object* v_a_2846_, lean_object* v_a_2847_, lean_object* v_a_2848_){
_start:
{
lean_object* v_res_2849_; 
v_res_2849_ = l_Lean_Compiler_LCNF_UnreachableBranches_resetVarAssignment(v_var_2841_, v_a_2842_, v_a_2843_, v_a_2844_, v_a_2845_, v_a_2846_, v_a_2847_);
lean_dec(v_a_2847_);
lean_dec_ref(v_a_2846_);
lean_dec(v_a_2845_);
lean_dec_ref(v_a_2844_);
lean_dec(v_a_2843_);
lean_dec_ref(v_a_2842_);
return v_res_2849_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_updateCurrFnSummary___redArg(lean_object* v_v_2850_, lean_object* v_a_2851_, lean_object* v_a_2852_, lean_object* v_a_2853_){
_start:
{
lean_object* v___x_2855_; lean_object* v_env_2856_; lean_object* v_currFnIdx_2857_; lean_object* v___x_2858_; lean_object* v_fst_2860_; lean_object* v_snd_2861_; lean_object* v_assignments_2864_; lean_object* v_funVals_2865_; lean_object* v___x_2866_; lean_object* v___x_2867_; uint8_t v___x_2868_; 
v___x_2855_ = lean_st_ref_get(v_a_2853_);
v_env_2856_ = lean_ctor_get(v___x_2855_, 0);
lean_inc_ref(v_env_2856_);
lean_dec(v___x_2855_);
v_currFnIdx_2857_ = lean_ctor_get(v_a_2851_, 1);
v___x_2858_ = lean_st_ref_take(v_a_2852_);
v_assignments_2864_ = lean_ctor_get(v___x_2858_, 0);
v_funVals_2865_ = lean_ctor_get(v___x_2858_, 1);
v___x_2866_ = lean_box(0);
v___x_2867_ = lean_array_get_size(v_funVals_2865_);
v___x_2868_ = lean_nat_dec_lt(v_currFnIdx_2857_, v___x_2867_);
if (v___x_2868_ == 0)
{
lean_dec_ref(v_env_2856_);
lean_dec(v_v_2850_);
v_fst_2860_ = v___x_2866_;
v_snd_2861_ = v___x_2858_;
goto v___jp_2859_;
}
else
{
lean_object* v___x_2870_; uint8_t v_isShared_2871_; uint8_t v_isSharedCheck_2880_; 
lean_inc_ref(v_funVals_2865_);
lean_inc_ref(v_assignments_2864_);
v_isSharedCheck_2880_ = !lean_is_exclusive(v___x_2858_);
if (v_isSharedCheck_2880_ == 0)
{
lean_object* v_unused_2881_; lean_object* v_unused_2882_; 
v_unused_2881_ = lean_ctor_get(v___x_2858_, 1);
lean_dec(v_unused_2881_);
v_unused_2882_ = lean_ctor_get(v___x_2858_, 0);
lean_dec(v_unused_2882_);
v___x_2870_ = v___x_2858_;
v_isShared_2871_ = v_isSharedCheck_2880_;
goto v_resetjp_2869_;
}
else
{
lean_dec(v___x_2858_);
v___x_2870_ = lean_box(0);
v_isShared_2871_ = v_isSharedCheck_2880_;
goto v_resetjp_2869_;
}
v_resetjp_2869_:
{
lean_object* v_xs_2872_; lean_object* v_v_2873_; lean_object* v_xs_x27_2874_; lean_object* v___x_2875_; lean_object* v___x_2876_; lean_object* v___x_2878_; 
v_xs_2872_ = lean_ensure_exclusive_array(v_funVals_2865_);
v_v_2873_ = lean_array_fget_borrowed(v_xs_2872_, v_currFnIdx_2857_);
v_xs_x27_2874_ = lean_array_fset_exclusive_no_dec(v_xs_2872_, v_currFnIdx_2857_, v___x_2866_);
v___x_2875_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_widening(v_env_2856_, v_v_2850_, v_v_2873_);
lean_dec_ref(v_env_2856_);
v___x_2876_ = lean_array_fset(v_xs_x27_2874_, v_currFnIdx_2857_, v___x_2875_);
if (v_isShared_2871_ == 0)
{
lean_ctor_set(v___x_2870_, 1, v___x_2876_);
v___x_2878_ = v___x_2870_;
goto v_reusejp_2877_;
}
else
{
lean_object* v_reuseFailAlloc_2879_; 
v_reuseFailAlloc_2879_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2879_, 0, v_assignments_2864_);
lean_ctor_set(v_reuseFailAlloc_2879_, 1, v___x_2876_);
v___x_2878_ = v_reuseFailAlloc_2879_;
goto v_reusejp_2877_;
}
v_reusejp_2877_:
{
v_fst_2860_ = v___x_2866_;
v_snd_2861_ = v___x_2878_;
goto v___jp_2859_;
}
}
}
v___jp_2859_:
{
lean_object* v___x_2862_; lean_object* v___x_2863_; 
v___x_2862_ = lean_st_ref_put(v_a_2852_, v_snd_2861_);
v___x_2863_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2863_, 0, v_fst_2860_);
return v___x_2863_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_updateCurrFnSummary___redArg___boxed(lean_object* v_v_2883_, lean_object* v_a_2884_, lean_object* v_a_2885_, lean_object* v_a_2886_, lean_object* v_a_2887_){
_start:
{
lean_object* v_res_2888_; 
v_res_2888_ = l_Lean_Compiler_LCNF_UnreachableBranches_updateCurrFnSummary___redArg(v_v_2883_, v_a_2884_, v_a_2885_, v_a_2886_);
lean_dec(v_a_2886_);
lean_dec(v_a_2885_);
lean_dec_ref(v_a_2884_);
return v_res_2888_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_updateCurrFnSummary(lean_object* v_v_2889_, lean_object* v_a_2890_, lean_object* v_a_2891_, lean_object* v_a_2892_, lean_object* v_a_2893_, lean_object* v_a_2894_, lean_object* v_a_2895_){
_start:
{
lean_object* v___x_2897_; 
v___x_2897_ = l_Lean_Compiler_LCNF_UnreachableBranches_updateCurrFnSummary___redArg(v_v_2889_, v_a_2890_, v_a_2891_, v_a_2895_);
return v___x_2897_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_updateCurrFnSummary___boxed(lean_object* v_v_2898_, lean_object* v_a_2899_, lean_object* v_a_2900_, lean_object* v_a_2901_, lean_object* v_a_2902_, lean_object* v_a_2903_, lean_object* v_a_2904_, lean_object* v_a_2905_){
_start:
{
lean_object* v_res_2906_; 
v_res_2906_ = l_Lean_Compiler_LCNF_UnreachableBranches_updateCurrFnSummary(v_v_2898_, v_a_2899_, v_a_2900_, v_a_2901_, v_a_2902_, v_a_2903_, v_a_2904_);
lean_dec(v_a_2904_);
lean_dec_ref(v_a_2903_);
lean_dec(v_a_2902_);
lean_dec_ref(v_a_2901_);
lean_dec(v_a_2900_);
lean_dec_ref(v_a_2899_);
return v_res_2906_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__1___redArg(lean_object* v_a_2907_, uint8_t v_b_2908_, lean_object* v___y_2909_, lean_object* v___y_2910_, lean_object* v___y_2911_){
_start:
{
lean_object* v_array_2913_; lean_object* v_start_2914_; lean_object* v_stop_2915_; lean_object* v___x_2917_; uint8_t v_isShared_2918_; uint8_t v_isSharedCheck_2952_; 
v_array_2913_ = lean_ctor_get(v_a_2907_, 0);
v_start_2914_ = lean_ctor_get(v_a_2907_, 1);
v_stop_2915_ = lean_ctor_get(v_a_2907_, 2);
v_isSharedCheck_2952_ = !lean_is_exclusive(v_a_2907_);
if (v_isSharedCheck_2952_ == 0)
{
v___x_2917_ = v_a_2907_;
v_isShared_2918_ = v_isSharedCheck_2952_;
goto v_resetjp_2916_;
}
else
{
lean_inc(v_stop_2915_);
lean_inc(v_start_2914_);
lean_inc(v_array_2913_);
lean_dec(v_a_2907_);
v___x_2917_ = lean_box(0);
v_isShared_2918_ = v_isSharedCheck_2952_;
goto v_resetjp_2916_;
}
v_resetjp_2916_:
{
uint8_t v___x_2919_; 
v___x_2919_ = lean_nat_dec_lt(v_start_2914_, v_stop_2915_);
if (v___x_2919_ == 0)
{
lean_object* v___x_2920_; lean_object* v___x_2921_; 
lean_del_object(v___x_2917_);
lean_dec(v_stop_2915_);
lean_dec(v_start_2914_);
lean_dec_ref(v_array_2913_);
v___x_2920_ = lean_box(v_b_2908_);
v___x_2921_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2921_, 0, v___x_2920_);
return v___x_2921_;
}
else
{
lean_object* v___x_2922_; lean_object* v_fvarId_2923_; lean_object* v___x_2924_; lean_object* v___x_2925_; lean_object* v___x_2927_; 
v___x_2922_ = lean_array_fget_borrowed(v_array_2913_, v_start_2914_);
v_fvarId_2923_ = lean_ctor_get(v___x_2922_, 0);
lean_inc(v_fvarId_2923_);
v___x_2924_ = lean_unsigned_to_nat(1u);
v___x_2925_ = lean_nat_add(v_start_2914_, v___x_2924_);
lean_dec(v_start_2914_);
if (v_isShared_2918_ == 0)
{
lean_ctor_set(v___x_2917_, 1, v___x_2925_);
v___x_2927_ = v___x_2917_;
goto v_reusejp_2926_;
}
else
{
lean_object* v_reuseFailAlloc_2951_; 
v_reuseFailAlloc_2951_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2951_, 0, v_array_2913_);
lean_ctor_set(v_reuseFailAlloc_2951_, 1, v___x_2925_);
lean_ctor_set(v_reuseFailAlloc_2951_, 2, v_stop_2915_);
v___x_2927_ = v_reuseFailAlloc_2951_;
goto v_reusejp_2926_;
}
v_reusejp_2926_:
{
lean_object* v___x_2928_; 
v___x_2928_ = l_Lean_Compiler_LCNF_UnreachableBranches_findVarValue___redArg(v_fvarId_2923_, v___y_2909_, v___y_2910_);
if (lean_ptr_tag(v___x_2928_) == 0)
{
lean_object* v_a_2929_; lean_object* v___x_2930_; uint8_t v___x_2931_; lean_object* v___x_2932_; lean_object* v___x_2933_; 
v_a_2929_ = lean_ctor_get(v___x_2928_, 0);
lean_inc(v_a_2929_);
lean_dec_ref_known(v___x_2928_, 1);
v___x_2930_ = lean_box(0);
v___x_2931_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_beq(v_a_2929_, v___x_2930_);
lean_dec(v_a_2929_);
v___x_2932_ = lean_box(1);
v___x_2933_ = l_Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment___redArg(v_fvarId_2923_, v___x_2932_, v___y_2909_, v___y_2910_, v___y_2911_);
if (lean_ptr_tag(v___x_2933_) == 0)
{
lean_dec_ref_known(v___x_2933_, 1);
v_a_2907_ = v___x_2927_;
v_b_2908_ = v___x_2931_;
goto _start;
}
else
{
lean_object* v_a_2935_; lean_object* v___x_2937_; uint8_t v_isShared_2938_; uint8_t v_isSharedCheck_2942_; 
lean_dec_ref(v___x_2927_);
v_a_2935_ = lean_ctor_get(v___x_2933_, 0);
v_isSharedCheck_2942_ = !lean_is_exclusive(v___x_2933_);
if (v_isSharedCheck_2942_ == 0)
{
v___x_2937_ = v___x_2933_;
v_isShared_2938_ = v_isSharedCheck_2942_;
goto v_resetjp_2936_;
}
else
{
lean_inc(v_a_2935_);
lean_dec(v___x_2933_);
v___x_2937_ = lean_box(0);
v_isShared_2938_ = v_isSharedCheck_2942_;
goto v_resetjp_2936_;
}
v_resetjp_2936_:
{
lean_object* v___x_2940_; 
if (v_isShared_2938_ == 0)
{
v___x_2940_ = v___x_2937_;
goto v_reusejp_2939_;
}
else
{
lean_object* v_reuseFailAlloc_2941_; 
v_reuseFailAlloc_2941_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2941_, 0, v_a_2935_);
v___x_2940_ = v_reuseFailAlloc_2941_;
goto v_reusejp_2939_;
}
v_reusejp_2939_:
{
return v___x_2940_;
}
}
}
}
else
{
lean_object* v_a_2943_; lean_object* v___x_2945_; uint8_t v_isShared_2946_; uint8_t v_isSharedCheck_2950_; 
lean_dec_ref(v___x_2927_);
lean_dec(v_fvarId_2923_);
v_a_2943_ = lean_ctor_get(v___x_2928_, 0);
v_isSharedCheck_2950_ = !lean_is_exclusive(v___x_2928_);
if (v_isSharedCheck_2950_ == 0)
{
v___x_2945_ = v___x_2928_;
v_isShared_2946_ = v_isSharedCheck_2950_;
goto v_resetjp_2944_;
}
else
{
lean_inc(v_a_2943_);
lean_dec(v___x_2928_);
v___x_2945_ = lean_box(0);
v_isShared_2946_ = v_isSharedCheck_2950_;
goto v_resetjp_2944_;
}
v_resetjp_2944_:
{
lean_object* v___x_2948_; 
if (v_isShared_2946_ == 0)
{
v___x_2948_ = v___x_2945_;
goto v_reusejp_2947_;
}
else
{
lean_object* v_reuseFailAlloc_2949_; 
v_reuseFailAlloc_2949_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2949_, 0, v_a_2943_);
v___x_2948_ = v_reuseFailAlloc_2949_;
goto v_reusejp_2947_;
}
v_reusejp_2947_:
{
return v___x_2948_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__1___redArg___boxed(lean_object* v_a_2953_, lean_object* v_b_2954_, lean_object* v___y_2955_, lean_object* v___y_2956_, lean_object* v___y_2957_, lean_object* v___y_2958_){
_start:
{
uint8_t v_b_boxed_2959_; lean_object* v_res_2960_; 
v_b_boxed_2959_ = lean_unbox(v_b_2954_);
v_res_2960_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__1___redArg(v_a_2953_, v_b_boxed_2959_, v___y_2955_, v___y_2956_, v___y_2957_);
lean_dec(v___y_2957_);
lean_dec(v___y_2956_);
lean_dec_ref(v___y_2955_);
return v_res_2960_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__0___redArg___lam__0(lean_object* v_fvarId_2961_, lean_object* v___x_2962_, lean_object* v_x_2963_){
_start:
{
lean_object* v___x_2964_; 
v___x_2964_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0___redArg(v_x_2963_, v_fvarId_2961_, v___x_2962_);
return v___x_2964_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__0___redArg(lean_object* v___x_2965_, lean_object* v_as_2966_, size_t v_sz_2967_, size_t v_i_2968_, lean_object* v_b_2969_, lean_object* v___y_2970_, lean_object* v___y_2971_){
_start:
{
lean_object* v_a_2974_; uint8_t v___x_2978_; 
v___x_2978_ = lean_usize_dec_lt(v_i_2968_, v_sz_2967_);
if (v___x_2978_ == 0)
{
lean_object* v___x_2979_; 
v___x_2979_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2979_, 0, v_b_2969_);
return v___x_2979_;
}
else
{
lean_object* v_snd_2980_; lean_object* v_fst_2981_; lean_object* v___x_2983_; uint8_t v_isShared_2984_; uint8_t v_isSharedCheck_3047_; 
v_snd_2980_ = lean_ctor_get(v_b_2969_, 1);
v_fst_2981_ = lean_ctor_get(v_b_2969_, 0);
v_isSharedCheck_3047_ = !lean_is_exclusive(v_b_2969_);
if (v_isSharedCheck_3047_ == 0)
{
v___x_2983_ = v_b_2969_;
v_isShared_2984_ = v_isSharedCheck_3047_;
goto v_resetjp_2982_;
}
else
{
lean_inc(v_snd_2980_);
lean_inc(v_fst_2981_);
lean_dec(v_b_2969_);
v___x_2983_ = lean_box(0);
v_isShared_2984_ = v_isSharedCheck_3047_;
goto v_resetjp_2982_;
}
v_resetjp_2982_:
{
lean_object* v_array_2985_; lean_object* v_start_2986_; lean_object* v_stop_2987_; uint8_t v___x_2988_; 
v_array_2985_ = lean_ctor_get(v_snd_2980_, 0);
v_start_2986_ = lean_ctor_get(v_snd_2980_, 1);
v_stop_2987_ = lean_ctor_get(v_snd_2980_, 2);
v___x_2988_ = lean_nat_dec_lt(v_start_2986_, v_stop_2987_);
if (v___x_2988_ == 0)
{
lean_object* v___x_2990_; 
if (v_isShared_2984_ == 0)
{
v___x_2990_ = v___x_2983_;
goto v_reusejp_2989_;
}
else
{
lean_object* v_reuseFailAlloc_2992_; 
v_reuseFailAlloc_2992_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2992_, 0, v_fst_2981_);
lean_ctor_set(v_reuseFailAlloc_2992_, 1, v_snd_2980_);
v___x_2990_ = v_reuseFailAlloc_2992_;
goto v_reusejp_2989_;
}
v_reusejp_2989_:
{
lean_object* v___x_2991_; 
v___x_2991_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2991_, 0, v___x_2990_);
return v___x_2991_;
}
}
else
{
lean_object* v___x_2994_; uint8_t v_isShared_2995_; uint8_t v_isSharedCheck_3043_; 
lean_inc(v_stop_2987_);
lean_inc(v_start_2986_);
lean_inc_ref(v_array_2985_);
v_isSharedCheck_3043_ = !lean_is_exclusive(v_snd_2980_);
if (v_isSharedCheck_3043_ == 0)
{
lean_object* v_unused_3044_; lean_object* v_unused_3045_; lean_object* v_unused_3046_; 
v_unused_3044_ = lean_ctor_get(v_snd_2980_, 2);
lean_dec(v_unused_3044_);
v_unused_3045_ = lean_ctor_get(v_snd_2980_, 1);
lean_dec(v_unused_3045_);
v_unused_3046_ = lean_ctor_get(v_snd_2980_, 0);
lean_dec(v_unused_3046_);
v___x_2994_ = v_snd_2980_;
v_isShared_2995_ = v_isSharedCheck_3043_;
goto v_resetjp_2993_;
}
else
{
lean_dec(v_snd_2980_);
v___x_2994_ = lean_box(0);
v_isShared_2995_ = v_isSharedCheck_3043_;
goto v_resetjp_2993_;
}
v_resetjp_2993_:
{
lean_object* v_a_2996_; lean_object* v_fvarId_2997_; lean_object* v___x_2998_; lean_object* v___x_2999_; lean_object* v___x_3000_; lean_object* v___x_3002_; 
v_a_2996_ = lean_array_uget_borrowed(v_as_2966_, v_i_2968_);
v_fvarId_2997_ = lean_ctor_get(v_a_2996_, 0);
v___x_2998_ = lean_array_fget(v_array_2985_, v_start_2986_);
v___x_2999_ = lean_unsigned_to_nat(1u);
v___x_3000_ = lean_nat_add(v_start_2986_, v___x_2999_);
lean_dec(v_start_2986_);
if (v_isShared_2995_ == 0)
{
lean_ctor_set(v___x_2994_, 1, v___x_3000_);
v___x_3002_ = v___x_2994_;
goto v_reusejp_3001_;
}
else
{
lean_object* v_reuseFailAlloc_3042_; 
v_reuseFailAlloc_3042_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3042_, 0, v_array_2985_);
lean_ctor_set(v_reuseFailAlloc_3042_, 1, v___x_3000_);
lean_ctor_set(v_reuseFailAlloc_3042_, 2, v_stop_2987_);
v___x_3002_ = v_reuseFailAlloc_3042_;
goto v_reusejp_3001_;
}
v_reusejp_3001_:
{
lean_object* v___x_3003_; 
v___x_3003_ = l_Lean_Compiler_LCNF_UnreachableBranches_findVarValue___redArg(v_fvarId_2997_, v___y_2970_, v___y_2971_);
if (lean_ptr_tag(v___x_3003_) == 0)
{
lean_object* v_a_3004_; lean_object* v___x_3005_; 
v_a_3004_ = lean_ctor_get(v___x_3003_, 0);
lean_inc(v_a_3004_);
lean_dec_ref_known(v___x_3003_, 1);
v___x_3005_ = l_Lean_Compiler_LCNF_UnreachableBranches_findArgValue___redArg(v___x_2998_, v___y_2970_, v___y_2971_);
lean_dec(v___x_2998_);
if (lean_ptr_tag(v___x_3005_) == 0)
{
lean_object* v_a_3006_; lean_object* v___x_3007_; uint8_t v___x_3008_; 
v_a_3006_ = lean_ctor_get(v___x_3005_, 0);
lean_inc(v_a_3006_);
lean_dec_ref_known(v___x_3005_, 1);
lean_inc(v_a_3004_);
v___x_3007_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_widening(v___x_2965_, v_a_3004_, v_a_3006_);
v___x_3008_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_beq(v___x_3007_, v_a_3004_);
lean_dec(v_a_3004_);
if (v___x_3008_ == 0)
{
lean_object* v___f_3009_; lean_object* v___x_3010_; 
lean_dec(v_fst_2981_);
lean_inc(v_fvarId_2997_);
v___f_3009_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__0___redArg___lam__0), 3, 2);
lean_closure_set(v___f_3009_, 0, v_fvarId_2997_);
lean_closure_set(v___f_3009_, 1, v___x_3007_);
v___x_3010_ = l_Lean_Compiler_LCNF_UnreachableBranches_modifyAssignment___redArg(v___f_3009_, v___y_2970_, v___y_2971_);
if (lean_ptr_tag(v___x_3010_) == 0)
{
lean_object* v___x_3011_; lean_object* v___x_3013_; 
lean_dec_ref_known(v___x_3010_, 1);
v___x_3011_ = lean_box(v___x_2988_);
if (v_isShared_2984_ == 0)
{
lean_ctor_set(v___x_2983_, 1, v___x_3002_);
lean_ctor_set(v___x_2983_, 0, v___x_3011_);
v___x_3013_ = v___x_2983_;
goto v_reusejp_3012_;
}
else
{
lean_object* v_reuseFailAlloc_3014_; 
v_reuseFailAlloc_3014_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3014_, 0, v___x_3011_);
lean_ctor_set(v_reuseFailAlloc_3014_, 1, v___x_3002_);
v___x_3013_ = v_reuseFailAlloc_3014_;
goto v_reusejp_3012_;
}
v_reusejp_3012_:
{
v_a_2974_ = v___x_3013_;
goto v___jp_2973_;
}
}
else
{
lean_object* v_a_3015_; lean_object* v___x_3017_; uint8_t v_isShared_3018_; uint8_t v_isSharedCheck_3022_; 
lean_dec_ref(v___x_3002_);
lean_del_object(v___x_2983_);
v_a_3015_ = lean_ctor_get(v___x_3010_, 0);
v_isSharedCheck_3022_ = !lean_is_exclusive(v___x_3010_);
if (v_isSharedCheck_3022_ == 0)
{
v___x_3017_ = v___x_3010_;
v_isShared_3018_ = v_isSharedCheck_3022_;
goto v_resetjp_3016_;
}
else
{
lean_inc(v_a_3015_);
lean_dec(v___x_3010_);
v___x_3017_ = lean_box(0);
v_isShared_3018_ = v_isSharedCheck_3022_;
goto v_resetjp_3016_;
}
v_resetjp_3016_:
{
lean_object* v___x_3020_; 
if (v_isShared_3018_ == 0)
{
v___x_3020_ = v___x_3017_;
goto v_reusejp_3019_;
}
else
{
lean_object* v_reuseFailAlloc_3021_; 
v_reuseFailAlloc_3021_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3021_, 0, v_a_3015_);
v___x_3020_ = v_reuseFailAlloc_3021_;
goto v_reusejp_3019_;
}
v_reusejp_3019_:
{
return v___x_3020_;
}
}
}
}
else
{
lean_object* v___x_3024_; 
lean_dec(v___x_3007_);
if (v_isShared_2984_ == 0)
{
lean_ctor_set(v___x_2983_, 1, v___x_3002_);
v___x_3024_ = v___x_2983_;
goto v_reusejp_3023_;
}
else
{
lean_object* v_reuseFailAlloc_3025_; 
v_reuseFailAlloc_3025_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3025_, 0, v_fst_2981_);
lean_ctor_set(v_reuseFailAlloc_3025_, 1, v___x_3002_);
v___x_3024_ = v_reuseFailAlloc_3025_;
goto v_reusejp_3023_;
}
v_reusejp_3023_:
{
v_a_2974_ = v___x_3024_;
goto v___jp_2973_;
}
}
}
else
{
lean_object* v_a_3026_; lean_object* v___x_3028_; uint8_t v_isShared_3029_; uint8_t v_isSharedCheck_3033_; 
lean_dec(v_a_3004_);
lean_dec_ref(v___x_3002_);
lean_del_object(v___x_2983_);
lean_dec(v_fst_2981_);
v_a_3026_ = lean_ctor_get(v___x_3005_, 0);
v_isSharedCheck_3033_ = !lean_is_exclusive(v___x_3005_);
if (v_isSharedCheck_3033_ == 0)
{
v___x_3028_ = v___x_3005_;
v_isShared_3029_ = v_isSharedCheck_3033_;
goto v_resetjp_3027_;
}
else
{
lean_inc(v_a_3026_);
lean_dec(v___x_3005_);
v___x_3028_ = lean_box(0);
v_isShared_3029_ = v_isSharedCheck_3033_;
goto v_resetjp_3027_;
}
v_resetjp_3027_:
{
lean_object* v___x_3031_; 
if (v_isShared_3029_ == 0)
{
v___x_3031_ = v___x_3028_;
goto v_reusejp_3030_;
}
else
{
lean_object* v_reuseFailAlloc_3032_; 
v_reuseFailAlloc_3032_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3032_, 0, v_a_3026_);
v___x_3031_ = v_reuseFailAlloc_3032_;
goto v_reusejp_3030_;
}
v_reusejp_3030_:
{
return v___x_3031_;
}
}
}
}
else
{
lean_object* v_a_3034_; lean_object* v___x_3036_; uint8_t v_isShared_3037_; uint8_t v_isSharedCheck_3041_; 
lean_dec_ref(v___x_3002_);
lean_dec(v___x_2998_);
lean_del_object(v___x_2983_);
lean_dec(v_fst_2981_);
v_a_3034_ = lean_ctor_get(v___x_3003_, 0);
v_isSharedCheck_3041_ = !lean_is_exclusive(v___x_3003_);
if (v_isSharedCheck_3041_ == 0)
{
v___x_3036_ = v___x_3003_;
v_isShared_3037_ = v_isSharedCheck_3041_;
goto v_resetjp_3035_;
}
else
{
lean_inc(v_a_3034_);
lean_dec(v___x_3003_);
v___x_3036_ = lean_box(0);
v_isShared_3037_ = v_isSharedCheck_3041_;
goto v_resetjp_3035_;
}
v_resetjp_3035_:
{
lean_object* v___x_3039_; 
if (v_isShared_3037_ == 0)
{
v___x_3039_ = v___x_3036_;
goto v_reusejp_3038_;
}
else
{
lean_object* v_reuseFailAlloc_3040_; 
v_reuseFailAlloc_3040_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3040_, 0, v_a_3034_);
v___x_3039_ = v_reuseFailAlloc_3040_;
goto v_reusejp_3038_;
}
v_reusejp_3038_:
{
return v___x_3039_;
}
}
}
}
}
}
}
}
v___jp_2973_:
{
size_t v___x_2975_; size_t v___x_2976_; 
v___x_2975_ = ((size_t)1ULL);
v___x_2976_ = lean_usize_add(v_i_2968_, v___x_2975_);
v_i_2968_ = v___x_2976_;
v_b_2969_ = v_a_2974_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__0___redArg___boxed(lean_object* v___x_3048_, lean_object* v_as_3049_, lean_object* v_sz_3050_, lean_object* v_i_3051_, lean_object* v_b_3052_, lean_object* v___y_3053_, lean_object* v___y_3054_, lean_object* v___y_3055_){
_start:
{
size_t v_sz_boxed_3056_; size_t v_i_boxed_3057_; lean_object* v_res_3058_; 
v_sz_boxed_3056_ = lean_unbox_usize(v_sz_3050_);
lean_dec(v_sz_3050_);
v_i_boxed_3057_ = lean_unbox_usize(v_i_3051_);
lean_dec(v_i_3051_);
v_res_3058_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__0___redArg(v___x_3048_, v_as_3049_, v_sz_boxed_3056_, v_i_boxed_3057_, v_b_3052_, v___y_3053_, v___y_3054_);
lean_dec(v___y_3054_);
lean_dec_ref(v___y_3053_);
lean_dec_ref(v_as_3049_);
lean_dec_ref(v___x_3048_);
return v_res_3058_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment(lean_object* v_params_3059_, lean_object* v_args_3060_, lean_object* v_a_3061_, lean_object* v_a_3062_, lean_object* v_a_3063_, lean_object* v_a_3064_, lean_object* v_a_3065_, lean_object* v_a_3066_){
_start:
{
uint8_t v_ret_3068_; lean_object* v___x_3069_; lean_object* v_env_3070_; lean_object* v___x_3071_; lean_object* v___x_3072_; lean_object* v___x_3073_; lean_object* v___x_3074_; lean_object* v___x_3075_; size_t v_sz_3076_; size_t v___x_3077_; lean_object* v___x_3078_; 
v_ret_3068_ = 0;
v___x_3069_ = lean_st_ref_get(v_a_3066_);
v_env_3070_ = lean_ctor_get(v___x_3069_, 0);
lean_inc_ref(v_env_3070_);
lean_dec(v___x_3069_);
v___x_3071_ = lean_unsigned_to_nat(0u);
v___x_3072_ = lean_array_get_size(v_args_3060_);
v___x_3073_ = l_Array_toSubarray___redArg(v_args_3060_, v___x_3071_, v___x_3072_);
v___x_3074_ = lean_box(v_ret_3068_);
v___x_3075_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3075_, 0, v___x_3074_);
lean_ctor_set(v___x_3075_, 1, v___x_3073_);
v_sz_3076_ = lean_array_size(v_params_3059_);
v___x_3077_ = ((size_t)0ULL);
v___x_3078_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__0___redArg(v_env_3070_, v_params_3059_, v_sz_3076_, v___x_3077_, v___x_3075_, v_a_3061_, v_a_3062_);
lean_dec_ref(v_env_3070_);
if (lean_ptr_tag(v___x_3078_) == 0)
{
lean_object* v_a_3079_; lean_object* v___x_3081_; uint8_t v_isShared_3082_; uint8_t v_isSharedCheck_3096_; 
v_a_3079_ = lean_ctor_get(v___x_3078_, 0);
v_isSharedCheck_3096_ = !lean_is_exclusive(v___x_3078_);
if (v_isSharedCheck_3096_ == 0)
{
v___x_3081_ = v___x_3078_;
v_isShared_3082_ = v_isSharedCheck_3096_;
goto v_resetjp_3080_;
}
else
{
lean_inc(v_a_3079_);
lean_dec(v___x_3078_);
v___x_3081_ = lean_box(0);
v_isShared_3082_ = v_isSharedCheck_3096_;
goto v_resetjp_3080_;
}
v_resetjp_3080_:
{
lean_object* v_fst_3083_; lean_object* v_lower_3085_; lean_object* v_upper_3086_; lean_object* v___x_3090_; uint8_t v___x_3091_; 
v_fst_3083_ = lean_ctor_get(v_a_3079_, 0);
lean_inc(v_fst_3083_);
lean_dec(v_a_3079_);
v___x_3090_ = lean_array_get_size(v_params_3059_);
v___x_3091_ = lean_nat_dec_eq(v___x_3090_, v___x_3072_);
if (v___x_3091_ == 0)
{
uint8_t v___x_3092_; 
lean_del_object(v___x_3081_);
v___x_3092_ = lean_nat_dec_le(v___x_3072_, v___x_3071_);
if (v___x_3092_ == 0)
{
v_lower_3085_ = v___x_3072_;
v_upper_3086_ = v___x_3090_;
goto v___jp_3084_;
}
else
{
v_lower_3085_ = v___x_3071_;
v_upper_3086_ = v___x_3090_;
goto v___jp_3084_;
}
}
else
{
lean_object* v___x_3094_; 
lean_dec_ref(v_params_3059_);
if (v_isShared_3082_ == 0)
{
lean_ctor_set(v___x_3081_, 0, v_fst_3083_);
v___x_3094_ = v___x_3081_;
goto v_reusejp_3093_;
}
else
{
lean_object* v_reuseFailAlloc_3095_; 
v_reuseFailAlloc_3095_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3095_, 0, v_fst_3083_);
v___x_3094_ = v_reuseFailAlloc_3095_;
goto v_reusejp_3093_;
}
v_reusejp_3093_:
{
return v___x_3094_;
}
}
v___jp_3084_:
{
lean_object* v___x_3087_; uint8_t v___x_3088_; lean_object* v___x_3089_; 
v___x_3087_ = l_Array_toSubarray___redArg(v_params_3059_, v_lower_3085_, v_upper_3086_);
v___x_3088_ = lean_unbox(v_fst_3083_);
lean_dec(v_fst_3083_);
v___x_3089_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__1___redArg(v___x_3087_, v___x_3088_, v_a_3061_, v_a_3062_, v_a_3066_);
return v___x_3089_;
}
}
}
else
{
lean_object* v_a_3097_; lean_object* v___x_3099_; uint8_t v_isShared_3100_; uint8_t v_isSharedCheck_3104_; 
lean_dec_ref(v_params_3059_);
v_a_3097_ = lean_ctor_get(v___x_3078_, 0);
v_isSharedCheck_3104_ = !lean_is_exclusive(v___x_3078_);
if (v_isSharedCheck_3104_ == 0)
{
v___x_3099_ = v___x_3078_;
v_isShared_3100_ = v_isSharedCheck_3104_;
goto v_resetjp_3098_;
}
else
{
lean_inc(v_a_3097_);
lean_dec(v___x_3078_);
v___x_3099_ = lean_box(0);
v_isShared_3100_ = v_isSharedCheck_3104_;
goto v_resetjp_3098_;
}
v_resetjp_3098_:
{
lean_object* v___x_3102_; 
if (v_isShared_3100_ == 0)
{
v___x_3102_ = v___x_3099_;
goto v_reusejp_3101_;
}
else
{
lean_object* v_reuseFailAlloc_3103_; 
v_reuseFailAlloc_3103_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3103_, 0, v_a_3097_);
v___x_3102_ = v_reuseFailAlloc_3103_;
goto v_reusejp_3101_;
}
v_reusejp_3101_:
{
return v___x_3102_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment___boxed(lean_object* v_params_3105_, lean_object* v_args_3106_, lean_object* v_a_3107_, lean_object* v_a_3108_, lean_object* v_a_3109_, lean_object* v_a_3110_, lean_object* v_a_3111_, lean_object* v_a_3112_, lean_object* v_a_3113_){
_start:
{
lean_object* v_res_3114_; 
v_res_3114_ = l_Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment(v_params_3105_, v_args_3106_, v_a_3107_, v_a_3108_, v_a_3109_, v_a_3110_, v_a_3111_, v_a_3112_);
lean_dec(v_a_3112_);
lean_dec_ref(v_a_3111_);
lean_dec(v_a_3110_);
lean_dec_ref(v_a_3109_);
lean_dec(v_a_3108_);
lean_dec_ref(v_a_3107_);
return v_res_3114_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__0(lean_object* v___x_3115_, lean_object* v_as_3116_, size_t v_sz_3117_, size_t v_i_3118_, lean_object* v_b_3119_, lean_object* v___y_3120_, lean_object* v___y_3121_, lean_object* v___y_3122_, lean_object* v___y_3123_, lean_object* v___y_3124_, lean_object* v___y_3125_){
_start:
{
lean_object* v___x_3127_; 
v___x_3127_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__0___redArg(v___x_3115_, v_as_3116_, v_sz_3117_, v_i_3118_, v_b_3119_, v___y_3120_, v___y_3121_);
return v___x_3127_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__0___boxed(lean_object* v___x_3128_, lean_object* v_as_3129_, lean_object* v_sz_3130_, lean_object* v_i_3131_, lean_object* v_b_3132_, lean_object* v___y_3133_, lean_object* v___y_3134_, lean_object* v___y_3135_, lean_object* v___y_3136_, lean_object* v___y_3137_, lean_object* v___y_3138_, lean_object* v___y_3139_){
_start:
{
size_t v_sz_boxed_3140_; size_t v_i_boxed_3141_; lean_object* v_res_3142_; 
v_sz_boxed_3140_ = lean_unbox_usize(v_sz_3130_);
lean_dec(v_sz_3130_);
v_i_boxed_3141_ = lean_unbox_usize(v_i_3131_);
lean_dec(v_i_3131_);
v_res_3142_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__0(v___x_3128_, v_as_3129_, v_sz_boxed_3140_, v_i_boxed_3141_, v_b_3132_, v___y_3133_, v___y_3134_, v___y_3135_, v___y_3136_, v___y_3137_, v___y_3138_);
lean_dec(v___y_3138_);
lean_dec_ref(v___y_3137_);
lean_dec(v___y_3136_);
lean_dec_ref(v___y_3135_);
lean_dec(v___y_3134_);
lean_dec_ref(v___y_3133_);
lean_dec_ref(v_as_3129_);
lean_dec_ref(v___x_3128_);
return v_res_3142_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__1(lean_object* v_inst_3143_, lean_object* v_R_3144_, lean_object* v_a_3145_, uint8_t v_b_3146_, lean_object* v_c_3147_, lean_object* v___y_3148_, lean_object* v___y_3149_, lean_object* v___y_3150_, lean_object* v___y_3151_, lean_object* v___y_3152_, lean_object* v___y_3153_){
_start:
{
lean_object* v___x_3155_; 
v___x_3155_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__1___redArg(v_a_3145_, v_b_3146_, v___y_3148_, v___y_3149_, v___y_3153_);
return v___x_3155_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__1___boxed(lean_object* v_inst_3156_, lean_object* v_R_3157_, lean_object* v_a_3158_, lean_object* v_b_3159_, lean_object* v_c_3160_, lean_object* v___y_3161_, lean_object* v___y_3162_, lean_object* v___y_3163_, lean_object* v___y_3164_, lean_object* v___y_3165_, lean_object* v___y_3166_, lean_object* v___y_3167_){
_start:
{
uint8_t v_b_boxed_3168_; lean_object* v_res_3169_; 
v_b_boxed_3168_ = lean_unbox(v_b_3159_);
v_res_3169_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__1(v_inst_3156_, v_R_3157_, v_a_3158_, v_b_boxed_3168_, v_c_3160_, v___y_3161_, v___y_3162_, v___y_3163_, v___y_3164_, v___y_3165_, v___y_3166_);
lean_dec(v___y_3166_);
lean_dec_ref(v___y_3165_);
lean_dec(v___y_3164_);
lean_dec_ref(v___y_3163_);
lean_dec(v___y_3162_);
lean_dec_ref(v___y_3161_);
return v_res_3169_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsTop_spec__0___redArg(lean_object* v_as_3170_, size_t v_sz_3171_, size_t v_i_3172_, uint8_t v_b_3173_, lean_object* v___y_3174_, lean_object* v___y_3175_){
_start:
{
uint8_t v_a_3178_; uint8_t v___x_3182_; 
v___x_3182_ = lean_usize_dec_lt(v_i_3172_, v_sz_3171_);
if (v___x_3182_ == 0)
{
lean_object* v___x_3183_; lean_object* v___x_3184_; 
v___x_3183_ = lean_box(v_b_3173_);
v___x_3184_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3184_, 0, v___x_3183_);
return v___x_3184_;
}
else
{
lean_object* v_a_3185_; lean_object* v_fvarId_3186_; lean_object* v___x_3187_; 
v_a_3185_ = lean_array_uget_borrowed(v_as_3170_, v_i_3172_);
v_fvarId_3186_ = lean_ctor_get(v_a_3185_, 0);
v___x_3187_ = l_Lean_Compiler_LCNF_UnreachableBranches_findVarValue___redArg(v_fvarId_3186_, v___y_3174_, v___y_3175_);
if (lean_ptr_tag(v___x_3187_) == 0)
{
lean_object* v_a_3188_; lean_object* v___x_3189_; uint8_t v___x_3190_; 
v_a_3188_ = lean_ctor_get(v___x_3187_, 0);
lean_inc(v_a_3188_);
lean_dec_ref_known(v___x_3187_, 1);
v___x_3189_ = lean_box(1);
v___x_3190_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_beq(v___x_3189_, v_a_3188_);
lean_dec(v_a_3188_);
if (v___x_3190_ == 0)
{
lean_object* v___f_3191_; lean_object* v___x_3192_; 
lean_inc(v_fvarId_3186_);
v___f_3191_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__0___redArg___lam__0), 3, 2);
lean_closure_set(v___f_3191_, 0, v_fvarId_3186_);
lean_closure_set(v___f_3191_, 1, v___x_3189_);
v___x_3192_ = l_Lean_Compiler_LCNF_UnreachableBranches_modifyAssignment___redArg(v___f_3191_, v___y_3174_, v___y_3175_);
if (lean_ptr_tag(v___x_3192_) == 0)
{
lean_dec_ref_known(v___x_3192_, 1);
v_a_3178_ = v___x_3182_;
goto v___jp_3177_;
}
else
{
lean_object* v_a_3193_; lean_object* v___x_3195_; uint8_t v_isShared_3196_; uint8_t v_isSharedCheck_3200_; 
v_a_3193_ = lean_ctor_get(v___x_3192_, 0);
v_isSharedCheck_3200_ = !lean_is_exclusive(v___x_3192_);
if (v_isSharedCheck_3200_ == 0)
{
v___x_3195_ = v___x_3192_;
v_isShared_3196_ = v_isSharedCheck_3200_;
goto v_resetjp_3194_;
}
else
{
lean_inc(v_a_3193_);
lean_dec(v___x_3192_);
v___x_3195_ = lean_box(0);
v_isShared_3196_ = v_isSharedCheck_3200_;
goto v_resetjp_3194_;
}
v_resetjp_3194_:
{
lean_object* v___x_3198_; 
if (v_isShared_3196_ == 0)
{
v___x_3198_ = v___x_3195_;
goto v_reusejp_3197_;
}
else
{
lean_object* v_reuseFailAlloc_3199_; 
v_reuseFailAlloc_3199_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3199_, 0, v_a_3193_);
v___x_3198_ = v_reuseFailAlloc_3199_;
goto v_reusejp_3197_;
}
v_reusejp_3197_:
{
return v___x_3198_;
}
}
}
}
else
{
v_a_3178_ = v_b_3173_;
goto v___jp_3177_;
}
}
else
{
lean_object* v_a_3201_; lean_object* v___x_3203_; uint8_t v_isShared_3204_; uint8_t v_isSharedCheck_3208_; 
v_a_3201_ = lean_ctor_get(v___x_3187_, 0);
v_isSharedCheck_3208_ = !lean_is_exclusive(v___x_3187_);
if (v_isSharedCheck_3208_ == 0)
{
v___x_3203_ = v___x_3187_;
v_isShared_3204_ = v_isSharedCheck_3208_;
goto v_resetjp_3202_;
}
else
{
lean_inc(v_a_3201_);
lean_dec(v___x_3187_);
v___x_3203_ = lean_box(0);
v_isShared_3204_ = v_isSharedCheck_3208_;
goto v_resetjp_3202_;
}
v_resetjp_3202_:
{
lean_object* v___x_3206_; 
if (v_isShared_3204_ == 0)
{
v___x_3206_ = v___x_3203_;
goto v_reusejp_3205_;
}
else
{
lean_object* v_reuseFailAlloc_3207_; 
v_reuseFailAlloc_3207_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3207_, 0, v_a_3201_);
v___x_3206_ = v_reuseFailAlloc_3207_;
goto v_reusejp_3205_;
}
v_reusejp_3205_:
{
return v___x_3206_;
}
}
}
}
v___jp_3177_:
{
size_t v___x_3179_; size_t v___x_3180_; 
v___x_3179_ = ((size_t)1ULL);
v___x_3180_ = lean_usize_add(v_i_3172_, v___x_3179_);
v_i_3172_ = v___x_3180_;
v_b_3173_ = v_a_3178_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsTop_spec__0___redArg___boxed(lean_object* v_as_3209_, lean_object* v_sz_3210_, lean_object* v_i_3211_, lean_object* v_b_3212_, lean_object* v___y_3213_, lean_object* v___y_3214_, lean_object* v___y_3215_){
_start:
{
size_t v_sz_boxed_3216_; size_t v_i_boxed_3217_; uint8_t v_b_boxed_3218_; lean_object* v_res_3219_; 
v_sz_boxed_3216_ = lean_unbox_usize(v_sz_3210_);
lean_dec(v_sz_3210_);
v_i_boxed_3217_ = lean_unbox_usize(v_i_3211_);
lean_dec(v_i_3211_);
v_b_boxed_3218_ = lean_unbox(v_b_3212_);
v_res_3219_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsTop_spec__0___redArg(v_as_3209_, v_sz_boxed_3216_, v_i_boxed_3217_, v_b_boxed_3218_, v___y_3213_, v___y_3214_);
lean_dec(v___y_3214_);
lean_dec_ref(v___y_3213_);
lean_dec_ref(v_as_3209_);
return v_res_3219_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsTop(lean_object* v_params_3220_, lean_object* v_a_3221_, lean_object* v_a_3222_, lean_object* v_a_3223_, lean_object* v_a_3224_, lean_object* v_a_3225_, lean_object* v_a_3226_){
_start:
{
uint8_t v_ret_3228_; size_t v_sz_3229_; size_t v___x_3230_; lean_object* v___x_3231_; 
v_ret_3228_ = 0;
v_sz_3229_ = lean_array_size(v_params_3220_);
v___x_3230_ = ((size_t)0ULL);
v___x_3231_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsTop_spec__0___redArg(v_params_3220_, v_sz_3229_, v___x_3230_, v_ret_3228_, v_a_3221_, v_a_3222_);
return v___x_3231_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsTop___boxed(lean_object* v_params_3232_, lean_object* v_a_3233_, lean_object* v_a_3234_, lean_object* v_a_3235_, lean_object* v_a_3236_, lean_object* v_a_3237_, lean_object* v_a_3238_, lean_object* v_a_3239_){
_start:
{
lean_object* v_res_3240_; 
v_res_3240_ = l_Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsTop(v_params_3232_, v_a_3233_, v_a_3234_, v_a_3235_, v_a_3236_, v_a_3237_, v_a_3238_);
lean_dec(v_a_3238_);
lean_dec_ref(v_a_3237_);
lean_dec(v_a_3236_);
lean_dec_ref(v_a_3235_);
lean_dec(v_a_3234_);
lean_dec_ref(v_a_3233_);
lean_dec_ref(v_params_3232_);
return v_res_3240_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsTop_spec__0(lean_object* v_as_3241_, size_t v_sz_3242_, size_t v_i_3243_, uint8_t v_b_3244_, lean_object* v___y_3245_, lean_object* v___y_3246_, lean_object* v___y_3247_, lean_object* v___y_3248_, lean_object* v___y_3249_, lean_object* v___y_3250_){
_start:
{
lean_object* v___x_3252_; 
v___x_3252_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsTop_spec__0___redArg(v_as_3241_, v_sz_3242_, v_i_3243_, v_b_3244_, v___y_3245_, v___y_3246_);
return v___x_3252_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsTop_spec__0___boxed(lean_object* v_as_3253_, lean_object* v_sz_3254_, lean_object* v_i_3255_, lean_object* v_b_3256_, lean_object* v___y_3257_, lean_object* v___y_3258_, lean_object* v___y_3259_, lean_object* v___y_3260_, lean_object* v___y_3261_, lean_object* v___y_3262_, lean_object* v___y_3263_){
_start:
{
size_t v_sz_boxed_3264_; size_t v_i_boxed_3265_; uint8_t v_b_boxed_3266_; lean_object* v_res_3267_; 
v_sz_boxed_3264_ = lean_unbox_usize(v_sz_3254_);
lean_dec(v_sz_3254_);
v_i_boxed_3265_ = lean_unbox_usize(v_i_3255_);
lean_dec(v_i_3255_);
v_b_boxed_3266_ = lean_unbox(v_b_3256_);
v_res_3267_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsTop_spec__0(v_as_3253_, v_sz_boxed_3264_, v_i_boxed_3265_, v_b_boxed_3266_, v___y_3257_, v___y_3258_, v___y_3259_, v___y_3260_, v___y_3261_, v___y_3262_);
lean_dec(v___y_3262_);
lean_dec_ref(v___y_3261_);
lean_dec(v___y_3260_);
lean_dec_ref(v___y_3259_);
lean_dec(v___y_3258_);
lean_dec_ref(v___y_3257_);
lean_dec_ref(v_as_3253_);
return v_res_3267_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams_spec__0___redArg(lean_object* v_as_3268_, size_t v_i_3269_, size_t v_stop_3270_, lean_object* v_b_3271_, lean_object* v___y_3272_, lean_object* v___y_3273_){
_start:
{
uint8_t v___x_3275_; 
v___x_3275_ = lean_usize_dec_eq(v_i_3269_, v_stop_3270_);
if (v___x_3275_ == 0)
{
lean_object* v___x_3276_; lean_object* v_fvarId_3277_; lean_object* v___x_3278_; 
v___x_3276_ = lean_array_uget_borrowed(v_as_3268_, v_i_3269_);
v_fvarId_3277_ = lean_ctor_get(v___x_3276_, 0);
lean_inc(v_fvarId_3277_);
v___x_3278_ = l_Lean_Compiler_LCNF_UnreachableBranches_resetVarAssignment___redArg(v_fvarId_3277_, v___y_3272_, v___y_3273_);
if (lean_ptr_tag(v___x_3278_) == 0)
{
lean_object* v_a_3279_; size_t v___x_3280_; size_t v___x_3281_; 
v_a_3279_ = lean_ctor_get(v___x_3278_, 0);
lean_inc(v_a_3279_);
lean_dec_ref_known(v___x_3278_, 1);
v___x_3280_ = ((size_t)1ULL);
v___x_3281_ = lean_usize_add(v_i_3269_, v___x_3280_);
v_i_3269_ = v___x_3281_;
v_b_3271_ = v_a_3279_;
goto _start;
}
else
{
return v___x_3278_;
}
}
else
{
lean_object* v___x_3283_; 
v___x_3283_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3283_, 0, v_b_3271_);
return v___x_3283_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams_spec__0___redArg___boxed(lean_object* v_as_3284_, lean_object* v_i_3285_, lean_object* v_stop_3286_, lean_object* v_b_3287_, lean_object* v___y_3288_, lean_object* v___y_3289_, lean_object* v___y_3290_){
_start:
{
size_t v_i_boxed_3291_; size_t v_stop_boxed_3292_; lean_object* v_res_3293_; 
v_i_boxed_3291_ = lean_unbox_usize(v_i_3285_);
lean_dec(v_i_3285_);
v_stop_boxed_3292_ = lean_unbox_usize(v_stop_3286_);
lean_dec(v_stop_3286_);
v_res_3293_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams_spec__0___redArg(v_as_3284_, v_i_boxed_3291_, v_stop_boxed_3292_, v_b_3287_, v___y_3288_, v___y_3289_);
lean_dec(v___y_3289_);
lean_dec_ref(v___y_3288_);
lean_dec_ref(v_as_3284_);
return v_res_3293_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams(lean_object* v_x_3294_, lean_object* v_a_3295_, lean_object* v_a_3296_, lean_object* v_a_3297_, lean_object* v_a_3298_, lean_object* v_a_3299_, lean_object* v_a_3300_){
_start:
{
lean_object* v_decl_3303_; lean_object* v_k_3304_; lean_object* v___y_3305_; lean_object* v___y_3306_; lean_object* v___y_3307_; lean_object* v___y_3308_; lean_object* v___y_3309_; lean_object* v___y_3310_; 
switch(lean_ptr_tag(v_x_3294_))
{
case 0:
{
lean_object* v_k_3321_; 
v_k_3321_ = lean_ctor_get(v_x_3294_, 1);
lean_inc_ref(v_k_3321_);
lean_dec_ref_known(v_x_3294_, 2);
v_x_3294_ = v_k_3321_;
goto _start;
}
case 3:
{
lean_object* v___x_3323_; lean_object* v___x_3324_; 
lean_dec_ref_known(v_x_3294_, 2);
v___x_3323_ = lean_box(0);
v___x_3324_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3324_, 0, v___x_3323_);
return v___x_3324_;
}
case 4:
{
lean_object* v_cases_3325_; lean_object* v___x_3327_; uint8_t v_isShared_3328_; uint8_t v_isSharedCheck_3340_; 
v_cases_3325_ = lean_ctor_get(v_x_3294_, 0);
v_isSharedCheck_3340_ = !lean_is_exclusive(v_x_3294_);
if (v_isSharedCheck_3340_ == 0)
{
v___x_3327_ = v_x_3294_;
v_isShared_3328_ = v_isSharedCheck_3340_;
goto v_resetjp_3326_;
}
else
{
lean_inc(v_cases_3325_);
lean_dec(v_x_3294_);
v___x_3327_ = lean_box(0);
v_isShared_3328_ = v_isSharedCheck_3340_;
goto v_resetjp_3326_;
}
v_resetjp_3326_:
{
lean_object* v_alts_3329_; lean_object* v___x_3330_; lean_object* v___x_3331_; lean_object* v___x_3332_; uint8_t v___x_3333_; 
v_alts_3329_ = lean_ctor_get(v_cases_3325_, 3);
lean_inc_ref(v_alts_3329_);
lean_dec_ref(v_cases_3325_);
v___x_3330_ = lean_unsigned_to_nat(0u);
v___x_3331_ = lean_array_get_size(v_alts_3329_);
v___x_3332_ = lean_box(0);
v___x_3333_ = lean_nat_dec_lt(v___x_3330_, v___x_3331_);
if (v___x_3333_ == 0)
{
lean_object* v___x_3335_; 
lean_dec_ref(v_alts_3329_);
if (v_isShared_3328_ == 0)
{
lean_ctor_set_tag(v___x_3327_, 0);
lean_ctor_set(v___x_3327_, 0, v___x_3332_);
v___x_3335_ = v___x_3327_;
goto v_reusejp_3334_;
}
else
{
lean_object* v_reuseFailAlloc_3336_; 
v_reuseFailAlloc_3336_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3336_, 0, v___x_3332_);
v___x_3335_ = v_reuseFailAlloc_3336_;
goto v_reusejp_3334_;
}
v_reusejp_3334_:
{
return v___x_3335_;
}
}
else
{
size_t v___x_3337_; size_t v___x_3338_; lean_object* v___x_3339_; 
lean_del_object(v___x_3327_);
v___x_3337_ = ((size_t)0ULL);
v___x_3338_ = lean_usize_of_nat(v___x_3331_);
v___x_3339_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams_spec__1(v_alts_3329_, v___x_3337_, v___x_3338_, v___x_3332_, v_a_3295_, v_a_3296_, v_a_3297_, v_a_3298_, v_a_3299_, v_a_3300_);
lean_dec_ref(v_alts_3329_);
return v___x_3339_;
}
}
}
case 5:
{
lean_object* v___x_3342_; uint8_t v_isShared_3343_; uint8_t v_isSharedCheck_3348_; 
v_isSharedCheck_3348_ = !lean_is_exclusive(v_x_3294_);
if (v_isSharedCheck_3348_ == 0)
{
lean_object* v_unused_3349_; 
v_unused_3349_ = lean_ctor_get(v_x_3294_, 0);
lean_dec(v_unused_3349_);
v___x_3342_ = v_x_3294_;
v_isShared_3343_ = v_isSharedCheck_3348_;
goto v_resetjp_3341_;
}
else
{
lean_dec(v_x_3294_);
v___x_3342_ = lean_box(0);
v_isShared_3343_ = v_isSharedCheck_3348_;
goto v_resetjp_3341_;
}
v_resetjp_3341_:
{
lean_object* v___x_3344_; lean_object* v___x_3346_; 
v___x_3344_ = lean_box(0);
if (v_isShared_3343_ == 0)
{
lean_ctor_set_tag(v___x_3342_, 0);
lean_ctor_set(v___x_3342_, 0, v___x_3344_);
v___x_3346_ = v___x_3342_;
goto v_reusejp_3345_;
}
else
{
lean_object* v_reuseFailAlloc_3347_; 
v_reuseFailAlloc_3347_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3347_, 0, v___x_3344_);
v___x_3346_ = v_reuseFailAlloc_3347_;
goto v_reusejp_3345_;
}
v_reusejp_3345_:
{
return v___x_3346_;
}
}
}
case 6:
{
lean_object* v___x_3351_; uint8_t v_isShared_3352_; uint8_t v_isSharedCheck_3357_; 
v_isSharedCheck_3357_ = !lean_is_exclusive(v_x_3294_);
if (v_isSharedCheck_3357_ == 0)
{
lean_object* v_unused_3358_; 
v_unused_3358_ = lean_ctor_get(v_x_3294_, 0);
lean_dec(v_unused_3358_);
v___x_3351_ = v_x_3294_;
v_isShared_3352_ = v_isSharedCheck_3357_;
goto v_resetjp_3350_;
}
else
{
lean_dec(v_x_3294_);
v___x_3351_ = lean_box(0);
v_isShared_3352_ = v_isSharedCheck_3357_;
goto v_resetjp_3350_;
}
v_resetjp_3350_:
{
lean_object* v___x_3353_; lean_object* v___x_3355_; 
v___x_3353_ = lean_box(0);
if (v_isShared_3352_ == 0)
{
lean_ctor_set_tag(v___x_3351_, 0);
lean_ctor_set(v___x_3351_, 0, v___x_3353_);
v___x_3355_ = v___x_3351_;
goto v_reusejp_3354_;
}
else
{
lean_object* v_reuseFailAlloc_3356_; 
v_reuseFailAlloc_3356_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3356_, 0, v___x_3353_);
v___x_3355_ = v_reuseFailAlloc_3356_;
goto v_reusejp_3354_;
}
v_reusejp_3354_:
{
return v___x_3355_;
}
}
}
default: 
{
lean_object* v_decl_3359_; lean_object* v_k_3360_; 
v_decl_3359_ = lean_ctor_get(v_x_3294_, 0);
lean_inc_ref(v_decl_3359_);
v_k_3360_ = lean_ctor_get(v_x_3294_, 1);
lean_inc_ref(v_k_3360_);
lean_dec_ref(v_x_3294_);
v_decl_3303_ = v_decl_3359_;
v_k_3304_ = v_k_3360_;
v___y_3305_ = v_a_3295_;
v___y_3306_ = v_a_3296_;
v___y_3307_ = v_a_3297_;
v___y_3308_ = v_a_3298_;
v___y_3309_ = v_a_3299_;
v___y_3310_ = v_a_3300_;
goto v___jp_3302_;
}
}
v___jp_3302_:
{
lean_object* v_params_3311_; lean_object* v___x_3312_; lean_object* v___x_3313_; uint8_t v___x_3314_; 
v_params_3311_ = lean_ctor_get(v_decl_3303_, 2);
lean_inc_ref(v_params_3311_);
lean_dec_ref(v_decl_3303_);
v___x_3312_ = lean_unsigned_to_nat(0u);
v___x_3313_ = lean_array_get_size(v_params_3311_);
v___x_3314_ = lean_nat_dec_lt(v___x_3312_, v___x_3313_);
if (v___x_3314_ == 0)
{
lean_dec_ref(v_params_3311_);
v_x_3294_ = v_k_3304_;
v_a_3295_ = v___y_3305_;
v_a_3296_ = v___y_3306_;
v_a_3297_ = v___y_3307_;
v_a_3298_ = v___y_3308_;
v_a_3299_ = v___y_3309_;
v_a_3300_ = v___y_3310_;
goto _start;
}
else
{
lean_object* v___x_3316_; size_t v___x_3317_; size_t v___x_3318_; lean_object* v___x_3319_; 
v___x_3316_ = lean_box(0);
v___x_3317_ = ((size_t)0ULL);
v___x_3318_ = lean_usize_of_nat(v___x_3313_);
v___x_3319_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams_spec__0___redArg(v_params_3311_, v___x_3317_, v___x_3318_, v___x_3316_, v___y_3305_, v___y_3306_);
lean_dec_ref(v_params_3311_);
if (lean_ptr_tag(v___x_3319_) == 0)
{
lean_dec_ref_known(v___x_3319_, 1);
v_x_3294_ = v_k_3304_;
v_a_3295_ = v___y_3305_;
v_a_3296_ = v___y_3306_;
v_a_3297_ = v___y_3307_;
v_a_3298_ = v___y_3308_;
v_a_3299_ = v___y_3309_;
v_a_3300_ = v___y_3310_;
goto _start;
}
else
{
lean_dec_ref(v_k_3304_);
return v___x_3319_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams_spec__1(lean_object* v_as_3361_, size_t v_i_3362_, size_t v_stop_3363_, lean_object* v_b_3364_, lean_object* v___y_3365_, lean_object* v___y_3366_, lean_object* v___y_3367_, lean_object* v___y_3368_, lean_object* v___y_3369_, lean_object* v___y_3370_){
_start:
{
lean_object* v___y_3373_; uint8_t v___x_3379_; 
v___x_3379_ = lean_usize_dec_eq(v_i_3362_, v_stop_3363_);
if (v___x_3379_ == 0)
{
lean_object* v___x_3380_; 
v___x_3380_ = lean_array_uget_borrowed(v_as_3361_, v_i_3362_);
switch(lean_obj_tag(v___x_3380_))
{
case 0:
{
lean_object* v_code_3381_; 
v_code_3381_ = lean_ctor_get(v___x_3380_, 2);
lean_inc_ref(v_code_3381_);
v___y_3373_ = v_code_3381_;
goto v___jp_3372_;
}
case 1:
{
lean_object* v_code_3382_; 
v_code_3382_ = lean_ctor_get(v___x_3380_, 1);
lean_inc_ref(v_code_3382_);
v___y_3373_ = v_code_3382_;
goto v___jp_3372_;
}
case 2:
{
lean_object* v_code_3383_; 
v_code_3383_ = lean_ctor_get(v___x_3380_, 0);
lean_inc_ref(v_code_3383_);
v___y_3373_ = v_code_3383_;
goto v___jp_3372_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_3384_; 
v___x_3384_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3384_, 0, v_b_3364_);
return v___x_3384_;
}
v___jp_3372_:
{
lean_object* v___x_3374_; 
v___x_3374_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams(v___y_3373_, v___y_3365_, v___y_3366_, v___y_3367_, v___y_3368_, v___y_3369_, v___y_3370_);
if (lean_ptr_tag(v___x_3374_) == 0)
{
lean_object* v_a_3375_; size_t v___x_3376_; size_t v___x_3377_; 
v_a_3375_ = lean_ctor_get(v___x_3374_, 0);
lean_inc(v_a_3375_);
lean_dec_ref_known(v___x_3374_, 1);
v___x_3376_ = ((size_t)1ULL);
v___x_3377_ = lean_usize_add(v_i_3362_, v___x_3376_);
v_i_3362_ = v___x_3377_;
v_b_3364_ = v_a_3375_;
goto _start;
}
else
{
return v___x_3374_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams_spec__1___boxed(lean_object* v_as_3385_, lean_object* v_i_3386_, lean_object* v_stop_3387_, lean_object* v_b_3388_, lean_object* v___y_3389_, lean_object* v___y_3390_, lean_object* v___y_3391_, lean_object* v___y_3392_, lean_object* v___y_3393_, lean_object* v___y_3394_, lean_object* v___y_3395_){
_start:
{
size_t v_i_boxed_3396_; size_t v_stop_boxed_3397_; lean_object* v_res_3398_; 
v_i_boxed_3396_ = lean_unbox_usize(v_i_3386_);
lean_dec(v_i_3386_);
v_stop_boxed_3397_ = lean_unbox_usize(v_stop_3387_);
lean_dec(v_stop_3387_);
v_res_3398_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams_spec__1(v_as_3385_, v_i_boxed_3396_, v_stop_boxed_3397_, v_b_3388_, v___y_3389_, v___y_3390_, v___y_3391_, v___y_3392_, v___y_3393_, v___y_3394_);
lean_dec(v___y_3394_);
lean_dec_ref(v___y_3393_);
lean_dec(v___y_3392_);
lean_dec_ref(v___y_3391_);
lean_dec(v___y_3390_);
lean_dec_ref(v___y_3389_);
lean_dec_ref(v_as_3385_);
return v_res_3398_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams___boxed(lean_object* v_x_3399_, lean_object* v_a_3400_, lean_object* v_a_3401_, lean_object* v_a_3402_, lean_object* v_a_3403_, lean_object* v_a_3404_, lean_object* v_a_3405_, lean_object* v_a_3406_){
_start:
{
lean_object* v_res_3407_; 
v_res_3407_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams(v_x_3399_, v_a_3400_, v_a_3401_, v_a_3402_, v_a_3403_, v_a_3404_, v_a_3405_);
lean_dec(v_a_3405_);
lean_dec_ref(v_a_3404_);
lean_dec(v_a_3403_);
lean_dec_ref(v_a_3402_);
lean_dec(v_a_3401_);
lean_dec_ref(v_a_3400_);
return v_res_3407_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams_spec__0(lean_object* v_as_3408_, size_t v_i_3409_, size_t v_stop_3410_, lean_object* v_b_3411_, lean_object* v___y_3412_, lean_object* v___y_3413_, lean_object* v___y_3414_, lean_object* v___y_3415_, lean_object* v___y_3416_, lean_object* v___y_3417_){
_start:
{
lean_object* v___x_3419_; 
v___x_3419_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams_spec__0___redArg(v_as_3408_, v_i_3409_, v_stop_3410_, v_b_3411_, v___y_3412_, v___y_3413_);
return v___x_3419_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams_spec__0___boxed(lean_object* v_as_3420_, lean_object* v_i_3421_, lean_object* v_stop_3422_, lean_object* v_b_3423_, lean_object* v___y_3424_, lean_object* v___y_3425_, lean_object* v___y_3426_, lean_object* v___y_3427_, lean_object* v___y_3428_, lean_object* v___y_3429_, lean_object* v___y_3430_){
_start:
{
size_t v_i_boxed_3431_; size_t v_stop_boxed_3432_; lean_object* v_res_3433_; 
v_i_boxed_3431_ = lean_unbox_usize(v_i_3421_);
lean_dec(v_i_3421_);
v_stop_boxed_3432_ = lean_unbox_usize(v_stop_3422_);
lean_dec(v_stop_3422_);
v_res_3433_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams_spec__0(v_as_3420_, v_i_boxed_3431_, v_stop_boxed_3432_, v_b_3423_, v___y_3424_, v___y_3425_, v___y_3426_, v___y_3427_, v___y_3428_, v___y_3429_);
lean_dec(v___y_3429_);
lean_dec_ref(v___y_3428_);
lean_dec(v___y_3427_);
lean_dec_ref(v___y_3426_);
lean_dec(v___y_3425_);
lean_dec_ref(v___y_3424_);
lean_dec_ref(v_as_3420_);
return v_res_3433_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__0___redArg(lean_object* v_a_3434_, lean_object* v_b_3435_){
_start:
{
lean_object* v_array_3436_; lean_object* v_start_3437_; lean_object* v_stop_3438_; lean_object* v___x_3440_; uint8_t v_isShared_3441_; uint8_t v_isSharedCheck_3451_; 
v_array_3436_ = lean_ctor_get(v_a_3434_, 0);
v_start_3437_ = lean_ctor_get(v_a_3434_, 1);
v_stop_3438_ = lean_ctor_get(v_a_3434_, 2);
v_isSharedCheck_3451_ = !lean_is_exclusive(v_a_3434_);
if (v_isSharedCheck_3451_ == 0)
{
v___x_3440_ = v_a_3434_;
v_isShared_3441_ = v_isSharedCheck_3451_;
goto v_resetjp_3439_;
}
else
{
lean_inc(v_stop_3438_);
lean_inc(v_start_3437_);
lean_inc(v_array_3436_);
lean_dec(v_a_3434_);
v___x_3440_ = lean_box(0);
v_isShared_3441_ = v_isSharedCheck_3451_;
goto v_resetjp_3439_;
}
v_resetjp_3439_:
{
uint8_t v___x_3442_; 
v___x_3442_ = lean_nat_dec_lt(v_start_3437_, v_stop_3438_);
if (v___x_3442_ == 0)
{
lean_del_object(v___x_3440_);
lean_dec(v_stop_3438_);
lean_dec(v_start_3437_);
lean_dec_ref(v_array_3436_);
return v_b_3435_;
}
else
{
lean_object* v___x_3443_; lean_object* v___x_3444_; lean_object* v___x_3446_; 
v___x_3443_ = lean_unsigned_to_nat(1u);
v___x_3444_ = lean_nat_add(v_start_3437_, v___x_3443_);
lean_inc_ref(v_array_3436_);
if (v_isShared_3441_ == 0)
{
lean_ctor_set(v___x_3440_, 1, v___x_3444_);
v___x_3446_ = v___x_3440_;
goto v_reusejp_3445_;
}
else
{
lean_object* v_reuseFailAlloc_3450_; 
v_reuseFailAlloc_3450_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3450_, 0, v_array_3436_);
lean_ctor_set(v_reuseFailAlloc_3450_, 1, v___x_3444_);
lean_ctor_set(v_reuseFailAlloc_3450_, 2, v_stop_3438_);
v___x_3446_ = v_reuseFailAlloc_3450_;
goto v_reusejp_3445_;
}
v_reusejp_3445_:
{
lean_object* v___x_3447_; lean_object* v___x_3448_; 
v___x_3447_ = lean_array_fget(v_array_3436_, v_start_3437_);
lean_dec(v_start_3437_);
lean_dec_ref(v_array_3436_);
v___x_3448_ = lean_array_push(v_b_3435_, v___x_3447_);
v_a_3434_ = v___x_3446_;
v_b_3435_ = v___x_3448_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__1___redArg(size_t v_sz_3452_, size_t v_i_3453_, lean_object* v_bs_3454_, lean_object* v___y_3455_, lean_object* v___y_3456_){
_start:
{
uint8_t v___x_3458_; 
v___x_3458_ = lean_usize_dec_lt(v_i_3453_, v_sz_3452_);
if (v___x_3458_ == 0)
{
lean_object* v___x_3459_; 
v___x_3459_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3459_, 0, v_bs_3454_);
return v___x_3459_;
}
else
{
lean_object* v_v_3460_; lean_object* v___x_3461_; lean_object* v_bs_x27_3462_; lean_object* v___x_3463_; 
v_v_3460_ = lean_array_uget(v_bs_3454_, v_i_3453_);
v___x_3461_ = lean_unsigned_to_nat(0u);
v_bs_x27_3462_ = lean_array_uset(v_bs_3454_, v_i_3453_, v___x_3461_);
v___x_3463_ = l_Lean_Compiler_LCNF_UnreachableBranches_findArgValue___redArg(v_v_3460_, v___y_3455_, v___y_3456_);
lean_dec(v_v_3460_);
if (lean_ptr_tag(v___x_3463_) == 0)
{
lean_object* v_a_3464_; size_t v___x_3465_; size_t v___x_3466_; lean_object* v___x_3467_; 
v_a_3464_ = lean_ctor_get(v___x_3463_, 0);
lean_inc(v_a_3464_);
lean_dec_ref_known(v___x_3463_, 1);
v___x_3465_ = ((size_t)1ULL);
v___x_3466_ = lean_usize_add(v_i_3453_, v___x_3465_);
v___x_3467_ = lean_array_uset(v_bs_x27_3462_, v_i_3453_, v_a_3464_);
v_i_3453_ = v___x_3466_;
v_bs_3454_ = v___x_3467_;
goto _start;
}
else
{
lean_object* v_a_3469_; lean_object* v___x_3471_; uint8_t v_isShared_3472_; uint8_t v_isSharedCheck_3476_; 
lean_dec_ref(v_bs_x27_3462_);
v_a_3469_ = lean_ctor_get(v___x_3463_, 0);
v_isSharedCheck_3476_ = !lean_is_exclusive(v___x_3463_);
if (v_isSharedCheck_3476_ == 0)
{
v___x_3471_ = v___x_3463_;
v_isShared_3472_ = v_isSharedCheck_3476_;
goto v_resetjp_3470_;
}
else
{
lean_inc(v_a_3469_);
lean_dec(v___x_3463_);
v___x_3471_ = lean_box(0);
v_isShared_3472_ = v_isSharedCheck_3476_;
goto v_resetjp_3470_;
}
v_resetjp_3470_:
{
lean_object* v___x_3474_; 
if (v_isShared_3472_ == 0)
{
v___x_3474_ = v___x_3471_;
goto v_reusejp_3473_;
}
else
{
lean_object* v_reuseFailAlloc_3475_; 
v_reuseFailAlloc_3475_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3475_, 0, v_a_3469_);
v___x_3474_ = v_reuseFailAlloc_3475_;
goto v_reusejp_3473_;
}
v_reusejp_3473_:
{
return v___x_3474_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__1___redArg___boxed(lean_object* v_sz_3477_, lean_object* v_i_3478_, lean_object* v_bs_3479_, lean_object* v___y_3480_, lean_object* v___y_3481_, lean_object* v___y_3482_){
_start:
{
size_t v_sz_boxed_3483_; size_t v_i_boxed_3484_; lean_object* v_res_3485_; 
v_sz_boxed_3483_ = lean_unbox_usize(v_sz_3477_);
lean_dec(v_sz_3477_);
v_i_boxed_3484_ = lean_unbox_usize(v_i_3478_);
lean_dec(v_i_3478_);
v_res_3485_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__1___redArg(v_sz_boxed_3483_, v_i_boxed_3484_, v_bs_3479_, v___y_3480_, v___y_3481_);
lean_dec(v___y_3481_);
lean_dec_ref(v___y_3480_);
return v_res_3485_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__7___redArg(lean_object* v_as_3486_, size_t v_i_3487_, size_t v_stop_3488_, lean_object* v_b_3489_, lean_object* v___y_3490_, lean_object* v___y_3491_, lean_object* v___y_3492_){
_start:
{
uint8_t v___x_3494_; 
v___x_3494_ = lean_usize_dec_eq(v_i_3487_, v_stop_3488_);
if (v___x_3494_ == 0)
{
lean_object* v___x_3495_; lean_object* v_fvarId_3496_; lean_object* v___x_3497_; lean_object* v___x_3498_; 
v___x_3495_ = lean_array_uget_borrowed(v_as_3486_, v_i_3487_);
v_fvarId_3496_ = lean_ctor_get(v___x_3495_, 0);
v___x_3497_ = lean_box(1);
lean_inc(v_fvarId_3496_);
v___x_3498_ = l_Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment___redArg(v_fvarId_3496_, v___x_3497_, v___y_3490_, v___y_3491_, v___y_3492_);
if (lean_ptr_tag(v___x_3498_) == 0)
{
lean_object* v_a_3499_; size_t v___x_3500_; size_t v___x_3501_; 
v_a_3499_ = lean_ctor_get(v___x_3498_, 0);
lean_inc(v_a_3499_);
lean_dec_ref_known(v___x_3498_, 1);
v___x_3500_ = ((size_t)1ULL);
v___x_3501_ = lean_usize_add(v_i_3487_, v___x_3500_);
v_i_3487_ = v___x_3501_;
v_b_3489_ = v_a_3499_;
goto _start;
}
else
{
return v___x_3498_;
}
}
else
{
lean_object* v___x_3503_; 
v___x_3503_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3503_, 0, v_b_3489_);
return v___x_3503_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__7___redArg___boxed(lean_object* v_as_3504_, lean_object* v_i_3505_, lean_object* v_stop_3506_, lean_object* v_b_3507_, lean_object* v___y_3508_, lean_object* v___y_3509_, lean_object* v___y_3510_, lean_object* v___y_3511_){
_start:
{
size_t v_i_boxed_3512_; size_t v_stop_boxed_3513_; lean_object* v_res_3514_; 
v_i_boxed_3512_ = lean_unbox_usize(v_i_3505_);
lean_dec(v_i_3505_);
v_stop_boxed_3513_ = lean_unbox_usize(v_stop_3506_);
lean_dec(v_stop_3506_);
v_res_3514_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__7___redArg(v_as_3504_, v_i_boxed_3512_, v_stop_boxed_3513_, v_b_3507_, v___y_3508_, v___y_3509_, v___y_3510_);
lean_dec(v___y_3510_);
lean_dec(v___y_3509_);
lean_dec_ref(v___y_3508_);
lean_dec_ref(v_as_3504_);
return v_res_3514_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__6___redArg(lean_object* v_as_3515_, size_t v_i_3516_, size_t v_stop_3517_, lean_object* v_b_3518_, lean_object* v___y_3519_, lean_object* v___y_3520_, lean_object* v___y_3521_){
_start:
{
uint8_t v___x_3523_; 
v___x_3523_ = lean_usize_dec_eq(v_i_3516_, v_stop_3517_);
if (v___x_3523_ == 0)
{
lean_object* v___x_3524_; lean_object* v_fst_3525_; lean_object* v_snd_3526_; lean_object* v_fvarId_3527_; lean_object* v___x_3528_; 
v___x_3524_ = lean_array_uget_borrowed(v_as_3515_, v_i_3516_);
v_fst_3525_ = lean_ctor_get(v___x_3524_, 0);
v_snd_3526_ = lean_ctor_get(v___x_3524_, 1);
v_fvarId_3527_ = lean_ctor_get(v_fst_3525_, 0);
lean_inc(v_snd_3526_);
lean_inc(v_fvarId_3527_);
v___x_3528_ = l_Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment___redArg(v_fvarId_3527_, v_snd_3526_, v___y_3519_, v___y_3520_, v___y_3521_);
if (lean_ptr_tag(v___x_3528_) == 0)
{
lean_object* v_a_3529_; size_t v___x_3530_; size_t v___x_3531_; 
v_a_3529_ = lean_ctor_get(v___x_3528_, 0);
lean_inc(v_a_3529_);
lean_dec_ref_known(v___x_3528_, 1);
v___x_3530_ = ((size_t)1ULL);
v___x_3531_ = lean_usize_add(v_i_3516_, v___x_3530_);
v_i_3516_ = v___x_3531_;
v_b_3518_ = v_a_3529_;
goto _start;
}
else
{
return v___x_3528_;
}
}
else
{
lean_object* v___x_3533_; 
v___x_3533_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3533_, 0, v_b_3518_);
return v___x_3533_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__6___redArg___boxed(lean_object* v_as_3534_, lean_object* v_i_3535_, lean_object* v_stop_3536_, lean_object* v_b_3537_, lean_object* v___y_3538_, lean_object* v___y_3539_, lean_object* v___y_3540_, lean_object* v___y_3541_){
_start:
{
size_t v_i_boxed_3542_; size_t v_stop_boxed_3543_; lean_object* v_res_3544_; 
v_i_boxed_3542_ = lean_unbox_usize(v_i_3535_);
lean_dec(v_i_3535_);
v_stop_boxed_3543_ = lean_unbox_usize(v_stop_3536_);
lean_dec(v_stop_3536_);
v_res_3544_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__6___redArg(v_as_3534_, v_i_boxed_3542_, v_stop_boxed_3543_, v_b_3537_, v___y_3538_, v___y_3539_, v___y_3540_);
lean_dec(v___y_3540_);
lean_dec(v___y_3539_);
lean_dec_ref(v___y_3538_);
lean_dec_ref(v_as_3534_);
return v_res_3544_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__2(lean_object* v_as_3547_, size_t v_i_3548_, size_t v_stop_3549_, lean_object* v_b_3550_, lean_object* v___y_3551_, lean_object* v___y_3552_, lean_object* v___y_3553_, lean_object* v___y_3554_, lean_object* v___y_3555_, lean_object* v___y_3556_){
_start:
{
uint8_t v___x_3558_; 
v___x_3558_ = lean_usize_dec_eq(v_i_3548_, v_stop_3549_);
if (v___x_3558_ == 0)
{
lean_object* v___x_3559_; lean_object* v___x_3560_; 
v___x_3559_ = lean_array_uget_borrowed(v_as_3547_, v_i_3548_);
v___x_3560_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_handleFunArg(v___x_3559_, v___y_3551_, v___y_3552_, v___y_3553_, v___y_3554_, v___y_3555_, v___y_3556_);
if (lean_ptr_tag(v___x_3560_) == 0)
{
lean_object* v_a_3561_; size_t v___x_3562_; size_t v___x_3563_; 
v_a_3561_ = lean_ctor_get(v___x_3560_, 0);
lean_inc(v_a_3561_);
lean_dec_ref_known(v___x_3560_, 1);
v___x_3562_ = ((size_t)1ULL);
v___x_3563_ = lean_usize_add(v_i_3548_, v___x_3562_);
v_i_3548_ = v___x_3563_;
v_b_3550_ = v_a_3561_;
goto _start;
}
else
{
return v___x_3560_;
}
}
else
{
lean_object* v___x_3565_; 
v___x_3565_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3565_, 0, v_b_3550_);
return v___x_3565_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue(lean_object* v_letVal_3566_, lean_object* v_a_3567_, lean_object* v_a_3568_, lean_object* v_a_3569_, lean_object* v_a_3570_, lean_object* v_a_3571_, lean_object* v_a_3572_){
_start:
{
switch(lean_obj_tag(v_letVal_3566_))
{
case 0:
{
lean_object* v_value_3580_; lean_object* v___x_3582_; uint8_t v_isShared_3583_; uint8_t v_isSharedCheck_3588_; 
v_value_3580_ = lean_ctor_get(v_letVal_3566_, 0);
v_isSharedCheck_3588_ = !lean_is_exclusive(v_letVal_3566_);
if (v_isSharedCheck_3588_ == 0)
{
v___x_3582_ = v_letVal_3566_;
v_isShared_3583_ = v_isSharedCheck_3588_;
goto v_resetjp_3581_;
}
else
{
lean_inc(v_value_3580_);
lean_dec(v_letVal_3566_);
v___x_3582_ = lean_box(0);
v_isShared_3583_ = v_isSharedCheck_3588_;
goto v_resetjp_3581_;
}
v_resetjp_3581_:
{
lean_object* v___x_3584_; lean_object* v___x_3586_; 
v___x_3584_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_ofLCNFLit(v_value_3580_);
lean_dec_ref(v_value_3580_);
if (v_isShared_3583_ == 0)
{
lean_ctor_set(v___x_3582_, 0, v___x_3584_);
v___x_3586_ = v___x_3582_;
goto v_reusejp_3585_;
}
else
{
lean_object* v_reuseFailAlloc_3587_; 
v_reuseFailAlloc_3587_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3587_, 0, v___x_3584_);
v___x_3586_ = v_reuseFailAlloc_3587_;
goto v_reusejp_3585_;
}
v_reusejp_3585_:
{
return v___x_3586_;
}
}
}
case 1:
{
lean_object* v___x_3589_; lean_object* v___x_3590_; 
v___x_3589_ = lean_box(1);
v___x_3590_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3590_, 0, v___x_3589_);
return v___x_3590_;
}
case 2:
{
lean_object* v_idx_3591_; lean_object* v_struct_3592_; lean_object* v___x_3593_; lean_object* v_env_3594_; lean_object* v___x_3595_; 
v_idx_3591_ = lean_ctor_get(v_letVal_3566_, 1);
lean_inc(v_idx_3591_);
v_struct_3592_ = lean_ctor_get(v_letVal_3566_, 2);
lean_inc(v_struct_3592_);
lean_dec_ref_known(v_letVal_3566_, 3);
v___x_3593_ = lean_st_ref_get(v_a_3572_);
v_env_3594_ = lean_ctor_get(v___x_3593_, 0);
lean_inc_ref(v_env_3594_);
lean_dec(v___x_3593_);
v___x_3595_ = l_Lean_Compiler_LCNF_UnreachableBranches_findVarValue___redArg(v_struct_3592_, v_a_3567_, v_a_3568_);
lean_dec(v_struct_3592_);
if (lean_ptr_tag(v___x_3595_) == 0)
{
lean_object* v_a_3596_; lean_object* v___x_3598_; uint8_t v_isShared_3599_; uint8_t v_isSharedCheck_3604_; 
v_a_3596_ = lean_ctor_get(v___x_3595_, 0);
v_isSharedCheck_3604_ = !lean_is_exclusive(v___x_3595_);
if (v_isSharedCheck_3604_ == 0)
{
v___x_3598_ = v___x_3595_;
v_isShared_3599_ = v_isSharedCheck_3604_;
goto v_resetjp_3597_;
}
else
{
lean_inc(v_a_3596_);
lean_dec(v___x_3595_);
v___x_3598_ = lean_box(0);
v_isShared_3599_ = v_isSharedCheck_3604_;
goto v_resetjp_3597_;
}
v_resetjp_3597_:
{
lean_object* v___x_3600_; lean_object* v___x_3602_; 
v___x_3600_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_proj(v_env_3594_, v_a_3596_, v_idx_3591_);
lean_dec(v_idx_3591_);
lean_dec(v_a_3596_);
lean_dec_ref(v_env_3594_);
if (v_isShared_3599_ == 0)
{
lean_ctor_set(v___x_3598_, 0, v___x_3600_);
v___x_3602_ = v___x_3598_;
goto v_reusejp_3601_;
}
else
{
lean_object* v_reuseFailAlloc_3603_; 
v_reuseFailAlloc_3603_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3603_, 0, v___x_3600_);
v___x_3602_ = v_reuseFailAlloc_3603_;
goto v_reusejp_3601_;
}
v_reusejp_3601_:
{
return v___x_3602_;
}
}
}
else
{
lean_dec_ref(v_env_3594_);
lean_dec(v_idx_3591_);
return v___x_3595_;
}
}
case 3:
{
lean_object* v_declName_3605_; lean_object* v_args_3606_; lean_object* v___x_3607_; lean_object* v_env_3608_; lean_object* v___x_3609_; lean_object* v_numFields_3611_; lean_object* v_lower_3612_; lean_object* v_upper_3613_; lean_object* v___x_3641_; uint8_t v___x_3709_; 
v_declName_3605_ = lean_ctor_get(v_letVal_3566_, 0);
lean_inc(v_declName_3605_);
v_args_3606_ = lean_ctor_get(v_letVal_3566_, 2);
lean_inc_ref(v_args_3606_);
lean_dec_ref_known(v_letVal_3566_, 3);
v___x_3607_ = lean_st_ref_get(v_a_3572_);
v_env_3608_ = lean_ctor_get(v___x_3607_, 0);
lean_inc_ref(v_env_3608_);
lean_dec(v___x_3607_);
v___x_3609_ = lean_unsigned_to_nat(0u);
v___x_3641_ = lean_array_get_size(v_args_3606_);
v___x_3709_ = lean_nat_dec_lt(v___x_3609_, v___x_3641_);
if (v___x_3709_ == 0)
{
goto v___jp_3642_;
}
else
{
lean_object* v___x_3710_; size_t v___x_3711_; size_t v___x_3712_; lean_object* v___x_3713_; 
v___x_3710_ = lean_box(0);
v___x_3711_ = ((size_t)0ULL);
v___x_3712_ = lean_usize_of_nat(v___x_3641_);
v___x_3713_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__2(v_args_3606_, v___x_3711_, v___x_3712_, v___x_3710_, v_a_3567_, v_a_3568_, v_a_3569_, v_a_3570_, v_a_3571_, v_a_3572_);
if (lean_ptr_tag(v___x_3713_) == 0)
{
lean_dec_ref_known(v___x_3713_, 1);
goto v___jp_3642_;
}
else
{
lean_object* v_a_3714_; lean_object* v___x_3716_; uint8_t v_isShared_3717_; uint8_t v_isSharedCheck_3721_; 
lean_dec_ref(v_env_3608_);
lean_dec_ref(v_args_3606_);
lean_dec(v_declName_3605_);
v_a_3714_ = lean_ctor_get(v___x_3713_, 0);
v_isSharedCheck_3721_ = !lean_is_exclusive(v___x_3713_);
if (v_isSharedCheck_3721_ == 0)
{
v___x_3716_ = v___x_3713_;
v_isShared_3717_ = v_isSharedCheck_3721_;
goto v_resetjp_3715_;
}
else
{
lean_inc(v_a_3714_);
lean_dec(v___x_3713_);
v___x_3716_ = lean_box(0);
v_isShared_3717_ = v_isSharedCheck_3721_;
goto v_resetjp_3715_;
}
v_resetjp_3715_:
{
lean_object* v___x_3719_; 
if (v_isShared_3717_ == 0)
{
v___x_3719_ = v___x_3716_;
goto v_reusejp_3718_;
}
else
{
lean_object* v_reuseFailAlloc_3720_; 
v_reuseFailAlloc_3720_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3720_, 0, v_a_3714_);
v___x_3719_ = v_reuseFailAlloc_3720_;
goto v_reusejp_3718_;
}
v_reusejp_3718_:
{
return v___x_3719_;
}
}
}
}
v___jp_3610_:
{
lean_object* v___x_3614_; lean_object* v___x_3615_; lean_object* v___x_3616_; lean_object* v___x_3617_; uint8_t v___x_3618_; 
v___x_3614_ = l_Array_toSubarray___redArg(v_args_3606_, v_lower_3612_, v_upper_3613_);
v___x_3615_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue___closed__0));
v___x_3616_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__0___redArg(v___x_3614_, v___x_3615_);
v___x_3617_ = lean_array_get_size(v___x_3616_);
v___x_3618_ = lean_nat_dec_eq(v_numFields_3611_, v___x_3617_);
lean_dec(v_numFields_3611_);
if (v___x_3618_ == 0)
{
lean_object* v___x_3619_; lean_object* v___x_3620_; 
lean_dec_ref(v___x_3616_);
lean_dec(v_declName_3605_);
v___x_3619_ = lean_box(1);
v___x_3620_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3620_, 0, v___x_3619_);
return v___x_3620_;
}
else
{
size_t v_sz_3621_; size_t v___x_3622_; lean_object* v___x_3623_; 
v_sz_3621_ = lean_array_size(v___x_3616_);
v___x_3622_ = ((size_t)0ULL);
v___x_3623_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__1___redArg(v_sz_3621_, v___x_3622_, v___x_3616_, v_a_3567_, v_a_3568_);
if (lean_ptr_tag(v___x_3623_) == 0)
{
lean_object* v_a_3624_; lean_object* v___x_3626_; uint8_t v_isShared_3627_; uint8_t v_isSharedCheck_3632_; 
v_a_3624_ = lean_ctor_get(v___x_3623_, 0);
v_isSharedCheck_3632_ = !lean_is_exclusive(v___x_3623_);
if (v_isSharedCheck_3632_ == 0)
{
v___x_3626_ = v___x_3623_;
v_isShared_3627_ = v_isSharedCheck_3632_;
goto v_resetjp_3625_;
}
else
{
lean_inc(v_a_3624_);
lean_dec(v___x_3623_);
v___x_3626_ = lean_box(0);
v_isShared_3627_ = v_isSharedCheck_3632_;
goto v_resetjp_3625_;
}
v_resetjp_3625_:
{
lean_object* v___x_3628_; lean_object* v___x_3630_; 
v___x_3628_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3628_, 0, v_declName_3605_);
lean_ctor_set(v___x_3628_, 1, v_a_3624_);
if (v_isShared_3627_ == 0)
{
lean_ctor_set(v___x_3626_, 0, v___x_3628_);
v___x_3630_ = v___x_3626_;
goto v_reusejp_3629_;
}
else
{
lean_object* v_reuseFailAlloc_3631_; 
v_reuseFailAlloc_3631_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3631_, 0, v___x_3628_);
v___x_3630_ = v_reuseFailAlloc_3631_;
goto v_reusejp_3629_;
}
v_reusejp_3629_:
{
return v___x_3630_;
}
}
}
else
{
lean_object* v_a_3633_; lean_object* v___x_3635_; uint8_t v_isShared_3636_; uint8_t v_isSharedCheck_3640_; 
lean_dec(v_declName_3605_);
v_a_3633_ = lean_ctor_get(v___x_3623_, 0);
v_isSharedCheck_3640_ = !lean_is_exclusive(v___x_3623_);
if (v_isSharedCheck_3640_ == 0)
{
v___x_3635_ = v___x_3623_;
v_isShared_3636_ = v_isSharedCheck_3640_;
goto v_resetjp_3634_;
}
else
{
lean_inc(v_a_3633_);
lean_dec(v___x_3623_);
v___x_3635_ = lean_box(0);
v_isShared_3636_ = v_isSharedCheck_3640_;
goto v_resetjp_3634_;
}
v_resetjp_3634_:
{
lean_object* v___x_3638_; 
if (v_isShared_3636_ == 0)
{
v___x_3638_ = v___x_3635_;
goto v_reusejp_3637_;
}
else
{
lean_object* v_reuseFailAlloc_3639_; 
v_reuseFailAlloc_3639_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3639_, 0, v_a_3633_);
v___x_3638_ = v_reuseFailAlloc_3639_;
goto v_reusejp_3637_;
}
v_reusejp_3637_:
{
return v___x_3638_;
}
}
}
}
}
v___jp_3642_:
{
lean_object* v___x_3643_; 
v___x_3643_ = l_Lean_Compiler_LCNF_getPhase___redArg(v_a_3569_);
if (lean_ptr_tag(v___x_3643_) == 0)
{
lean_object* v_a_3644_; uint8_t v___x_3645_; lean_object* v___x_3646_; 
v_a_3644_ = lean_ctor_get(v___x_3643_, 0);
lean_inc(v_a_3644_);
lean_dec_ref_known(v___x_3643_, 1);
v___x_3645_ = lean_unbox(v_a_3644_);
lean_dec(v_a_3644_);
lean_inc(v_declName_3605_);
v___x_3646_ = l_Lean_Compiler_LCNF_getDeclAt_x3f(v_declName_3605_, v___x_3645_, v_a_3571_, v_a_3572_);
if (lean_ptr_tag(v___x_3646_) == 0)
{
lean_object* v_a_3647_; lean_object* v___x_3649_; uint8_t v_isShared_3650_; uint8_t v_isSharedCheck_3692_; 
v_a_3647_ = lean_ctor_get(v___x_3646_, 0);
v_isSharedCheck_3692_ = !lean_is_exclusive(v___x_3646_);
if (v_isSharedCheck_3692_ == 0)
{
v___x_3649_ = v___x_3646_;
v_isShared_3650_ = v_isSharedCheck_3692_;
goto v_resetjp_3648_;
}
else
{
lean_inc(v_a_3647_);
lean_dec(v___x_3646_);
v___x_3649_ = lean_box(0);
v_isShared_3650_ = v_isSharedCheck_3692_;
goto v_resetjp_3648_;
}
v_resetjp_3648_:
{
if (lean_obj_tag(v_a_3647_) == 1)
{
lean_object* v_val_3651_; lean_object* v___x_3652_; uint8_t v___x_3653_; 
lean_dec_ref(v_args_3606_);
v_val_3651_ = lean_ctor_get(v_a_3647_, 0);
lean_inc(v_val_3651_);
lean_dec_ref_known(v_a_3647_, 1);
v___x_3652_ = l_Lean_Compiler_LCNF_Decl_getArity___redArg(v_val_3651_);
lean_dec(v_val_3651_);
v___x_3653_ = lean_nat_dec_eq(v___x_3652_, v___x_3641_);
lean_dec(v___x_3652_);
if (v___x_3653_ == 0)
{
lean_object* v___x_3654_; lean_object* v___x_3656_; 
lean_dec_ref(v_env_3608_);
lean_dec(v_declName_3605_);
v___x_3654_ = lean_box(1);
if (v_isShared_3650_ == 0)
{
lean_ctor_set(v___x_3649_, 0, v___x_3654_);
v___x_3656_ = v___x_3649_;
goto v_reusejp_3655_;
}
else
{
lean_object* v_reuseFailAlloc_3657_; 
v_reuseFailAlloc_3657_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3657_, 0, v___x_3654_);
v___x_3656_ = v_reuseFailAlloc_3657_;
goto v_reusejp_3655_;
}
v_reusejp_3655_:
{
return v___x_3656_;
}
}
else
{
lean_object* v___x_3658_; 
lean_inc(v_declName_3605_);
v___x_3658_ = l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f(v_env_3608_, v_declName_3605_);
lean_dec_ref(v_env_3608_);
if (!lean_is_scalar(v___x_3658_))
{
lean_object* v_val_3681_; lean_object* v___x_3683_; 
lean_dec(v_declName_3605_);
v_val_3681_ = lean_ctor_get(v___x_3658_, 0);
lean_inc(v_val_3681_);
lean_dec_ref_known(v___x_3658_, 1);
if (v_isShared_3650_ == 0)
{
lean_ctor_set(v___x_3649_, 0, v_val_3681_);
v___x_3683_ = v___x_3649_;
goto v_reusejp_3682_;
}
else
{
lean_object* v_reuseFailAlloc_3684_; 
v_reuseFailAlloc_3684_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3684_, 0, v_val_3681_);
v___x_3683_ = v_reuseFailAlloc_3684_;
goto v_reusejp_3682_;
}
v_reusejp_3682_:
{
return v___x_3683_;
}
}
else
{
lean_object* v___x_3659_; 
lean_del_object(v___x_3649_);
v___x_3659_ = l_Lean_Compiler_LCNF_UnreachableBranches_findFunVal_x3f___redArg(v_declName_3605_, v_a_3567_, v_a_3568_);
lean_dec(v_declName_3605_);
if (lean_ptr_tag(v___x_3659_) == 0)
{
lean_object* v_a_3660_; lean_object* v___x_3662_; uint8_t v_isShared_3663_; uint8_t v_isSharedCheck_3672_; 
v_a_3660_ = lean_ctor_get(v___x_3659_, 0);
v_isSharedCheck_3672_ = !lean_is_exclusive(v___x_3659_);
if (v_isSharedCheck_3672_ == 0)
{
v___x_3662_ = v___x_3659_;
v_isShared_3663_ = v_isSharedCheck_3672_;
goto v_resetjp_3661_;
}
else
{
lean_inc(v_a_3660_);
lean_dec(v___x_3659_);
v___x_3662_ = lean_box(0);
v_isShared_3663_ = v_isSharedCheck_3672_;
goto v_resetjp_3661_;
}
v_resetjp_3661_:
{
if (!lean_is_scalar(v_a_3660_))
{
lean_object* v_val_3668_; lean_object* v___x_3670_; 
v_val_3668_ = lean_ctor_get(v_a_3660_, 0);
lean_inc(v_val_3668_);
lean_dec_ref_known(v_a_3660_, 1);
if (v_isShared_3663_ == 0)
{
lean_ctor_set(v___x_3662_, 0, v_val_3668_);
v___x_3670_ = v___x_3662_;
goto v_reusejp_3669_;
}
else
{
lean_object* v_reuseFailAlloc_3671_; 
v_reuseFailAlloc_3671_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3671_, 0, v_val_3668_);
v___x_3670_ = v_reuseFailAlloc_3671_;
goto v_reusejp_3669_;
}
v_reusejp_3669_:
{
return v___x_3670_;
}
}
else
{
lean_object* v___x_3664_; lean_object* v___x_3666_; 
v___x_3664_ = lean_box(1);
if (v_isShared_3663_ == 0)
{
lean_ctor_set(v___x_3662_, 0, v___x_3664_);
v___x_3666_ = v___x_3662_;
goto v_reusejp_3665_;
}
else
{
lean_object* v_reuseFailAlloc_3667_; 
v_reuseFailAlloc_3667_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3667_, 0, v___x_3664_);
v___x_3666_ = v_reuseFailAlloc_3667_;
goto v_reusejp_3665_;
}
v_reusejp_3665_:
{
return v___x_3666_;
}
}
}
}
else
{
lean_object* v_a_3673_; lean_object* v___x_3675_; uint8_t v_isShared_3676_; uint8_t v_isSharedCheck_3680_; 
v_a_3673_ = lean_ctor_get(v___x_3659_, 0);
v_isSharedCheck_3680_ = !lean_is_exclusive(v___x_3659_);
if (v_isSharedCheck_3680_ == 0)
{
v___x_3675_ = v___x_3659_;
v_isShared_3676_ = v_isSharedCheck_3680_;
goto v_resetjp_3674_;
}
else
{
lean_inc(v_a_3673_);
lean_dec(v___x_3659_);
v___x_3675_ = lean_box(0);
v_isShared_3676_ = v_isSharedCheck_3680_;
goto v_resetjp_3674_;
}
v_resetjp_3674_:
{
lean_object* v___x_3678_; 
if (v_isShared_3676_ == 0)
{
v___x_3678_ = v___x_3675_;
goto v_reusejp_3677_;
}
else
{
lean_object* v_reuseFailAlloc_3679_; 
v_reuseFailAlloc_3679_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3679_, 0, v_a_3673_);
v___x_3678_ = v_reuseFailAlloc_3679_;
goto v_reusejp_3677_;
}
v_reusejp_3677_:
{
return v___x_3678_;
}
}
}
}
}
}
else
{
uint8_t v___x_3685_; lean_object* v___x_3686_; 
lean_del_object(v___x_3649_);
lean_dec(v_a_3647_);
v___x_3685_ = 0;
v___x_3686_ = l_Lean_Environment_find_x3f(v_env_3608_, v_declName_3605_, v___x_3685_);
lean_dec_ref(v_env_3608_);
if (lean_obj_tag(v___x_3686_) == 1)
{
lean_object* v_val_3687_; 
v_val_3687_ = lean_ctor_get(v___x_3686_, 0);
lean_inc(v_val_3687_);
lean_dec_ref_known(v___x_3686_, 1);
if (lean_obj_tag(v_val_3687_) == 6)
{
lean_object* v_val_3688_; lean_object* v_numParams_3689_; lean_object* v_numFields_3690_; uint8_t v___x_3691_; 
v_val_3688_ = lean_ctor_get(v_val_3687_, 0);
lean_inc_ref(v_val_3688_);
lean_dec_ref_known(v_val_3687_, 1);
v_numParams_3689_ = lean_ctor_get(v_val_3688_, 3);
lean_inc(v_numParams_3689_);
v_numFields_3690_ = lean_ctor_get(v_val_3688_, 4);
lean_inc(v_numFields_3690_);
lean_dec_ref(v_val_3688_);
v___x_3691_ = lean_nat_dec_le(v_numParams_3689_, v___x_3609_);
if (v___x_3691_ == 0)
{
v_numFields_3611_ = v_numFields_3690_;
v_lower_3612_ = v_numParams_3689_;
v_upper_3613_ = v___x_3641_;
goto v___jp_3610_;
}
else
{
lean_dec(v_numParams_3689_);
v_numFields_3611_ = v_numFields_3690_;
v_lower_3612_ = v___x_3609_;
v_upper_3613_ = v___x_3641_;
goto v___jp_3610_;
}
}
else
{
lean_dec(v_val_3687_);
lean_dec_ref(v_args_3606_);
lean_dec(v_declName_3605_);
goto v___jp_3574_;
}
}
else
{
lean_dec(v___x_3686_);
lean_dec_ref(v_args_3606_);
lean_dec(v_declName_3605_);
goto v___jp_3574_;
}
}
}
}
else
{
lean_object* v_a_3693_; lean_object* v___x_3695_; uint8_t v_isShared_3696_; uint8_t v_isSharedCheck_3700_; 
lean_dec_ref(v_env_3608_);
lean_dec_ref(v_args_3606_);
lean_dec(v_declName_3605_);
v_a_3693_ = lean_ctor_get(v___x_3646_, 0);
v_isSharedCheck_3700_ = !lean_is_exclusive(v___x_3646_);
if (v_isSharedCheck_3700_ == 0)
{
v___x_3695_ = v___x_3646_;
v_isShared_3696_ = v_isSharedCheck_3700_;
goto v_resetjp_3694_;
}
else
{
lean_inc(v_a_3693_);
lean_dec(v___x_3646_);
v___x_3695_ = lean_box(0);
v_isShared_3696_ = v_isSharedCheck_3700_;
goto v_resetjp_3694_;
}
v_resetjp_3694_:
{
lean_object* v___x_3698_; 
if (v_isShared_3696_ == 0)
{
v___x_3698_ = v___x_3695_;
goto v_reusejp_3697_;
}
else
{
lean_object* v_reuseFailAlloc_3699_; 
v_reuseFailAlloc_3699_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3699_, 0, v_a_3693_);
v___x_3698_ = v_reuseFailAlloc_3699_;
goto v_reusejp_3697_;
}
v_reusejp_3697_:
{
return v___x_3698_;
}
}
}
}
else
{
lean_object* v_a_3701_; lean_object* v___x_3703_; uint8_t v_isShared_3704_; uint8_t v_isSharedCheck_3708_; 
lean_dec_ref(v_env_3608_);
lean_dec_ref(v_args_3606_);
lean_dec(v_declName_3605_);
v_a_3701_ = lean_ctor_get(v___x_3643_, 0);
v_isSharedCheck_3708_ = !lean_is_exclusive(v___x_3643_);
if (v_isSharedCheck_3708_ == 0)
{
v___x_3703_ = v___x_3643_;
v_isShared_3704_ = v_isSharedCheck_3708_;
goto v_resetjp_3702_;
}
else
{
lean_inc(v_a_3701_);
lean_dec(v___x_3643_);
v___x_3703_ = lean_box(0);
v_isShared_3704_ = v_isSharedCheck_3708_;
goto v_resetjp_3702_;
}
v_resetjp_3702_:
{
lean_object* v___x_3706_; 
if (v_isShared_3704_ == 0)
{
v___x_3706_ = v___x_3703_;
goto v_reusejp_3705_;
}
else
{
lean_object* v_reuseFailAlloc_3707_; 
v_reuseFailAlloc_3707_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3707_, 0, v_a_3701_);
v___x_3706_ = v_reuseFailAlloc_3707_;
goto v_reusejp_3705_;
}
v_reusejp_3705_:
{
return v___x_3706_;
}
}
}
}
}
case 4:
{
lean_object* v_args_3722_; lean_object* v___x_3723_; lean_object* v___x_3724_; uint8_t v___x_3725_; 
v_args_3722_ = lean_ctor_get(v_letVal_3566_, 1);
lean_inc_ref(v_args_3722_);
lean_dec_ref_known(v_letVal_3566_, 2);
v___x_3723_ = lean_unsigned_to_nat(0u);
v___x_3724_ = lean_array_get_size(v_args_3722_);
v___x_3725_ = lean_nat_dec_lt(v___x_3723_, v___x_3724_);
if (v___x_3725_ == 0)
{
lean_dec_ref(v_args_3722_);
goto v___jp_3577_;
}
else
{
lean_object* v___x_3726_; size_t v___x_3727_; size_t v___x_3728_; lean_object* v___x_3729_; 
v___x_3726_ = lean_box(0);
v___x_3727_ = ((size_t)0ULL);
v___x_3728_ = lean_usize_of_nat(v___x_3724_);
v___x_3729_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__2(v_args_3722_, v___x_3727_, v___x_3728_, v___x_3726_, v_a_3567_, v_a_3568_, v_a_3569_, v_a_3570_, v_a_3571_, v_a_3572_);
lean_dec_ref(v_args_3722_);
if (lean_ptr_tag(v___x_3729_) == 0)
{
lean_dec_ref_known(v___x_3729_, 1);
goto v___jp_3577_;
}
else
{
lean_object* v_a_3730_; lean_object* v___x_3732_; uint8_t v_isShared_3733_; uint8_t v_isSharedCheck_3737_; 
v_a_3730_ = lean_ctor_get(v___x_3729_, 0);
v_isSharedCheck_3737_ = !lean_is_exclusive(v___x_3729_);
if (v_isSharedCheck_3737_ == 0)
{
v___x_3732_ = v___x_3729_;
v_isShared_3733_ = v_isSharedCheck_3737_;
goto v_resetjp_3731_;
}
else
{
lean_inc(v_a_3730_);
lean_dec(v___x_3729_);
v___x_3732_ = lean_box(0);
v_isShared_3733_ = v_isSharedCheck_3737_;
goto v_resetjp_3731_;
}
v_resetjp_3731_:
{
lean_object* v___x_3735_; 
if (v_isShared_3733_ == 0)
{
v___x_3735_ = v___x_3732_;
goto v_reusejp_3734_;
}
else
{
lean_object* v_reuseFailAlloc_3736_; 
v_reuseFailAlloc_3736_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3736_, 0, v_a_3730_);
v___x_3735_ = v_reuseFailAlloc_3736_;
goto v_reusejp_3734_;
}
v_reusejp_3734_:
{
return v___x_3735_;
}
}
}
}
}
default: LEAN_UNREACHABLE();
}
v___jp_3574_:
{
lean_object* v___x_3575_; lean_object* v___x_3576_; 
v___x_3575_ = lean_box(1);
v___x_3576_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3576_, 0, v___x_3575_);
return v___x_3576_;
}
v___jp_3577_:
{
lean_object* v___x_3578_; lean_object* v___x_3579_; 
v___x_3578_ = lean_box(1);
v___x_3579_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3579_, 0, v___x_3578_);
return v___x_3579_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpFunCall(lean_object* v_funDecl_3738_, lean_object* v_args_3739_, lean_object* v_a_3740_, lean_object* v_a_3741_, lean_object* v_a_3742_, lean_object* v_a_3743_, lean_object* v_a_3744_, lean_object* v_a_3745_){
_start:
{
lean_object* v_params_3747_; lean_object* v_value_3748_; lean_object* v___x_3749_; 
v_params_3747_ = lean_ctor_get(v_funDecl_3738_, 2);
lean_inc_ref(v_params_3747_);
v_value_3748_ = lean_ctor_get(v_funDecl_3738_, 4);
lean_inc_ref(v_value_3748_);
lean_dec_ref(v_funDecl_3738_);
v___x_3749_ = l_Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment(v_params_3747_, v_args_3739_, v_a_3740_, v_a_3741_, v_a_3742_, v_a_3743_, v_a_3744_, v_a_3745_);
if (lean_ptr_tag(v___x_3749_) == 0)
{
lean_object* v_a_3750_; lean_object* v___x_3752_; uint8_t v_isShared_3753_; uint8_t v_isSharedCheck_3761_; 
v_a_3750_ = lean_ctor_get(v___x_3749_, 0);
v_isSharedCheck_3761_ = !lean_is_exclusive(v___x_3749_);
if (v_isSharedCheck_3761_ == 0)
{
v___x_3752_ = v___x_3749_;
v_isShared_3753_ = v_isSharedCheck_3761_;
goto v_resetjp_3751_;
}
else
{
lean_inc(v_a_3750_);
lean_dec(v___x_3749_);
v___x_3752_ = lean_box(0);
v_isShared_3753_ = v_isSharedCheck_3761_;
goto v_resetjp_3751_;
}
v_resetjp_3751_:
{
uint8_t v___x_3754_; 
v___x_3754_ = lean_unbox(v_a_3750_);
lean_dec(v_a_3750_);
if (v___x_3754_ == 0)
{
lean_object* v___x_3755_; lean_object* v___x_3757_; 
lean_dec_ref(v_value_3748_);
v___x_3755_ = lean_box(0);
if (v_isShared_3753_ == 0)
{
lean_ctor_set(v___x_3752_, 0, v___x_3755_);
v___x_3757_ = v___x_3752_;
goto v_reusejp_3756_;
}
else
{
lean_object* v_reuseFailAlloc_3758_; 
v_reuseFailAlloc_3758_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3758_, 0, v___x_3755_);
v___x_3757_ = v_reuseFailAlloc_3758_;
goto v_reusejp_3756_;
}
v_reusejp_3756_:
{
return v___x_3757_;
}
}
else
{
lean_object* v___x_3759_; 
lean_del_object(v___x_3752_);
lean_inc_ref(v_value_3748_);
v___x_3759_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams(v_value_3748_, v_a_3740_, v_a_3741_, v_a_3742_, v_a_3743_, v_a_3744_, v_a_3745_);
if (lean_ptr_tag(v___x_3759_) == 0)
{
lean_object* v___x_3760_; 
lean_dec_ref_known(v___x_3759_, 1);
v___x_3760_ = l_Lean_Compiler_LCNF_UnreachableBranches_interpCode(v_value_3748_, v_a_3740_, v_a_3741_, v_a_3742_, v_a_3743_, v_a_3744_, v_a_3745_);
return v___x_3760_;
}
else
{
lean_dec_ref(v_value_3748_);
return v___x_3759_;
}
}
}
}
else
{
lean_object* v_a_3762_; lean_object* v___x_3764_; uint8_t v_isShared_3765_; uint8_t v_isSharedCheck_3769_; 
lean_dec_ref(v_value_3748_);
v_a_3762_ = lean_ctor_get(v___x_3749_, 0);
v_isSharedCheck_3769_ = !lean_is_exclusive(v___x_3749_);
if (v_isSharedCheck_3769_ == 0)
{
v___x_3764_ = v___x_3749_;
v_isShared_3765_ = v_isSharedCheck_3769_;
goto v_resetjp_3763_;
}
else
{
lean_inc(v_a_3762_);
lean_dec(v___x_3749_);
v___x_3764_ = lean_box(0);
v_isShared_3765_ = v_isSharedCheck_3769_;
goto v_resetjp_3763_;
}
v_resetjp_3763_:
{
lean_object* v___x_3767_; 
if (v_isShared_3765_ == 0)
{
v___x_3767_ = v___x_3764_;
goto v_reusejp_3766_;
}
else
{
lean_object* v_reuseFailAlloc_3768_; 
v_reuseFailAlloc_3768_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3768_, 0, v_a_3762_);
v___x_3767_ = v_reuseFailAlloc_3768_;
goto v_reusejp_3766_;
}
v_reusejp_3766_:
{
return v___x_3767_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__8(lean_object* v_a_3770_, lean_object* v_as_3771_, size_t v_sz_3772_, size_t v_i_3773_, lean_object* v_b_3774_, lean_object* v___y_3775_, lean_object* v___y_3776_, lean_object* v___y_3777_, lean_object* v___y_3778_, lean_object* v___y_3779_, lean_object* v___y_3780_){
_start:
{
lean_object* v_a_3783_; uint8_t v___x_3787_; 
v___x_3787_ = lean_usize_dec_lt(v_i_3773_, v_sz_3772_);
if (v___x_3787_ == 0)
{
lean_object* v___x_3788_; 
v___x_3788_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3788_, 0, v_b_3774_);
return v___x_3788_;
}
else
{
lean_object* v___x_3789_; lean_object* v_a_3790_; 
v___x_3789_ = lean_box(0);
v_a_3790_ = lean_array_uget_borrowed(v_as_3771_, v_i_3773_);
if (lean_obj_tag(v_a_3790_) == 0)
{
lean_object* v_ctorName_3791_; lean_object* v_params_3792_; lean_object* v_code_3793_; lean_object* v___y_3795_; lean_object* v___y_3796_; lean_object* v___y_3797_; lean_object* v___y_3798_; lean_object* v___y_3799_; lean_object* v___y_3800_; lean_object* v___x_3802_; 
v_ctorName_3791_ = lean_ctor_get(v_a_3790_, 0);
v_params_3792_ = lean_ctor_get(v_a_3790_, 1);
v_code_3793_ = lean_ctor_get(v_a_3790_, 2);
v___x_3802_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_getCtorArgs(v_a_3770_, v_ctorName_3791_);
if (lean_obj_tag(v___x_3802_) == 1)
{
lean_object* v_val_3803_; lean_object* v___x_3804_; lean_object* v___x_3805_; lean_object* v___x_3806_; uint8_t v___x_3807_; 
v_val_3803_ = lean_ctor_get(v___x_3802_, 0);
lean_inc(v_val_3803_);
lean_dec_ref_known(v___x_3802_, 1);
v___x_3804_ = l_Array_zip___redArg(v_params_3792_, v_val_3803_);
lean_dec(v_val_3803_);
v___x_3805_ = lean_unsigned_to_nat(0u);
v___x_3806_ = lean_array_get_size(v___x_3804_);
v___x_3807_ = lean_nat_dec_lt(v___x_3805_, v___x_3806_);
if (v___x_3807_ == 0)
{
lean_dec_ref(v___x_3804_);
v___y_3795_ = v___y_3775_;
v___y_3796_ = v___y_3776_;
v___y_3797_ = v___y_3777_;
v___y_3798_ = v___y_3778_;
v___y_3799_ = v___y_3779_;
v___y_3800_ = v___y_3780_;
goto v___jp_3794_;
}
else
{
size_t v___x_3808_; size_t v___x_3809_; lean_object* v___x_3810_; 
v___x_3808_ = ((size_t)0ULL);
v___x_3809_ = lean_usize_of_nat(v___x_3806_);
v___x_3810_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__6___redArg(v___x_3804_, v___x_3808_, v___x_3809_, v___x_3789_, v___y_3775_, v___y_3776_, v___y_3780_);
lean_dec_ref(v___x_3804_);
if (lean_ptr_tag(v___x_3810_) == 0)
{
lean_dec_ref_known(v___x_3810_, 1);
v___y_3795_ = v___y_3775_;
v___y_3796_ = v___y_3776_;
v___y_3797_ = v___y_3777_;
v___y_3798_ = v___y_3778_;
v___y_3799_ = v___y_3779_;
v___y_3800_ = v___y_3780_;
goto v___jp_3794_;
}
else
{
return v___x_3810_;
}
}
}
else
{
lean_object* v___x_3811_; lean_object* v___x_3812_; uint8_t v___x_3813_; 
lean_dec(v___x_3802_);
v___x_3811_ = lean_unsigned_to_nat(0u);
v___x_3812_ = lean_array_get_size(v_params_3792_);
v___x_3813_ = lean_nat_dec_lt(v___x_3811_, v___x_3812_);
if (v___x_3813_ == 0)
{
v___y_3795_ = v___y_3775_;
v___y_3796_ = v___y_3776_;
v___y_3797_ = v___y_3777_;
v___y_3798_ = v___y_3778_;
v___y_3799_ = v___y_3779_;
v___y_3800_ = v___y_3780_;
goto v___jp_3794_;
}
else
{
size_t v___x_3814_; size_t v___x_3815_; lean_object* v___x_3816_; 
v___x_3814_ = ((size_t)0ULL);
v___x_3815_ = lean_usize_of_nat(v___x_3812_);
v___x_3816_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__7___redArg(v_params_3792_, v___x_3814_, v___x_3815_, v___x_3789_, v___y_3775_, v___y_3776_, v___y_3780_);
if (lean_ptr_tag(v___x_3816_) == 0)
{
lean_dec_ref_known(v___x_3816_, 1);
v___y_3795_ = v___y_3775_;
v___y_3796_ = v___y_3776_;
v___y_3797_ = v___y_3777_;
v___y_3798_ = v___y_3778_;
v___y_3799_ = v___y_3779_;
v___y_3800_ = v___y_3780_;
goto v___jp_3794_;
}
else
{
return v___x_3816_;
}
}
}
v___jp_3794_:
{
lean_object* v___x_3801_; 
lean_inc_ref(v_code_3793_);
v___x_3801_ = l_Lean_Compiler_LCNF_UnreachableBranches_interpCode(v_code_3793_, v___y_3795_, v___y_3796_, v___y_3797_, v___y_3798_, v___y_3799_, v___y_3800_);
if (lean_ptr_tag(v___x_3801_) == 0)
{
lean_dec_ref_known(v___x_3801_, 1);
v_a_3783_ = v___x_3789_;
goto v___jp_3782_;
}
else
{
return v___x_3801_;
}
}
}
else
{
lean_object* v_code_3817_; lean_object* v___x_3818_; 
v_code_3817_ = lean_ctor_get(v_a_3790_, 0);
lean_inc_ref(v_code_3817_);
v___x_3818_ = l_Lean_Compiler_LCNF_UnreachableBranches_interpCode(v_code_3817_, v___y_3775_, v___y_3776_, v___y_3777_, v___y_3778_, v___y_3779_, v___y_3780_);
if (lean_ptr_tag(v___x_3818_) == 0)
{
lean_dec_ref_known(v___x_3818_, 1);
v_a_3783_ = v___x_3789_;
goto v___jp_3782_;
}
else
{
return v___x_3818_;
}
}
}
v___jp_3782_:
{
size_t v___x_3784_; size_t v___x_3785_; 
v___x_3784_ = ((size_t)1ULL);
v___x_3785_ = lean_usize_add(v_i_3773_, v___x_3784_);
v_i_3773_ = v___x_3785_;
v_b_3774_ = v_a_3783_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_interpCode(lean_object* v_x_3819_, lean_object* v_a_3820_, lean_object* v_a_3821_, lean_object* v_a_3822_, lean_object* v_a_3823_, lean_object* v_a_3824_, lean_object* v_a_3825_){
_start:
{
lean_object* v_decl_3828_; lean_object* v_k_3829_; lean_object* v___y_3830_; lean_object* v___y_3831_; lean_object* v___y_3832_; lean_object* v___y_3833_; lean_object* v___y_3834_; lean_object* v___y_3835_; 
switch(lean_ptr_tag(v_x_3819_))
{
case 0:
{
lean_object* v_decl_3839_; lean_object* v_k_3840_; lean_object* v_fvarId_3841_; lean_object* v_value_3842_; lean_object* v___x_3843_; 
v_decl_3839_ = lean_ctor_get(v_x_3819_, 0);
lean_inc_ref(v_decl_3839_);
v_k_3840_ = lean_ctor_get(v_x_3819_, 1);
lean_inc_ref(v_k_3840_);
lean_dec_ref_known(v_x_3819_, 2);
v_fvarId_3841_ = lean_ctor_get(v_decl_3839_, 0);
lean_inc(v_fvarId_3841_);
v_value_3842_ = lean_ctor_get(v_decl_3839_, 3);
lean_inc_n(v_value_3842_, 2);
lean_dec_ref(v_decl_3839_);
v___x_3843_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue(v_value_3842_, v_a_3820_, v_a_3821_, v_a_3822_, v_a_3823_, v_a_3824_, v_a_3825_);
if (lean_ptr_tag(v___x_3843_) == 0)
{
lean_object* v_a_3844_; lean_object* v___x_3845_; 
v_a_3844_ = lean_ctor_get(v___x_3843_, 0);
lean_inc(v_a_3844_);
lean_dec_ref_known(v___x_3843_, 1);
v___x_3845_ = l_Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment___redArg(v_fvarId_3841_, v_a_3844_, v_a_3820_, v_a_3821_, v_a_3825_);
if (lean_ptr_tag(v___x_3845_) == 0)
{
lean_dec_ref_known(v___x_3845_, 1);
if (lean_obj_tag(v_value_3842_) == 4)
{
lean_object* v_fvarId_3846_; lean_object* v_args_3847_; uint8_t v___x_3848_; lean_object* v___x_3849_; 
v_fvarId_3846_ = lean_ctor_get(v_value_3842_, 0);
lean_inc(v_fvarId_3846_);
v_args_3847_ = lean_ctor_get(v_value_3842_, 1);
lean_inc_ref(v_args_3847_);
lean_dec_ref_known(v_value_3842_, 2);
v___x_3848_ = 0;
v___x_3849_ = l_Lean_Compiler_LCNF_findFunDecl_x3f___redArg(v___x_3848_, v_fvarId_3846_, v_a_3823_);
lean_dec(v_fvarId_3846_);
if (lean_ptr_tag(v___x_3849_) == 0)
{
lean_object* v_a_3850_; 
v_a_3850_ = lean_ctor_get(v___x_3849_, 0);
lean_inc(v_a_3850_);
lean_dec_ref_known(v___x_3849_, 1);
if (lean_obj_tag(v_a_3850_) == 1)
{
lean_object* v_val_3851_; lean_object* v___x_3852_; 
v_val_3851_ = lean_ctor_get(v_a_3850_, 0);
lean_inc(v_val_3851_);
lean_dec_ref_known(v_a_3850_, 1);
v___x_3852_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpFunCall(v_val_3851_, v_args_3847_, v_a_3820_, v_a_3821_, v_a_3822_, v_a_3823_, v_a_3824_, v_a_3825_);
if (lean_ptr_tag(v___x_3852_) == 0)
{
lean_dec_ref_known(v___x_3852_, 1);
v_x_3819_ = v_k_3840_;
goto _start;
}
else
{
lean_dec_ref(v_k_3840_);
return v___x_3852_;
}
}
else
{
lean_dec(v_a_3850_);
lean_dec_ref(v_args_3847_);
v_x_3819_ = v_k_3840_;
goto _start;
}
}
else
{
lean_object* v_a_3855_; lean_object* v___x_3857_; uint8_t v_isShared_3858_; uint8_t v_isSharedCheck_3862_; 
lean_dec_ref(v_args_3847_);
lean_dec_ref(v_k_3840_);
v_a_3855_ = lean_ctor_get(v___x_3849_, 0);
v_isSharedCheck_3862_ = !lean_is_exclusive(v___x_3849_);
if (v_isSharedCheck_3862_ == 0)
{
v___x_3857_ = v___x_3849_;
v_isShared_3858_ = v_isSharedCheck_3862_;
goto v_resetjp_3856_;
}
else
{
lean_inc(v_a_3855_);
lean_dec(v___x_3849_);
v___x_3857_ = lean_box(0);
v_isShared_3858_ = v_isSharedCheck_3862_;
goto v_resetjp_3856_;
}
v_resetjp_3856_:
{
lean_object* v___x_3860_; 
if (v_isShared_3858_ == 0)
{
v___x_3860_ = v___x_3857_;
goto v_reusejp_3859_;
}
else
{
lean_object* v_reuseFailAlloc_3861_; 
v_reuseFailAlloc_3861_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3861_, 0, v_a_3855_);
v___x_3860_ = v_reuseFailAlloc_3861_;
goto v_reusejp_3859_;
}
v_reusejp_3859_:
{
return v___x_3860_;
}
}
}
}
else
{
lean_dec(v_value_3842_);
v_x_3819_ = v_k_3840_;
goto _start;
}
}
else
{
lean_dec(v_value_3842_);
lean_dec_ref(v_k_3840_);
return v___x_3845_;
}
}
else
{
lean_object* v_a_3864_; lean_object* v___x_3866_; uint8_t v_isShared_3867_; uint8_t v_isSharedCheck_3871_; 
lean_dec(v_value_3842_);
lean_dec(v_fvarId_3841_);
lean_dec_ref(v_k_3840_);
v_a_3864_ = lean_ctor_get(v___x_3843_, 0);
v_isSharedCheck_3871_ = !lean_is_exclusive(v___x_3843_);
if (v_isSharedCheck_3871_ == 0)
{
v___x_3866_ = v___x_3843_;
v_isShared_3867_ = v_isSharedCheck_3871_;
goto v_resetjp_3865_;
}
else
{
lean_inc(v_a_3864_);
lean_dec(v___x_3843_);
v___x_3866_ = lean_box(0);
v_isShared_3867_ = v_isSharedCheck_3871_;
goto v_resetjp_3865_;
}
v_resetjp_3865_:
{
lean_object* v___x_3869_; 
if (v_isShared_3867_ == 0)
{
v___x_3869_ = v___x_3866_;
goto v_reusejp_3868_;
}
else
{
lean_object* v_reuseFailAlloc_3870_; 
v_reuseFailAlloc_3870_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3870_, 0, v_a_3864_);
v___x_3869_ = v_reuseFailAlloc_3870_;
goto v_reusejp_3868_;
}
v_reusejp_3868_:
{
return v___x_3869_;
}
}
}
}
case 3:
{
lean_object* v_fvarId_3872_; lean_object* v_args_3873_; uint8_t v___x_3874_; lean_object* v___x_3875_; 
v_fvarId_3872_ = lean_ctor_get(v_x_3819_, 0);
lean_inc(v_fvarId_3872_);
v_args_3873_ = lean_ctor_get(v_x_3819_, 1);
lean_inc_ref(v_args_3873_);
lean_dec_ref_known(v_x_3819_, 2);
v___x_3874_ = 0;
v___x_3875_ = l_Lean_Compiler_LCNF_getFunDecl(v___x_3874_, v_fvarId_3872_, v_a_3822_, v_a_3823_, v_a_3824_, v_a_3825_);
if (lean_ptr_tag(v___x_3875_) == 0)
{
lean_object* v_a_3876_; lean_object* v___x_3877_; lean_object* v___x_3878_; uint8_t v___x_3879_; 
v_a_3876_ = lean_ctor_get(v___x_3875_, 0);
lean_inc(v_a_3876_);
lean_dec_ref_known(v___x_3875_, 1);
v___x_3877_ = lean_unsigned_to_nat(0u);
v___x_3878_ = lean_array_get_size(v_args_3873_);
v___x_3879_ = lean_nat_dec_lt(v___x_3877_, v___x_3878_);
if (v___x_3879_ == 0)
{
lean_object* v___x_3880_; 
v___x_3880_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpFunCall(v_a_3876_, v_args_3873_, v_a_3820_, v_a_3821_, v_a_3822_, v_a_3823_, v_a_3824_, v_a_3825_);
return v___x_3880_;
}
else
{
lean_object* v___x_3881_; size_t v___x_3882_; size_t v___x_3883_; lean_object* v___x_3884_; 
v___x_3881_ = lean_box(0);
v___x_3882_ = ((size_t)0ULL);
v___x_3883_ = lean_usize_of_nat(v___x_3878_);
v___x_3884_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__2(v_args_3873_, v___x_3882_, v___x_3883_, v___x_3881_, v_a_3820_, v_a_3821_, v_a_3822_, v_a_3823_, v_a_3824_, v_a_3825_);
if (lean_ptr_tag(v___x_3884_) == 0)
{
lean_object* v___x_3885_; 
lean_dec_ref_known(v___x_3884_, 1);
v___x_3885_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpFunCall(v_a_3876_, v_args_3873_, v_a_3820_, v_a_3821_, v_a_3822_, v_a_3823_, v_a_3824_, v_a_3825_);
return v___x_3885_;
}
else
{
lean_dec(v_a_3876_);
lean_dec_ref(v_args_3873_);
return v___x_3884_;
}
}
}
else
{
lean_object* v_a_3886_; lean_object* v___x_3888_; uint8_t v_isShared_3889_; uint8_t v_isSharedCheck_3893_; 
lean_dec_ref(v_args_3873_);
v_a_3886_ = lean_ctor_get(v___x_3875_, 0);
v_isSharedCheck_3893_ = !lean_is_exclusive(v___x_3875_);
if (v_isSharedCheck_3893_ == 0)
{
v___x_3888_ = v___x_3875_;
v_isShared_3889_ = v_isSharedCheck_3893_;
goto v_resetjp_3887_;
}
else
{
lean_inc(v_a_3886_);
lean_dec(v___x_3875_);
v___x_3888_ = lean_box(0);
v_isShared_3889_ = v_isSharedCheck_3893_;
goto v_resetjp_3887_;
}
v_resetjp_3887_:
{
lean_object* v___x_3891_; 
if (v_isShared_3889_ == 0)
{
v___x_3891_ = v___x_3888_;
goto v_reusejp_3890_;
}
else
{
lean_object* v_reuseFailAlloc_3892_; 
v_reuseFailAlloc_3892_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3892_, 0, v_a_3886_);
v___x_3891_ = v_reuseFailAlloc_3892_;
goto v_reusejp_3890_;
}
v_reusejp_3890_:
{
return v___x_3891_;
}
}
}
}
case 4:
{
lean_object* v_cases_3894_; lean_object* v_discr_3895_; lean_object* v_alts_3896_; lean_object* v___x_3897_; 
v_cases_3894_ = lean_ctor_get(v_x_3819_, 0);
lean_inc_ref(v_cases_3894_);
lean_dec_ref_known(v_x_3819_, 1);
v_discr_3895_ = lean_ctor_get(v_cases_3894_, 2);
lean_inc(v_discr_3895_);
v_alts_3896_ = lean_ctor_get(v_cases_3894_, 3);
lean_inc_ref(v_alts_3896_);
lean_dec_ref(v_cases_3894_);
v___x_3897_ = l_Lean_Compiler_LCNF_UnreachableBranches_findVarValue___redArg(v_discr_3895_, v_a_3820_, v_a_3821_);
lean_dec(v_discr_3895_);
if (lean_ptr_tag(v___x_3897_) == 0)
{
lean_object* v_a_3898_; lean_object* v___x_3899_; size_t v_sz_3900_; size_t v___x_3901_; lean_object* v___x_3902_; 
v_a_3898_ = lean_ctor_get(v___x_3897_, 0);
lean_inc(v_a_3898_);
lean_dec_ref_known(v___x_3897_, 1);
v___x_3899_ = lean_box(0);
v_sz_3900_ = lean_array_size(v_alts_3896_);
v___x_3901_ = ((size_t)0ULL);
v___x_3902_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__8(v_a_3898_, v_alts_3896_, v_sz_3900_, v___x_3901_, v___x_3899_, v_a_3820_, v_a_3821_, v_a_3822_, v_a_3823_, v_a_3824_, v_a_3825_);
lean_dec_ref(v_alts_3896_);
lean_dec(v_a_3898_);
if (lean_ptr_tag(v___x_3902_) == 0)
{
lean_object* v___x_3904_; uint8_t v_isShared_3905_; uint8_t v_isSharedCheck_3909_; 
v_isSharedCheck_3909_ = !lean_is_exclusive(v___x_3902_);
if (v_isSharedCheck_3909_ == 0)
{
lean_object* v_unused_3910_; 
v_unused_3910_ = lean_ctor_get(v___x_3902_, 0);
lean_dec(v_unused_3910_);
v___x_3904_ = v___x_3902_;
v_isShared_3905_ = v_isSharedCheck_3909_;
goto v_resetjp_3903_;
}
else
{
lean_dec(v___x_3902_);
v___x_3904_ = lean_box(0);
v_isShared_3905_ = v_isSharedCheck_3909_;
goto v_resetjp_3903_;
}
v_resetjp_3903_:
{
lean_object* v___x_3907_; 
if (v_isShared_3905_ == 0)
{
lean_ctor_set(v___x_3904_, 0, v___x_3899_);
v___x_3907_ = v___x_3904_;
goto v_reusejp_3906_;
}
else
{
lean_object* v_reuseFailAlloc_3908_; 
v_reuseFailAlloc_3908_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3908_, 0, v___x_3899_);
v___x_3907_ = v_reuseFailAlloc_3908_;
goto v_reusejp_3906_;
}
v_reusejp_3906_:
{
return v___x_3907_;
}
}
}
else
{
return v___x_3902_;
}
}
else
{
lean_object* v_a_3911_; lean_object* v___x_3913_; uint8_t v_isShared_3914_; uint8_t v_isSharedCheck_3918_; 
lean_dec_ref(v_alts_3896_);
v_a_3911_ = lean_ctor_get(v___x_3897_, 0);
v_isSharedCheck_3918_ = !lean_is_exclusive(v___x_3897_);
if (v_isSharedCheck_3918_ == 0)
{
v___x_3913_ = v___x_3897_;
v_isShared_3914_ = v_isSharedCheck_3918_;
goto v_resetjp_3912_;
}
else
{
lean_inc(v_a_3911_);
lean_dec(v___x_3897_);
v___x_3913_ = lean_box(0);
v_isShared_3914_ = v_isSharedCheck_3918_;
goto v_resetjp_3912_;
}
v_resetjp_3912_:
{
lean_object* v___x_3916_; 
if (v_isShared_3914_ == 0)
{
v___x_3916_ = v___x_3913_;
goto v_reusejp_3915_;
}
else
{
lean_object* v_reuseFailAlloc_3917_; 
v_reuseFailAlloc_3917_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3917_, 0, v_a_3911_);
v___x_3916_ = v_reuseFailAlloc_3917_;
goto v_reusejp_3915_;
}
v_reusejp_3915_:
{
return v___x_3916_;
}
}
}
}
case 5:
{
lean_object* v_fvarId_3919_; lean_object* v___x_3920_; 
v_fvarId_3919_ = lean_ctor_get(v_x_3819_, 0);
lean_inc(v_fvarId_3919_);
lean_dec_ref_known(v_x_3819_, 1);
v___x_3920_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_handleFunVar(v_fvarId_3919_, v_a_3820_, v_a_3821_, v_a_3822_, v_a_3823_, v_a_3824_, v_a_3825_);
if (lean_ptr_tag(v___x_3920_) == 0)
{
lean_object* v___x_3921_; 
lean_dec_ref_known(v___x_3920_, 1);
v___x_3921_ = l_Lean_Compiler_LCNF_UnreachableBranches_findVarValue___redArg(v_fvarId_3919_, v_a_3820_, v_a_3821_);
lean_dec(v_fvarId_3919_);
if (lean_ptr_tag(v___x_3921_) == 0)
{
lean_object* v_a_3922_; lean_object* v___x_3923_; 
v_a_3922_ = lean_ctor_get(v___x_3921_, 0);
lean_inc(v_a_3922_);
lean_dec_ref_known(v___x_3921_, 1);
v___x_3923_ = l_Lean_Compiler_LCNF_UnreachableBranches_updateCurrFnSummary___redArg(v_a_3922_, v_a_3820_, v_a_3821_, v_a_3825_);
return v___x_3923_;
}
else
{
lean_object* v_a_3924_; lean_object* v___x_3926_; uint8_t v_isShared_3927_; uint8_t v_isSharedCheck_3931_; 
v_a_3924_ = lean_ctor_get(v___x_3921_, 0);
v_isSharedCheck_3931_ = !lean_is_exclusive(v___x_3921_);
if (v_isSharedCheck_3931_ == 0)
{
v___x_3926_ = v___x_3921_;
v_isShared_3927_ = v_isSharedCheck_3931_;
goto v_resetjp_3925_;
}
else
{
lean_inc(v_a_3924_);
lean_dec(v___x_3921_);
v___x_3926_ = lean_box(0);
v_isShared_3927_ = v_isSharedCheck_3931_;
goto v_resetjp_3925_;
}
v_resetjp_3925_:
{
lean_object* v___x_3929_; 
if (v_isShared_3927_ == 0)
{
v___x_3929_ = v___x_3926_;
goto v_reusejp_3928_;
}
else
{
lean_object* v_reuseFailAlloc_3930_; 
v_reuseFailAlloc_3930_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3930_, 0, v_a_3924_);
v___x_3929_ = v_reuseFailAlloc_3930_;
goto v_reusejp_3928_;
}
v_reusejp_3928_:
{
return v___x_3929_;
}
}
}
}
else
{
lean_dec(v_fvarId_3919_);
return v___x_3920_;
}
}
case 6:
{
lean_object* v___x_3933_; uint8_t v_isShared_3934_; uint8_t v_isSharedCheck_3939_; 
v_isSharedCheck_3939_ = !lean_is_exclusive(v_x_3819_);
if (v_isSharedCheck_3939_ == 0)
{
lean_object* v_unused_3940_; 
v_unused_3940_ = lean_ctor_get(v_x_3819_, 0);
lean_dec(v_unused_3940_);
v___x_3933_ = v_x_3819_;
v_isShared_3934_ = v_isSharedCheck_3939_;
goto v_resetjp_3932_;
}
else
{
lean_dec(v_x_3819_);
v___x_3933_ = lean_box(0);
v_isShared_3934_ = v_isSharedCheck_3939_;
goto v_resetjp_3932_;
}
v_resetjp_3932_:
{
lean_object* v___x_3935_; lean_object* v___x_3937_; 
v___x_3935_ = lean_box(0);
if (v_isShared_3934_ == 0)
{
lean_ctor_set_tag(v___x_3933_, 0);
lean_ctor_set(v___x_3933_, 0, v___x_3935_);
v___x_3937_ = v___x_3933_;
goto v_reusejp_3936_;
}
else
{
lean_object* v_reuseFailAlloc_3938_; 
v_reuseFailAlloc_3938_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3938_, 0, v___x_3935_);
v___x_3937_ = v_reuseFailAlloc_3938_;
goto v_reusejp_3936_;
}
v_reusejp_3936_:
{
return v___x_3937_;
}
}
}
default: 
{
lean_object* v_decl_3941_; lean_object* v_k_3942_; 
v_decl_3941_ = lean_ctor_get(v_x_3819_, 0);
lean_inc_ref(v_decl_3941_);
v_k_3942_ = lean_ctor_get(v_x_3819_, 1);
lean_inc_ref(v_k_3942_);
lean_dec_ref(v_x_3819_);
v_decl_3828_ = v_decl_3941_;
v_k_3829_ = v_k_3942_;
v___y_3830_ = v_a_3820_;
v___y_3831_ = v_a_3821_;
v___y_3832_ = v_a_3822_;
v___y_3833_ = v_a_3823_;
v___y_3834_ = v_a_3824_;
v___y_3835_ = v_a_3825_;
goto v___jp_3827_;
}
}
v___jp_3827_:
{
lean_object* v_value_3836_; lean_object* v___x_3837_; 
v_value_3836_ = lean_ctor_get(v_decl_3828_, 4);
lean_inc_ref(v_value_3836_);
lean_dec_ref(v_decl_3828_);
v___x_3837_ = l_Lean_Compiler_LCNF_UnreachableBranches_interpCode(v_value_3836_, v___y_3830_, v___y_3831_, v___y_3832_, v___y_3833_, v___y_3834_, v___y_3835_);
if (lean_ptr_tag(v___x_3837_) == 0)
{
lean_dec_ref_known(v___x_3837_, 1);
v_x_3819_ = v_k_3829_;
v_a_3820_ = v___y_3830_;
v_a_3821_ = v___y_3831_;
v_a_3822_ = v___y_3832_;
v_a_3823_ = v___y_3833_;
v_a_3824_ = v___y_3834_;
v_a_3825_ = v___y_3835_;
goto _start;
}
else
{
lean_dec_ref(v_k_3829_);
return v___x_3837_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_handleFunVar(lean_object* v_var_3943_, lean_object* v_a_3944_, lean_object* v_a_3945_, lean_object* v_a_3946_, lean_object* v_a_3947_, lean_object* v_a_3948_, lean_object* v_a_3949_){
_start:
{
uint8_t v___x_3951_; lean_object* v___x_3952_; 
v___x_3951_ = 0;
v___x_3952_ = l_Lean_Compiler_LCNF_findFunDecl_x3f___redArg(v___x_3951_, v_var_3943_, v_a_3947_);
if (lean_ptr_tag(v___x_3952_) == 0)
{
lean_object* v_a_3953_; lean_object* v___x_3955_; uint8_t v_isShared_3956_; uint8_t v_isSharedCheck_3985_; 
v_a_3953_ = lean_ctor_get(v___x_3952_, 0);
v_isSharedCheck_3985_ = !lean_is_exclusive(v___x_3952_);
if (v_isSharedCheck_3985_ == 0)
{
v___x_3955_ = v___x_3952_;
v_isShared_3956_ = v_isSharedCheck_3985_;
goto v_resetjp_3954_;
}
else
{
lean_inc(v_a_3953_);
lean_dec(v___x_3952_);
v___x_3955_ = lean_box(0);
v_isShared_3956_ = v_isSharedCheck_3985_;
goto v_resetjp_3954_;
}
v_resetjp_3954_:
{
if (lean_obj_tag(v_a_3953_) == 1)
{
lean_object* v_val_3957_; lean_object* v_params_3958_; lean_object* v_value_3959_; lean_object* v___x_3960_; 
lean_del_object(v___x_3955_);
v_val_3957_ = lean_ctor_get(v_a_3953_, 0);
lean_inc(v_val_3957_);
lean_dec_ref_known(v_a_3953_, 1);
v_params_3958_ = lean_ctor_get(v_val_3957_, 2);
lean_inc_ref(v_params_3958_);
v_value_3959_ = lean_ctor_get(v_val_3957_, 4);
lean_inc_ref(v_value_3959_);
lean_dec(v_val_3957_);
v___x_3960_ = l_Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsTop(v_params_3958_, v_a_3944_, v_a_3945_, v_a_3946_, v_a_3947_, v_a_3948_, v_a_3949_);
lean_dec_ref(v_params_3958_);
if (lean_ptr_tag(v___x_3960_) == 0)
{
lean_object* v_a_3961_; lean_object* v___x_3963_; uint8_t v_isShared_3964_; uint8_t v_isSharedCheck_3972_; 
v_a_3961_ = lean_ctor_get(v___x_3960_, 0);
v_isSharedCheck_3972_ = !lean_is_exclusive(v___x_3960_);
if (v_isSharedCheck_3972_ == 0)
{
v___x_3963_ = v___x_3960_;
v_isShared_3964_ = v_isSharedCheck_3972_;
goto v_resetjp_3962_;
}
else
{
lean_inc(v_a_3961_);
lean_dec(v___x_3960_);
v___x_3963_ = lean_box(0);
v_isShared_3964_ = v_isSharedCheck_3972_;
goto v_resetjp_3962_;
}
v_resetjp_3962_:
{
uint8_t v___x_3965_; 
v___x_3965_ = lean_unbox(v_a_3961_);
lean_dec(v_a_3961_);
if (v___x_3965_ == 0)
{
lean_object* v___x_3966_; lean_object* v___x_3968_; 
lean_dec_ref(v_value_3959_);
v___x_3966_ = lean_box(0);
if (v_isShared_3964_ == 0)
{
lean_ctor_set(v___x_3963_, 0, v___x_3966_);
v___x_3968_ = v___x_3963_;
goto v_reusejp_3967_;
}
else
{
lean_object* v_reuseFailAlloc_3969_; 
v_reuseFailAlloc_3969_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3969_, 0, v___x_3966_);
v___x_3968_ = v_reuseFailAlloc_3969_;
goto v_reusejp_3967_;
}
v_reusejp_3967_:
{
return v___x_3968_;
}
}
else
{
lean_object* v___x_3970_; 
lean_del_object(v___x_3963_);
lean_inc_ref(v_value_3959_);
v___x_3970_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams(v_value_3959_, v_a_3944_, v_a_3945_, v_a_3946_, v_a_3947_, v_a_3948_, v_a_3949_);
if (lean_ptr_tag(v___x_3970_) == 0)
{
lean_object* v___x_3971_; 
lean_dec_ref_known(v___x_3970_, 1);
v___x_3971_ = l_Lean_Compiler_LCNF_UnreachableBranches_interpCode(v_value_3959_, v_a_3944_, v_a_3945_, v_a_3946_, v_a_3947_, v_a_3948_, v_a_3949_);
return v___x_3971_;
}
else
{
lean_dec_ref(v_value_3959_);
return v___x_3970_;
}
}
}
}
else
{
lean_object* v_a_3973_; lean_object* v___x_3975_; uint8_t v_isShared_3976_; uint8_t v_isSharedCheck_3980_; 
lean_dec_ref(v_value_3959_);
v_a_3973_ = lean_ctor_get(v___x_3960_, 0);
v_isSharedCheck_3980_ = !lean_is_exclusive(v___x_3960_);
if (v_isSharedCheck_3980_ == 0)
{
v___x_3975_ = v___x_3960_;
v_isShared_3976_ = v_isSharedCheck_3980_;
goto v_resetjp_3974_;
}
else
{
lean_inc(v_a_3973_);
lean_dec(v___x_3960_);
v___x_3975_ = lean_box(0);
v_isShared_3976_ = v_isSharedCheck_3980_;
goto v_resetjp_3974_;
}
v_resetjp_3974_:
{
lean_object* v___x_3978_; 
if (v_isShared_3976_ == 0)
{
v___x_3978_ = v___x_3975_;
goto v_reusejp_3977_;
}
else
{
lean_object* v_reuseFailAlloc_3979_; 
v_reuseFailAlloc_3979_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3979_, 0, v_a_3973_);
v___x_3978_ = v_reuseFailAlloc_3979_;
goto v_reusejp_3977_;
}
v_reusejp_3977_:
{
return v___x_3978_;
}
}
}
}
else
{
lean_object* v___x_3981_; lean_object* v___x_3983_; 
lean_dec(v_a_3953_);
v___x_3981_ = lean_box(0);
if (v_isShared_3956_ == 0)
{
lean_ctor_set(v___x_3955_, 0, v___x_3981_);
v___x_3983_ = v___x_3955_;
goto v_reusejp_3982_;
}
else
{
lean_object* v_reuseFailAlloc_3984_; 
v_reuseFailAlloc_3984_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3984_, 0, v___x_3981_);
v___x_3983_ = v_reuseFailAlloc_3984_;
goto v_reusejp_3982_;
}
v_reusejp_3982_:
{
return v___x_3983_;
}
}
}
}
else
{
lean_object* v_a_3986_; lean_object* v___x_3988_; uint8_t v_isShared_3989_; uint8_t v_isSharedCheck_3993_; 
v_a_3986_ = lean_ctor_get(v___x_3952_, 0);
v_isSharedCheck_3993_ = !lean_is_exclusive(v___x_3952_);
if (v_isSharedCheck_3993_ == 0)
{
v___x_3988_ = v___x_3952_;
v_isShared_3989_ = v_isSharedCheck_3993_;
goto v_resetjp_3987_;
}
else
{
lean_inc(v_a_3986_);
lean_dec(v___x_3952_);
v___x_3988_ = lean_box(0);
v_isShared_3989_ = v_isSharedCheck_3993_;
goto v_resetjp_3987_;
}
v_resetjp_3987_:
{
lean_object* v___x_3991_; 
if (v_isShared_3989_ == 0)
{
v___x_3991_ = v___x_3988_;
goto v_reusejp_3990_;
}
else
{
lean_object* v_reuseFailAlloc_3992_; 
v_reuseFailAlloc_3992_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3992_, 0, v_a_3986_);
v___x_3991_ = v_reuseFailAlloc_3992_;
goto v_reusejp_3990_;
}
v_reusejp_3990_:
{
return v___x_3991_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_handleFunArg(lean_object* v_arg_3994_, lean_object* v_a_3995_, lean_object* v_a_3996_, lean_object* v_a_3997_, lean_object* v_a_3998_, lean_object* v_a_3999_, lean_object* v_a_4000_){
_start:
{
if (lean_obj_tag(v_arg_3994_) == 1)
{
lean_object* v_fvarId_4002_; lean_object* v___x_4003_; 
v_fvarId_4002_ = lean_ctor_get(v_arg_3994_, 0);
v___x_4003_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_handleFunVar(v_fvarId_4002_, v_a_3995_, v_a_3996_, v_a_3997_, v_a_3998_, v_a_3999_, v_a_4000_);
return v___x_4003_;
}
else
{
lean_object* v___x_4004_; lean_object* v___x_4005_; 
v___x_4004_ = lean_box(0);
v___x_4005_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4005_, 0, v___x_4004_);
return v___x_4005_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_handleFunArg___boxed(lean_object* v_arg_4006_, lean_object* v_a_4007_, lean_object* v_a_4008_, lean_object* v_a_4009_, lean_object* v_a_4010_, lean_object* v_a_4011_, lean_object* v_a_4012_, lean_object* v_a_4013_){
_start:
{
lean_object* v_res_4014_; 
v_res_4014_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_handleFunArg(v_arg_4006_, v_a_4007_, v_a_4008_, v_a_4009_, v_a_4010_, v_a_4011_, v_a_4012_);
lean_dec(v_a_4012_);
lean_dec_ref(v_a_4011_);
lean_dec(v_a_4010_);
lean_dec_ref(v_a_4009_);
lean_dec(v_a_4008_);
lean_dec_ref(v_a_4007_);
lean_dec(v_arg_4006_);
return v_res_4014_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__2___boxed(lean_object* v_as_4015_, lean_object* v_i_4016_, lean_object* v_stop_4017_, lean_object* v_b_4018_, lean_object* v___y_4019_, lean_object* v___y_4020_, lean_object* v___y_4021_, lean_object* v___y_4022_, lean_object* v___y_4023_, lean_object* v___y_4024_, lean_object* v___y_4025_){
_start:
{
size_t v_i_boxed_4026_; size_t v_stop_boxed_4027_; lean_object* v_res_4028_; 
v_i_boxed_4026_ = lean_unbox_usize(v_i_4016_);
lean_dec(v_i_4016_);
v_stop_boxed_4027_ = lean_unbox_usize(v_stop_4017_);
lean_dec(v_stop_4017_);
v_res_4028_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__2(v_as_4015_, v_i_boxed_4026_, v_stop_boxed_4027_, v_b_4018_, v___y_4019_, v___y_4020_, v___y_4021_, v___y_4022_, v___y_4023_, v___y_4024_);
lean_dec(v___y_4024_);
lean_dec_ref(v___y_4023_);
lean_dec(v___y_4022_);
lean_dec_ref(v___y_4021_);
lean_dec(v___y_4020_);
lean_dec_ref(v___y_4019_);
lean_dec_ref(v_as_4015_);
return v_res_4028_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpFunCall___boxed(lean_object* v_funDecl_4029_, lean_object* v_args_4030_, lean_object* v_a_4031_, lean_object* v_a_4032_, lean_object* v_a_4033_, lean_object* v_a_4034_, lean_object* v_a_4035_, lean_object* v_a_4036_, lean_object* v_a_4037_){
_start:
{
lean_object* v_res_4038_; 
v_res_4038_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpFunCall(v_funDecl_4029_, v_args_4030_, v_a_4031_, v_a_4032_, v_a_4033_, v_a_4034_, v_a_4035_, v_a_4036_);
lean_dec(v_a_4036_);
lean_dec_ref(v_a_4035_);
lean_dec(v_a_4034_);
lean_dec_ref(v_a_4033_);
lean_dec(v_a_4032_);
lean_dec_ref(v_a_4031_);
return v_res_4038_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_handleFunVar___boxed(lean_object* v_var_4039_, lean_object* v_a_4040_, lean_object* v_a_4041_, lean_object* v_a_4042_, lean_object* v_a_4043_, lean_object* v_a_4044_, lean_object* v_a_4045_, lean_object* v_a_4046_){
_start:
{
lean_object* v_res_4047_; 
v_res_4047_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_handleFunVar(v_var_4039_, v_a_4040_, v_a_4041_, v_a_4042_, v_a_4043_, v_a_4044_, v_a_4045_);
lean_dec(v_a_4045_);
lean_dec_ref(v_a_4044_);
lean_dec(v_a_4043_);
lean_dec_ref(v_a_4042_);
lean_dec(v_a_4041_);
lean_dec_ref(v_a_4040_);
lean_dec(v_var_4039_);
return v_res_4047_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__8___boxed(lean_object* v_a_4048_, lean_object* v_as_4049_, lean_object* v_sz_4050_, lean_object* v_i_4051_, lean_object* v_b_4052_, lean_object* v___y_4053_, lean_object* v___y_4054_, lean_object* v___y_4055_, lean_object* v___y_4056_, lean_object* v___y_4057_, lean_object* v___y_4058_, lean_object* v___y_4059_){
_start:
{
size_t v_sz_boxed_4060_; size_t v_i_boxed_4061_; lean_object* v_res_4062_; 
v_sz_boxed_4060_ = lean_unbox_usize(v_sz_4050_);
lean_dec(v_sz_4050_);
v_i_boxed_4061_ = lean_unbox_usize(v_i_4051_);
lean_dec(v_i_4051_);
v_res_4062_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__8(v_a_4048_, v_as_4049_, v_sz_boxed_4060_, v_i_boxed_4061_, v_b_4052_, v___y_4053_, v___y_4054_, v___y_4055_, v___y_4056_, v___y_4057_, v___y_4058_);
lean_dec(v___y_4058_);
lean_dec_ref(v___y_4057_);
lean_dec(v___y_4056_);
lean_dec_ref(v___y_4055_);
lean_dec(v___y_4054_);
lean_dec_ref(v___y_4053_);
lean_dec_ref(v_as_4049_);
lean_dec(v_a_4048_);
return v_res_4062_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_interpCode___boxed(lean_object* v_x_4063_, lean_object* v_a_4064_, lean_object* v_a_4065_, lean_object* v_a_4066_, lean_object* v_a_4067_, lean_object* v_a_4068_, lean_object* v_a_4069_, lean_object* v_a_4070_){
_start:
{
lean_object* v_res_4071_; 
v_res_4071_ = l_Lean_Compiler_LCNF_UnreachableBranches_interpCode(v_x_4063_, v_a_4064_, v_a_4065_, v_a_4066_, v_a_4067_, v_a_4068_, v_a_4069_);
lean_dec(v_a_4069_);
lean_dec_ref(v_a_4068_);
lean_dec(v_a_4067_);
lean_dec_ref(v_a_4066_);
lean_dec(v_a_4065_);
lean_dec_ref(v_a_4064_);
return v_res_4071_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue___boxed(lean_object* v_letVal_4072_, lean_object* v_a_4073_, lean_object* v_a_4074_, lean_object* v_a_4075_, lean_object* v_a_4076_, lean_object* v_a_4077_, lean_object* v_a_4078_, lean_object* v_a_4079_){
_start:
{
lean_object* v_res_4080_; 
v_res_4080_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue(v_letVal_4072_, v_a_4073_, v_a_4074_, v_a_4075_, v_a_4076_, v_a_4077_, v_a_4078_);
lean_dec(v_a_4078_);
lean_dec_ref(v_a_4077_);
lean_dec(v_a_4076_);
lean_dec_ref(v_a_4075_);
lean_dec(v_a_4074_);
lean_dec_ref(v_a_4073_);
return v_res_4080_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__0(lean_object* v_inst_4081_, lean_object* v_R_4082_, lean_object* v_a_4083_, lean_object* v_b_4084_){
_start:
{
lean_object* v___x_4085_; 
v___x_4085_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__0___redArg(v_a_4083_, v_b_4084_);
return v___x_4085_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__1(size_t v_sz_4086_, size_t v_i_4087_, lean_object* v_bs_4088_, lean_object* v___y_4089_, lean_object* v___y_4090_, lean_object* v___y_4091_, lean_object* v___y_4092_, lean_object* v___y_4093_, lean_object* v___y_4094_){
_start:
{
lean_object* v___x_4096_; 
v___x_4096_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__1___redArg(v_sz_4086_, v_i_4087_, v_bs_4088_, v___y_4089_, v___y_4090_);
return v___x_4096_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__1___boxed(lean_object* v_sz_4097_, lean_object* v_i_4098_, lean_object* v_bs_4099_, lean_object* v___y_4100_, lean_object* v___y_4101_, lean_object* v___y_4102_, lean_object* v___y_4103_, lean_object* v___y_4104_, lean_object* v___y_4105_, lean_object* v___y_4106_){
_start:
{
size_t v_sz_boxed_4107_; size_t v_i_boxed_4108_; lean_object* v_res_4109_; 
v_sz_boxed_4107_ = lean_unbox_usize(v_sz_4097_);
lean_dec(v_sz_4097_);
v_i_boxed_4108_ = lean_unbox_usize(v_i_4098_);
lean_dec(v_i_4098_);
v_res_4109_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__1(v_sz_boxed_4107_, v_i_boxed_4108_, v_bs_4099_, v___y_4100_, v___y_4101_, v___y_4102_, v___y_4103_, v___y_4104_, v___y_4105_);
lean_dec(v___y_4105_);
lean_dec_ref(v___y_4104_);
lean_dec(v___y_4103_);
lean_dec_ref(v___y_4102_);
lean_dec(v___y_4101_);
lean_dec_ref(v___y_4100_);
return v_res_4109_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__6(lean_object* v_as_4110_, size_t v_i_4111_, size_t v_stop_4112_, lean_object* v_b_4113_, lean_object* v___y_4114_, lean_object* v___y_4115_, lean_object* v___y_4116_, lean_object* v___y_4117_, lean_object* v___y_4118_, lean_object* v___y_4119_){
_start:
{
lean_object* v___x_4121_; 
v___x_4121_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__6___redArg(v_as_4110_, v_i_4111_, v_stop_4112_, v_b_4113_, v___y_4114_, v___y_4115_, v___y_4119_);
return v___x_4121_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__6___boxed(lean_object* v_as_4122_, lean_object* v_i_4123_, lean_object* v_stop_4124_, lean_object* v_b_4125_, lean_object* v___y_4126_, lean_object* v___y_4127_, lean_object* v___y_4128_, lean_object* v___y_4129_, lean_object* v___y_4130_, lean_object* v___y_4131_, lean_object* v___y_4132_){
_start:
{
size_t v_i_boxed_4133_; size_t v_stop_boxed_4134_; lean_object* v_res_4135_; 
v_i_boxed_4133_ = lean_unbox_usize(v_i_4123_);
lean_dec(v_i_4123_);
v_stop_boxed_4134_ = lean_unbox_usize(v_stop_4124_);
lean_dec(v_stop_4124_);
v_res_4135_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__6(v_as_4122_, v_i_boxed_4133_, v_stop_boxed_4134_, v_b_4125_, v___y_4126_, v___y_4127_, v___y_4128_, v___y_4129_, v___y_4130_, v___y_4131_);
lean_dec(v___y_4131_);
lean_dec_ref(v___y_4130_);
lean_dec(v___y_4129_);
lean_dec_ref(v___y_4128_);
lean_dec(v___y_4127_);
lean_dec_ref(v___y_4126_);
lean_dec_ref(v_as_4122_);
return v_res_4135_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__7(lean_object* v_as_4136_, size_t v_i_4137_, size_t v_stop_4138_, lean_object* v_b_4139_, lean_object* v___y_4140_, lean_object* v___y_4141_, lean_object* v___y_4142_, lean_object* v___y_4143_, lean_object* v___y_4144_, lean_object* v___y_4145_){
_start:
{
lean_object* v___x_4147_; 
v___x_4147_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__7___redArg(v_as_4136_, v_i_4137_, v_stop_4138_, v_b_4139_, v___y_4140_, v___y_4141_, v___y_4145_);
return v___x_4147_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__7___boxed(lean_object* v_as_4148_, lean_object* v_i_4149_, lean_object* v_stop_4150_, lean_object* v_b_4151_, lean_object* v___y_4152_, lean_object* v___y_4153_, lean_object* v___y_4154_, lean_object* v___y_4155_, lean_object* v___y_4156_, lean_object* v___y_4157_, lean_object* v___y_4158_){
_start:
{
size_t v_i_boxed_4159_; size_t v_stop_boxed_4160_; lean_object* v_res_4161_; 
v_i_boxed_4159_ = lean_unbox_usize(v_i_4149_);
lean_dec(v_i_4149_);
v_stop_boxed_4160_ = lean_unbox_usize(v_stop_4150_);
lean_dec(v_stop_4150_);
v_res_4161_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__7(v_as_4148_, v_i_boxed_4159_, v_stop_boxed_4160_, v_b_4151_, v___y_4152_, v___y_4153_, v___y_4154_, v___y_4155_, v___y_4156_, v___y_4157_);
lean_dec(v___y_4157_);
lean_dec_ref(v___y_4156_);
lean_dec(v___y_4155_);
lean_dec_ref(v___y_4154_);
lean_dec(v___y_4153_);
lean_dec_ref(v___y_4152_);
lean_dec_ref(v_as_4148_);
return v_res_4161_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_4162_; lean_object* v___x_4163_; lean_object* v___x_4164_; 
v___x_4162_ = lean_unsigned_to_nat(32u);
v___x_4163_ = lean_mk_empty_array_with_capacity(v___x_4162_);
v___x_4164_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4164_, 0, v___x_4163_);
return v___x_4164_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0___redArg___closed__1(void){
_start:
{
size_t v___x_4165_; lean_object* v___x_4166_; lean_object* v___x_4167_; lean_object* v___x_4168_; lean_object* v___x_4169_; lean_object* v___x_4170_; 
v___x_4165_ = ((size_t)5ULL);
v___x_4166_ = lean_unsigned_to_nat(0u);
v___x_4167_ = lean_unsigned_to_nat(32u);
v___x_4168_ = lean_mk_empty_array_with_capacity(v___x_4167_);
v___x_4169_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0___redArg___closed__0, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0___redArg___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0___redArg___closed__0);
v___x_4170_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_4170_, 0, v___x_4169_);
lean_ctor_set(v___x_4170_, 1, v___x_4168_);
lean_ctor_set(v___x_4170_, 2, v___x_4166_);
lean_ctor_set(v___x_4170_, 3, v___x_4166_);
lean_ctor_set_usize(v___x_4170_, 4, v___x_4165_);
return v___x_4170_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0___redArg(lean_object* v___y_4171_){
_start:
{
lean_object* v___x_4173_; lean_object* v_traceState_4174_; lean_object* v_traces_4175_; lean_object* v___x_4176_; lean_object* v_traceState_4177_; lean_object* v_env_4178_; lean_object* v_nextMacroScope_4179_; lean_object* v_ngen_4180_; lean_object* v_auxDeclNGen_4181_; lean_object* v_cache_4182_; lean_object* v_recordedDeps_4183_; lean_object* v_messages_4184_; lean_object* v_infoState_4185_; lean_object* v_snapshotTasks_4186_; lean_object* v___x_4188_; uint8_t v_isShared_4189_; uint8_t v_isSharedCheck_4205_; 
v___x_4173_ = lean_st_ref_get(v___y_4171_);
v_traceState_4174_ = lean_ctor_get(v___x_4173_, 4);
lean_inc_ref(v_traceState_4174_);
lean_dec(v___x_4173_);
v_traces_4175_ = lean_ctor_get(v_traceState_4174_, 0);
lean_inc_ref(v_traces_4175_);
lean_dec_ref(v_traceState_4174_);
v___x_4176_ = lean_st_ref_take(v___y_4171_);
v_traceState_4177_ = lean_ctor_get(v___x_4176_, 4);
v_env_4178_ = lean_ctor_get(v___x_4176_, 0);
v_nextMacroScope_4179_ = lean_ctor_get(v___x_4176_, 1);
v_ngen_4180_ = lean_ctor_get(v___x_4176_, 2);
v_auxDeclNGen_4181_ = lean_ctor_get(v___x_4176_, 3);
v_cache_4182_ = lean_ctor_get(v___x_4176_, 5);
v_recordedDeps_4183_ = lean_ctor_get(v___x_4176_, 6);
v_messages_4184_ = lean_ctor_get(v___x_4176_, 7);
v_infoState_4185_ = lean_ctor_get(v___x_4176_, 8);
v_snapshotTasks_4186_ = lean_ctor_get(v___x_4176_, 9);
v_isSharedCheck_4205_ = !lean_is_exclusive(v___x_4176_);
if (v_isSharedCheck_4205_ == 0)
{
v___x_4188_ = v___x_4176_;
v_isShared_4189_ = v_isSharedCheck_4205_;
goto v_resetjp_4187_;
}
else
{
lean_inc(v_snapshotTasks_4186_);
lean_inc(v_infoState_4185_);
lean_inc(v_messages_4184_);
lean_inc(v_recordedDeps_4183_);
lean_inc(v_cache_4182_);
lean_inc(v_traceState_4177_);
lean_inc(v_auxDeclNGen_4181_);
lean_inc(v_ngen_4180_);
lean_inc(v_nextMacroScope_4179_);
lean_inc(v_env_4178_);
lean_dec(v___x_4176_);
v___x_4188_ = lean_box(0);
v_isShared_4189_ = v_isSharedCheck_4205_;
goto v_resetjp_4187_;
}
v_resetjp_4187_:
{
uint64_t v_tid_4190_; lean_object* v___x_4192_; uint8_t v_isShared_4193_; uint8_t v_isSharedCheck_4203_; 
v_tid_4190_ = lean_ctor_get_uint64(v_traceState_4177_, sizeof(void*)*1);
v_isSharedCheck_4203_ = !lean_is_exclusive(v_traceState_4177_);
if (v_isSharedCheck_4203_ == 0)
{
lean_object* v_unused_4204_; 
v_unused_4204_ = lean_ctor_get(v_traceState_4177_, 0);
lean_dec(v_unused_4204_);
v___x_4192_ = v_traceState_4177_;
v_isShared_4193_ = v_isSharedCheck_4203_;
goto v_resetjp_4191_;
}
else
{
lean_dec(v_traceState_4177_);
v___x_4192_ = lean_box(0);
v_isShared_4193_ = v_isSharedCheck_4203_;
goto v_resetjp_4191_;
}
v_resetjp_4191_:
{
lean_object* v___x_4194_; lean_object* v___x_4196_; 
v___x_4194_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0___redArg___closed__1);
if (v_isShared_4193_ == 0)
{
lean_ctor_set(v___x_4192_, 0, v___x_4194_);
v___x_4196_ = v___x_4192_;
goto v_reusejp_4195_;
}
else
{
lean_object* v_reuseFailAlloc_4202_; 
v_reuseFailAlloc_4202_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_4202_, 0, v___x_4194_);
lean_ctor_set_uint64(v_reuseFailAlloc_4202_, sizeof(void*)*1, v_tid_4190_);
v___x_4196_ = v_reuseFailAlloc_4202_;
goto v_reusejp_4195_;
}
v_reusejp_4195_:
{
lean_object* v___x_4198_; 
if (v_isShared_4189_ == 0)
{
lean_ctor_set(v___x_4188_, 4, v___x_4196_);
v___x_4198_ = v___x_4188_;
goto v_reusejp_4197_;
}
else
{
lean_object* v_reuseFailAlloc_4201_; 
v_reuseFailAlloc_4201_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4201_, 0, v_env_4178_);
lean_ctor_set(v_reuseFailAlloc_4201_, 1, v_nextMacroScope_4179_);
lean_ctor_set(v_reuseFailAlloc_4201_, 2, v_ngen_4180_);
lean_ctor_set(v_reuseFailAlloc_4201_, 3, v_auxDeclNGen_4181_);
lean_ctor_set(v_reuseFailAlloc_4201_, 4, v___x_4196_);
lean_ctor_set(v_reuseFailAlloc_4201_, 5, v_cache_4182_);
lean_ctor_set(v_reuseFailAlloc_4201_, 6, v_recordedDeps_4183_);
lean_ctor_set(v_reuseFailAlloc_4201_, 7, v_messages_4184_);
lean_ctor_set(v_reuseFailAlloc_4201_, 8, v_infoState_4185_);
lean_ctor_set(v_reuseFailAlloc_4201_, 9, v_snapshotTasks_4186_);
v___x_4198_ = v_reuseFailAlloc_4201_;
goto v_reusejp_4197_;
}
v_reusejp_4197_:
{
lean_object* v___x_4199_; lean_object* v___x_4200_; 
v___x_4199_ = lean_st_ref_put(v___y_4171_, v___x_4198_);
v___x_4200_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4200_, 0, v_traces_4175_);
return v___x_4200_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0___redArg___boxed(lean_object* v___y_4206_, lean_object* v___y_4207_){
_start:
{
lean_object* v_res_4208_; 
v_res_4208_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0___redArg(v___y_4206_);
lean_dec(v___y_4206_);
return v_res_4208_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0(lean_object* v___y_4209_, lean_object* v___y_4210_, lean_object* v___y_4211_, lean_object* v___y_4212_, lean_object* v___y_4213_, lean_object* v___y_4214_){
_start:
{
lean_object* v___x_4216_; 
v___x_4216_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0___redArg(v___y_4214_);
return v___x_4216_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0___boxed(lean_object* v___y_4217_, lean_object* v___y_4218_, lean_object* v___y_4219_, lean_object* v___y_4220_, lean_object* v___y_4221_, lean_object* v___y_4222_, lean_object* v___y_4223_){
_start:
{
lean_object* v_res_4224_; 
v_res_4224_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0(v___y_4217_, v___y_4218_, v___y_4219_, v___y_4220_, v___y_4221_, v___y_4222_);
lean_dec(v___y_4222_);
lean_dec_ref(v___y_4221_);
lean_dec(v___y_4220_);
lean_dec_ref(v___y_4219_);
lean_dec(v___y_4218_);
lean_dec_ref(v___y_4217_);
return v_res_4224_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__1(lean_object* v_opts_4225_, lean_object* v_opt_4226_){
_start:
{
lean_object* v_name_4227_; lean_object* v_defValue_4228_; lean_object* v_map_4229_; lean_object* v___x_4230_; 
v_name_4227_ = lean_ctor_get(v_opt_4226_, 0);
v_defValue_4228_ = lean_ctor_get(v_opt_4226_, 1);
v_map_4229_ = lean_ctor_get(v_opts_4225_, 0);
v___x_4230_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_4229_, v_name_4227_);
if (!lean_is_scalar(v___x_4230_))
{
lean_object* v_val_4232_; 
v_val_4232_ = lean_ctor_get(v___x_4230_, 0);
lean_inc(v_val_4232_);
lean_dec_ref_known(v___x_4230_, 1);
if (lean_obj_tag(v_val_4232_) == 1)
{
uint8_t v_v_4233_; 
v_v_4233_ = lean_ctor_get_uint8(v_val_4232_, 0);
lean_dec_ref_known(v_val_4232_, 0);
return v_v_4233_;
}
else
{
uint8_t v___x_4234_; 
lean_dec(v_val_4232_);
v___x_4234_ = lean_unbox(v_defValue_4228_);
return v___x_4234_;
}
}
else
{
uint8_t v___x_4231_; 
v___x_4231_ = lean_unbox(v_defValue_4228_);
return v___x_4231_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__1___boxed(lean_object* v_opts_4235_, lean_object* v_opt_4236_){
_start:
{
uint8_t v_res_4237_; lean_object* v_r_4238_; 
v_res_4237_ = l_Lean_Option_get___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__1(v_opts_4235_, v_opt_4236_);
lean_dec_ref(v_opt_4236_);
lean_dec_ref(v_opts_4235_);
v_r_4238_ = lean_box(v_res_4237_);
return v_r_4238_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_4240_; lean_object* v___x_4241_; 
v___x_4240_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___lam__0___closed__0));
v___x_4241_ = l_Lean_stringToMessageData(v___x_4240_);
return v___x_4241_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___lam__0(lean_object* v_name_4242_, lean_object* v_x_4243_, lean_object* v___y_4244_, lean_object* v___y_4245_, lean_object* v___y_4246_, lean_object* v___y_4247_, lean_object* v___y_4248_, lean_object* v___y_4249_){
_start:
{
lean_object* v___x_4251_; lean_object* v___x_4252_; lean_object* v___x_4253_; lean_object* v___x_4254_; 
v___x_4251_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___lam__0___closed__1, &l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___lam__0___closed__1_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___lam__0___closed__1);
v___x_4252_ = l_Lean_MessageData_ofName(v_name_4242_);
v___x_4253_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4253_, 0, v___x_4251_);
lean_ctor_set(v___x_4253_, 1, v___x_4252_);
v___x_4254_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4254_, 0, v___x_4253_);
return v___x_4254_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___lam__0___boxed(lean_object* v_name_4255_, lean_object* v_x_4256_, lean_object* v___y_4257_, lean_object* v___y_4258_, lean_object* v___y_4259_, lean_object* v___y_4260_, lean_object* v___y_4261_, lean_object* v___y_4262_, lean_object* v___y_4263_){
_start:
{
lean_object* v_res_4264_; 
v_res_4264_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___lam__0(v_name_4255_, v_x_4256_, v___y_4257_, v___y_4258_, v___y_4259_, v___y_4260_, v___y_4261_, v___y_4262_);
lean_dec(v___y_4262_);
lean_dec_ref(v___y_4261_);
lean_dec(v___y_4260_);
lean_dec_ref(v___y_4259_);
lean_dec(v___y_4258_);
lean_dec_ref(v___y_4257_);
lean_dec_ref(v_x_4256_);
return v_res_4264_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__5(lean_object* v_opts_4265_, lean_object* v_opt_4266_){
_start:
{
lean_object* v_name_4267_; lean_object* v_defValue_4268_; lean_object* v_map_4269_; lean_object* v___x_4270_; 
v_name_4267_ = lean_ctor_get(v_opt_4266_, 0);
v_defValue_4268_ = lean_ctor_get(v_opt_4266_, 1);
v_map_4269_ = lean_ctor_get(v_opts_4265_, 0);
v___x_4270_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_4269_, v_name_4267_);
if (!lean_is_scalar(v___x_4270_))
{
lean_object* v_val_4271_; 
v_val_4271_ = lean_ctor_get(v___x_4270_, 0);
lean_inc(v_val_4271_);
lean_dec_ref_known(v___x_4270_, 1);
if (lean_obj_tag(v_val_4271_) == 3)
{
lean_object* v_v_4272_; 
v_v_4272_ = lean_ctor_get(v_val_4271_, 0);
lean_inc(v_v_4272_);
lean_dec_ref_known(v_val_4271_, 1);
return v_v_4272_;
}
else
{
lean_dec(v_val_4271_);
lean_inc(v_defValue_4268_);
return v_defValue_4268_;
}
}
else
{
lean_inc(v_defValue_4268_);
return v_defValue_4268_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__5___boxed(lean_object* v_opts_4273_, lean_object* v_opt_4274_){
_start:
{
lean_object* v_res_4275_; 
v_res_4275_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__5(v_opts_4273_, v_opt_4274_);
lean_dec_ref(v_opt_4274_);
lean_dec_ref(v_opts_4273_);
return v_res_4275_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__4(lean_object* v_e_4276_){
_start:
{
if (lean_ptr_tag(v_e_4276_) == 0)
{
uint8_t v___x_4277_; 
v___x_4277_ = 2;
return v___x_4277_;
}
else
{
uint8_t v___x_4278_; 
v___x_4278_ = 0;
return v___x_4278_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__4___boxed(lean_object* v_e_4279_){
_start:
{
uint8_t v_res_4280_; lean_object* v_r_4281_; 
v_res_4280_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__4(v_e_4279_);
lean_dec_ref(v_e_4279_);
v_r_4281_ = lean_box(v_res_4280_);
return v_r_4281_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__3___redArg(lean_object* v_x_4282_){
_start:
{
if (lean_ptr_tag(v_x_4282_) == 0)
{
lean_object* v_a_4284_; lean_object* v___x_4286_; uint8_t v_isShared_4287_; uint8_t v_isSharedCheck_4291_; 
v_a_4284_ = lean_ctor_get(v_x_4282_, 0);
v_isSharedCheck_4291_ = !lean_is_exclusive(v_x_4282_);
if (v_isSharedCheck_4291_ == 0)
{
v___x_4286_ = v_x_4282_;
v_isShared_4287_ = v_isSharedCheck_4291_;
goto v_resetjp_4285_;
}
else
{
lean_inc(v_a_4284_);
lean_dec(v_x_4282_);
v___x_4286_ = lean_box(0);
v_isShared_4287_ = v_isSharedCheck_4291_;
goto v_resetjp_4285_;
}
v_resetjp_4285_:
{
lean_object* v___x_4289_; 
if (v_isShared_4287_ == 0)
{
lean_ctor_set_tag(v___x_4286_, 1);
v___x_4289_ = v___x_4286_;
goto v_reusejp_4288_;
}
else
{
lean_object* v_reuseFailAlloc_4290_; 
v_reuseFailAlloc_4290_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4290_, 0, v_a_4284_);
v___x_4289_ = v_reuseFailAlloc_4290_;
goto v_reusejp_4288_;
}
v_reusejp_4288_:
{
return v___x_4289_;
}
}
}
else
{
lean_object* v_a_4292_; lean_object* v___x_4294_; uint8_t v_isShared_4295_; uint8_t v_isSharedCheck_4299_; 
v_a_4292_ = lean_ctor_get(v_x_4282_, 0);
v_isSharedCheck_4299_ = !lean_is_exclusive(v_x_4282_);
if (v_isSharedCheck_4299_ == 0)
{
v___x_4294_ = v_x_4282_;
v_isShared_4295_ = v_isSharedCheck_4299_;
goto v_resetjp_4293_;
}
else
{
lean_inc(v_a_4292_);
lean_dec(v_x_4282_);
v___x_4294_ = lean_box(0);
v_isShared_4295_ = v_isSharedCheck_4299_;
goto v_resetjp_4293_;
}
v_resetjp_4293_:
{
lean_object* v___x_4297_; 
if (v_isShared_4295_ == 0)
{
lean_ctor_set_tag(v___x_4294_, 0);
v___x_4297_ = v___x_4294_;
goto v_reusejp_4296_;
}
else
{
lean_object* v_reuseFailAlloc_4298_; 
v_reuseFailAlloc_4298_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4298_, 0, v_a_4292_);
v___x_4297_ = v_reuseFailAlloc_4298_;
goto v_reusejp_4296_;
}
v_reusejp_4296_:
{
return v___x_4297_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__3___redArg___boxed(lean_object* v_x_4300_, lean_object* v___y_4301_){
_start:
{
lean_object* v_res_4302_; 
v_res_4302_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__3___redArg(v_x_4300_);
return v_res_4302_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2_spec__3(size_t v_sz_4303_, size_t v_i_4304_, lean_object* v_bs_4305_){
_start:
{
uint8_t v___x_4306_; 
v___x_4306_ = lean_usize_dec_lt(v_i_4304_, v_sz_4303_);
if (v___x_4306_ == 0)
{
return v_bs_4305_;
}
else
{
lean_object* v_v_4307_; lean_object* v_msg_4308_; lean_object* v___x_4309_; lean_object* v_bs_x27_4310_; size_t v___x_4311_; size_t v___x_4312_; lean_object* v___x_4313_; 
v_v_4307_ = lean_array_uget_borrowed(v_bs_4305_, v_i_4304_);
v_msg_4308_ = lean_ctor_get(v_v_4307_, 1);
lean_inc_ref(v_msg_4308_);
v___x_4309_ = lean_unsigned_to_nat(0u);
v_bs_x27_4310_ = lean_array_uset(v_bs_4305_, v_i_4304_, v___x_4309_);
v___x_4311_ = ((size_t)1ULL);
v___x_4312_ = lean_usize_add(v_i_4304_, v___x_4311_);
v___x_4313_ = lean_array_uset(v_bs_x27_4310_, v_i_4304_, v_msg_4308_);
v_i_4304_ = v___x_4312_;
v_bs_4305_ = v___x_4313_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2_spec__3___boxed(lean_object* v_sz_4315_, lean_object* v_i_4316_, lean_object* v_bs_4317_){
_start:
{
size_t v_sz_boxed_4318_; size_t v_i_boxed_4319_; lean_object* v_res_4320_; 
v_sz_boxed_4318_ = lean_unbox_usize(v_sz_4315_);
lean_dec(v_sz_4315_);
v_i_boxed_4319_ = lean_unbox_usize(v_i_4316_);
lean_dec(v_i_4316_);
v_res_4320_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2_spec__3(v_sz_boxed_4318_, v_i_boxed_4319_, v_bs_4317_);
return v_res_4320_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_4321_; lean_object* v___x_4322_; 
v___x_4321_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__4___closed__0_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__4___closed__0_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__4___closed__0_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_);
v___x_4322_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4322_, 0, v___x_4321_);
return v___x_4322_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg___closed__1(void){
_start:
{
lean_object* v___x_4323_; lean_object* v___x_4324_; lean_object* v___x_4325_; 
v___x_4323_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg___closed__0, &l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg___closed__0);
v___x_4324_ = lean_unsigned_to_nat(0u);
v___x_4325_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_4325_, 0, v___x_4324_);
lean_ctor_set(v___x_4325_, 1, v___x_4324_);
lean_ctor_set(v___x_4325_, 2, v___x_4324_);
lean_ctor_set(v___x_4325_, 3, v___x_4324_);
lean_ctor_set(v___x_4325_, 4, v___x_4323_);
lean_ctor_set(v___x_4325_, 5, v___x_4323_);
lean_ctor_set(v___x_4325_, 6, v___x_4323_);
lean_ctor_set(v___x_4325_, 7, v___x_4323_);
lean_ctor_set(v___x_4325_, 8, v___x_4323_);
lean_ctor_set(v___x_4325_, 9, v___x_4323_);
lean_ctor_set(v___x_4325_, 10, v___x_4323_);
return v___x_4325_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg(lean_object* v_oldTraces_4326_, lean_object* v_data_4327_, lean_object* v_ref_4328_, lean_object* v_msg_4329_, lean_object* v___y_4330_, lean_object* v___y_4331_, lean_object* v___y_4332_, lean_object* v___y_4333_){
_start:
{
lean_object* v_toCold_4335_; lean_object* v_currRecDepth_4336_; lean_object* v_ref_4337_; uint16_t v_optionFlags_4338_; uint8_t v_suppressElabErrors_4339_; uint8_t v_checkDeprecated_4340_; uint8_t v_isRecordingDeps_4341_; lean_object* v_ref_4342_; lean_object* v___x_4343_; lean_object* v___x_4344_; lean_object* v_traceState_4345_; lean_object* v_traces_4346_; lean_object* v___x_4347_; size_t v_sz_4348_; size_t v___x_4349_; lean_object* v___x_4350_; lean_object* v_msg_4351_; lean_object* v___x_4352_; lean_object* v_env_4353_; lean_object* v___x_4354_; lean_object* v___x_4355_; 
v_toCold_4335_ = lean_ctor_get(v___y_4332_, 0);
v_currRecDepth_4336_ = lean_ctor_get(v___y_4332_, 1);
v_ref_4337_ = lean_ctor_get(v___y_4332_, 2);
v_optionFlags_4338_ = lean_ctor_get_uint16(v___y_4332_, sizeof(void*)*3);
v_suppressElabErrors_4339_ = lean_ctor_get_uint8(v___y_4332_, sizeof(void*)*3 + 2);
v_checkDeprecated_4340_ = lean_ctor_get_uint8(v___y_4332_, sizeof(void*)*3 + 3);
v_isRecordingDeps_4341_ = lean_ctor_get_uint8(v___y_4332_, sizeof(void*)*3 + 4);
v_ref_4342_ = l_Lean_replaceRef(v_ref_4328_, v_ref_4337_);
lean_inc(v_currRecDepth_4336_);
lean_inc_ref(v_toCold_4335_);
v___x_4343_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_4343_, 0, v_toCold_4335_);
lean_ctor_set(v___x_4343_, 1, v_currRecDepth_4336_);
lean_ctor_set(v___x_4343_, 2, v_ref_4342_);
lean_ctor_set_uint16(v___x_4343_, sizeof(void*)*3, v_optionFlags_4338_);
lean_ctor_set_uint8(v___x_4343_, sizeof(void*)*3 + 2, v_suppressElabErrors_4339_);
lean_ctor_set_uint8(v___x_4343_, sizeof(void*)*3 + 3, v_checkDeprecated_4340_);
lean_ctor_set_uint8(v___x_4343_, sizeof(void*)*3 + 4, v_isRecordingDeps_4341_);
v___x_4344_ = lean_st_ref_get(v___y_4333_);
v_traceState_4345_ = lean_ctor_get(v___x_4344_, 4);
lean_inc_ref(v_traceState_4345_);
lean_dec(v___x_4344_);
v_traces_4346_ = lean_ctor_get(v_traceState_4345_, 0);
lean_inc_ref(v_traces_4346_);
lean_dec_ref(v_traceState_4345_);
v___x_4347_ = l_Lean_PersistentArray_toArray___redArg(v_traces_4346_);
lean_dec_ref(v_traces_4346_);
v_sz_4348_ = lean_array_size(v___x_4347_);
v___x_4349_ = ((size_t)0ULL);
v___x_4350_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2_spec__3(v_sz_4348_, v___x_4349_, v___x_4347_);
v_msg_4351_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_msg_4351_, 0, v_data_4327_);
lean_ctor_set(v_msg_4351_, 1, v_msg_4329_);
lean_ctor_set(v_msg_4351_, 2, v___x_4350_);
v___x_4352_ = lean_st_ref_get(v___y_4333_);
v_env_4353_ = lean_ctor_get(v___x_4352_, 0);
lean_inc_ref(v_env_4353_);
lean_dec(v___x_4352_);
v___x_4354_ = lean_st_ref_get(v___y_4331_);
v___x_4355_ = l_Lean_Compiler_LCNF_getPurity___redArg(v___y_4330_);
if (lean_ptr_tag(v___x_4355_) == 0)
{
lean_object* v_a_4356_; lean_object* v___x_4358_; uint8_t v_isShared_4359_; uint8_t v_isSharedCheck_4408_; 
v_a_4356_ = lean_ctor_get(v___x_4355_, 0);
v_isSharedCheck_4408_ = !lean_is_exclusive(v___x_4355_);
if (v_isSharedCheck_4408_ == 0)
{
v___x_4358_ = v___x_4355_;
v_isShared_4359_ = v_isSharedCheck_4408_;
goto v_resetjp_4357_;
}
else
{
lean_inc(v_a_4356_);
lean_dec(v___x_4355_);
v___x_4358_ = lean_box(0);
v_isShared_4359_ = v_isSharedCheck_4408_;
goto v_resetjp_4357_;
}
v_resetjp_4357_:
{
lean_object* v_lctx_4360_; lean_object* v___x_4362_; uint8_t v_isShared_4363_; uint8_t v_isSharedCheck_4406_; 
v_lctx_4360_ = lean_ctor_get(v___x_4354_, 0);
v_isSharedCheck_4406_ = !lean_is_exclusive(v___x_4354_);
if (v_isSharedCheck_4406_ == 0)
{
lean_object* v_unused_4407_; 
v_unused_4407_ = lean_ctor_get(v___x_4354_, 1);
lean_dec(v_unused_4407_);
v___x_4362_ = v___x_4354_;
v_isShared_4363_ = v_isSharedCheck_4406_;
goto v_resetjp_4361_;
}
else
{
lean_inc(v_lctx_4360_);
lean_dec(v___x_4354_);
v___x_4362_ = lean_box(0);
v_isShared_4363_ = v_isSharedCheck_4406_;
goto v_resetjp_4361_;
}
v_resetjp_4361_:
{
uint8_t v___x_4364_; lean_object* v___x_4365_; lean_object* v___x_4366_; lean_object* v___x_4367_; lean_object* v___x_4368_; lean_object* v___x_4370_; 
v___x_4364_ = lean_unbox(v_a_4356_);
lean_dec(v_a_4356_);
v___x_4365_ = l_Lean_Compiler_LCNF_LCtx_toLocalContext(v_lctx_4360_, v___x_4364_);
lean_dec_ref(v_lctx_4360_);
v___x_4366_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___x_4343_);
lean_dec_ref_known(v___x_4343_, 3);
v___x_4367_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg___closed__1);
v___x_4368_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_4368_, 0, v_env_4353_);
lean_ctor_set(v___x_4368_, 1, v___x_4367_);
lean_ctor_set(v___x_4368_, 2, v___x_4365_);
lean_ctor_set(v___x_4368_, 3, v___x_4366_);
if (v_isShared_4363_ == 0)
{
lean_ctor_set_tag(v___x_4362_, 4);
lean_ctor_set(v___x_4362_, 1, v_msg_4351_);
lean_ctor_set(v___x_4362_, 0, v___x_4368_);
v___x_4370_ = v___x_4362_;
goto v_reusejp_4369_;
}
else
{
lean_object* v_reuseFailAlloc_4405_; 
v_reuseFailAlloc_4405_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4405_, 0, v___x_4368_);
lean_ctor_set(v_reuseFailAlloc_4405_, 1, v_msg_4351_);
v___x_4370_ = v_reuseFailAlloc_4405_;
goto v_reusejp_4369_;
}
v_reusejp_4369_:
{
lean_object* v___x_4371_; lean_object* v_traceState_4372_; lean_object* v_env_4373_; lean_object* v_nextMacroScope_4374_; lean_object* v_ngen_4375_; lean_object* v_auxDeclNGen_4376_; lean_object* v_cache_4377_; lean_object* v_recordedDeps_4378_; lean_object* v_messages_4379_; lean_object* v_infoState_4380_; lean_object* v_snapshotTasks_4381_; lean_object* v___x_4383_; uint8_t v_isShared_4384_; uint8_t v_isSharedCheck_4404_; 
v___x_4371_ = lean_st_ref_take(v___y_4333_);
v_traceState_4372_ = lean_ctor_get(v___x_4371_, 4);
v_env_4373_ = lean_ctor_get(v___x_4371_, 0);
v_nextMacroScope_4374_ = lean_ctor_get(v___x_4371_, 1);
v_ngen_4375_ = lean_ctor_get(v___x_4371_, 2);
v_auxDeclNGen_4376_ = lean_ctor_get(v___x_4371_, 3);
v_cache_4377_ = lean_ctor_get(v___x_4371_, 5);
v_recordedDeps_4378_ = lean_ctor_get(v___x_4371_, 6);
v_messages_4379_ = lean_ctor_get(v___x_4371_, 7);
v_infoState_4380_ = lean_ctor_get(v___x_4371_, 8);
v_snapshotTasks_4381_ = lean_ctor_get(v___x_4371_, 9);
v_isSharedCheck_4404_ = !lean_is_exclusive(v___x_4371_);
if (v_isSharedCheck_4404_ == 0)
{
v___x_4383_ = v___x_4371_;
v_isShared_4384_ = v_isSharedCheck_4404_;
goto v_resetjp_4382_;
}
else
{
lean_inc(v_snapshotTasks_4381_);
lean_inc(v_infoState_4380_);
lean_inc(v_messages_4379_);
lean_inc(v_recordedDeps_4378_);
lean_inc(v_cache_4377_);
lean_inc(v_traceState_4372_);
lean_inc(v_auxDeclNGen_4376_);
lean_inc(v_ngen_4375_);
lean_inc(v_nextMacroScope_4374_);
lean_inc(v_env_4373_);
lean_dec(v___x_4371_);
v___x_4383_ = lean_box(0);
v_isShared_4384_ = v_isSharedCheck_4404_;
goto v_resetjp_4382_;
}
v_resetjp_4382_:
{
uint64_t v_tid_4385_; lean_object* v___x_4387_; uint8_t v_isShared_4388_; uint8_t v_isSharedCheck_4402_; 
v_tid_4385_ = lean_ctor_get_uint64(v_traceState_4372_, sizeof(void*)*1);
v_isSharedCheck_4402_ = !lean_is_exclusive(v_traceState_4372_);
if (v_isSharedCheck_4402_ == 0)
{
lean_object* v_unused_4403_; 
v_unused_4403_ = lean_ctor_get(v_traceState_4372_, 0);
lean_dec(v_unused_4403_);
v___x_4387_ = v_traceState_4372_;
v_isShared_4388_ = v_isSharedCheck_4402_;
goto v_resetjp_4386_;
}
else
{
lean_dec(v_traceState_4372_);
v___x_4387_ = lean_box(0);
v_isShared_4388_ = v_isSharedCheck_4402_;
goto v_resetjp_4386_;
}
v_resetjp_4386_:
{
lean_object* v___x_4389_; lean_object* v___x_4390_; lean_object* v___x_4391_; lean_object* v___x_4393_; 
v___x_4389_ = lean_box(0);
v___x_4390_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4390_, 0, v_ref_4328_);
lean_ctor_set(v___x_4390_, 1, v___x_4370_);
v___x_4391_ = l_Lean_PersistentArray_push___redArg(v_oldTraces_4326_, v___x_4390_);
if (v_isShared_4388_ == 0)
{
lean_ctor_set(v___x_4387_, 0, v___x_4391_);
v___x_4393_ = v___x_4387_;
goto v_reusejp_4392_;
}
else
{
lean_object* v_reuseFailAlloc_4401_; 
v_reuseFailAlloc_4401_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_4401_, 0, v___x_4391_);
lean_ctor_set_uint64(v_reuseFailAlloc_4401_, sizeof(void*)*1, v_tid_4385_);
v___x_4393_ = v_reuseFailAlloc_4401_;
goto v_reusejp_4392_;
}
v_reusejp_4392_:
{
lean_object* v___x_4395_; 
if (v_isShared_4384_ == 0)
{
lean_ctor_set(v___x_4383_, 4, v___x_4393_);
v___x_4395_ = v___x_4383_;
goto v_reusejp_4394_;
}
else
{
lean_object* v_reuseFailAlloc_4400_; 
v_reuseFailAlloc_4400_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4400_, 0, v_env_4373_);
lean_ctor_set(v_reuseFailAlloc_4400_, 1, v_nextMacroScope_4374_);
lean_ctor_set(v_reuseFailAlloc_4400_, 2, v_ngen_4375_);
lean_ctor_set(v_reuseFailAlloc_4400_, 3, v_auxDeclNGen_4376_);
lean_ctor_set(v_reuseFailAlloc_4400_, 4, v___x_4393_);
lean_ctor_set(v_reuseFailAlloc_4400_, 5, v_cache_4377_);
lean_ctor_set(v_reuseFailAlloc_4400_, 6, v_recordedDeps_4378_);
lean_ctor_set(v_reuseFailAlloc_4400_, 7, v_messages_4379_);
lean_ctor_set(v_reuseFailAlloc_4400_, 8, v_infoState_4380_);
lean_ctor_set(v_reuseFailAlloc_4400_, 9, v_snapshotTasks_4381_);
v___x_4395_ = v_reuseFailAlloc_4400_;
goto v_reusejp_4394_;
}
v_reusejp_4394_:
{
lean_object* v___x_4396_; lean_object* v___x_4398_; 
v___x_4396_ = lean_st_ref_put(v___y_4333_, v___x_4395_);
if (v_isShared_4359_ == 0)
{
lean_ctor_set(v___x_4358_, 0, v___x_4389_);
v___x_4398_ = v___x_4358_;
goto v_reusejp_4397_;
}
else
{
lean_object* v_reuseFailAlloc_4399_; 
v_reuseFailAlloc_4399_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4399_, 0, v___x_4389_);
v___x_4398_ = v_reuseFailAlloc_4399_;
goto v_reusejp_4397_;
}
v_reusejp_4397_:
{
return v___x_4398_;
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
lean_object* v_a_4409_; lean_object* v___x_4411_; uint8_t v_isShared_4412_; uint8_t v_isSharedCheck_4416_; 
lean_dec(v___x_4354_);
lean_dec_ref(v_env_4353_);
lean_dec_ref_known(v_msg_4351_, 3);
lean_dec_ref_known(v___x_4343_, 3);
lean_dec(v_ref_4328_);
lean_dec_ref(v_oldTraces_4326_);
v_a_4409_ = lean_ctor_get(v___x_4355_, 0);
v_isSharedCheck_4416_ = !lean_is_exclusive(v___x_4355_);
if (v_isSharedCheck_4416_ == 0)
{
v___x_4411_ = v___x_4355_;
v_isShared_4412_ = v_isSharedCheck_4416_;
goto v_resetjp_4410_;
}
else
{
lean_inc(v_a_4409_);
lean_dec(v___x_4355_);
v___x_4411_ = lean_box(0);
v_isShared_4412_ = v_isSharedCheck_4416_;
goto v_resetjp_4410_;
}
v_resetjp_4410_:
{
lean_object* v___x_4414_; 
if (v_isShared_4412_ == 0)
{
v___x_4414_ = v___x_4411_;
goto v_reusejp_4413_;
}
else
{
lean_object* v_reuseFailAlloc_4415_; 
v_reuseFailAlloc_4415_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4415_, 0, v_a_4409_);
v___x_4414_ = v_reuseFailAlloc_4415_;
goto v_reusejp_4413_;
}
v_reusejp_4413_:
{
return v___x_4414_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg___boxed(lean_object* v_oldTraces_4417_, lean_object* v_data_4418_, lean_object* v_ref_4419_, lean_object* v_msg_4420_, lean_object* v___y_4421_, lean_object* v___y_4422_, lean_object* v___y_4423_, lean_object* v___y_4424_, lean_object* v___y_4425_){
_start:
{
lean_object* v_res_4426_; 
v_res_4426_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg(v_oldTraces_4417_, v_data_4418_, v_ref_4419_, v_msg_4420_, v___y_4421_, v___y_4422_, v___y_4423_, v___y_4424_);
lean_dec(v___y_4424_);
lean_dec_ref(v___y_4423_);
lean_dec(v___y_4422_);
lean_dec_ref(v___y_4421_);
return v_res_4426_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2___closed__1(void){
_start:
{
lean_object* v___x_4428_; lean_object* v___x_4429_; 
v___x_4428_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2___closed__0));
v___x_4429_ = l_Lean_stringToMessageData(v___x_4428_);
return v___x_4429_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2(lean_object* v_cls_4430_, uint8_t v_collapsed_4431_, lean_object* v_tag_4432_, lean_object* v_opts_4433_, uint8_t v_clsEnabled_4434_, lean_object* v_oldTraces_4435_, lean_object* v_msg_4436_, lean_object* v_resStartStop_4437_, lean_object* v___y_4438_, lean_object* v___y_4439_, lean_object* v___y_4440_, lean_object* v___y_4441_, lean_object* v___y_4442_, lean_object* v___y_4443_){
_start:
{
lean_object* v_fst_4445_; lean_object* v_snd_4446_; lean_object* v___y_4448_; lean_object* v___y_4449_; lean_object* v_data_4450_; lean_object* v_fst_4453_; lean_object* v_snd_4454_; lean_object* v___x_4455_; uint8_t v___x_4456_; lean_object* v___y_4458_; lean_object* v_a_4459_; uint8_t v___y_4474_; double v___y_4506_; 
v_fst_4445_ = lean_ctor_get(v_resStartStop_4437_, 0);
lean_inc(v_fst_4445_);
v_snd_4446_ = lean_ctor_get(v_resStartStop_4437_, 1);
lean_inc(v_snd_4446_);
lean_dec_ref(v_resStartStop_4437_);
v_fst_4453_ = lean_ctor_get(v_snd_4446_, 0);
lean_inc(v_fst_4453_);
v_snd_4454_ = lean_ctor_get(v_snd_4446_, 1);
lean_inc(v_snd_4454_);
lean_dec(v_snd_4446_);
v___x_4455_ = l_Lean_trace_profiler;
v___x_4456_ = l_Lean_Option_get___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__1(v_opts_4433_, v___x_4455_);
if (v___x_4456_ == 0)
{
v___y_4474_ = v___x_4456_;
goto v___jp_4473_;
}
else
{
lean_object* v___x_4511_; uint8_t v___x_4512_; 
v___x_4511_ = l_Lean_trace_profiler_useHeartbeats;
v___x_4512_ = l_Lean_Option_get___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__1(v_opts_4433_, v___x_4511_);
if (v___x_4512_ == 0)
{
lean_object* v___x_4513_; lean_object* v___x_4514_; double v___x_4515_; double v___x_4516_; double v___x_4517_; 
v___x_4513_ = l_Lean_trace_profiler_threshold;
v___x_4514_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__5(v_opts_4433_, v___x_4513_);
v___x_4515_ = lean_float_of_nat(v___x_4514_);
lean_dec(v___x_4514_);
v___x_4516_ = lean_float_of_bits(4652007308841189376ULL);
v___x_4517_ = lean_float_div(v___x_4515_, v___x_4516_);
v___y_4506_ = v___x_4517_;
goto v___jp_4505_;
}
else
{
lean_object* v___x_4518_; lean_object* v___x_4519_; double v___x_4520_; 
v___x_4518_ = l_Lean_trace_profiler_threshold;
v___x_4519_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__5(v_opts_4433_, v___x_4518_);
v___x_4520_ = lean_float_of_nat(v___x_4519_);
lean_dec(v___x_4519_);
v___y_4506_ = v___x_4520_;
goto v___jp_4505_;
}
}
v___jp_4447_:
{
lean_object* v___x_4451_; 
lean_inc(v___y_4448_);
v___x_4451_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg(v_oldTraces_4435_, v_data_4450_, v___y_4448_, v___y_4449_, v___y_4440_, v___y_4441_, v___y_4442_, v___y_4443_);
if (lean_ptr_tag(v___x_4451_) == 0)
{
lean_object* v___x_4452_; 
lean_dec_ref_known(v___x_4451_, 1);
v___x_4452_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__3___redArg(v_fst_4445_);
return v___x_4452_;
}
else
{
lean_dec(v_fst_4445_);
return v___x_4451_;
}
}
v___jp_4457_:
{
uint8_t v_result_4460_; lean_object* v___x_4461_; lean_object* v___x_4462_; double v___x_4463_; lean_object* v_data_4464_; 
v_result_4460_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__4(v_fst_4445_);
v___x_4461_ = lean_box(v_result_4460_);
v___x_4462_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4462_, 0, v___x_4461_);
v___x_4463_ = lean_float_of_bits(0ULL);
lean_inc_ref(v_tag_4432_);
lean_inc_ref(v___x_4462_);
lean_inc(v_cls_4430_);
v_data_4464_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_4464_, 0, v_cls_4430_);
lean_ctor_set(v_data_4464_, 1, v___x_4462_);
lean_ctor_set(v_data_4464_, 2, v_tag_4432_);
lean_ctor_set_float(v_data_4464_, sizeof(void*)*3, v___x_4463_);
lean_ctor_set_float(v_data_4464_, sizeof(void*)*3 + 8, v___x_4463_);
lean_ctor_set_uint8(v_data_4464_, sizeof(void*)*3 + 16, v_collapsed_4431_);
if (v___x_4456_ == 0)
{
lean_dec_ref_known(v___x_4462_, 1);
lean_dec(v_snd_4454_);
lean_dec(v_fst_4453_);
lean_dec_ref(v_tag_4432_);
lean_dec(v_cls_4430_);
v___y_4448_ = v___y_4458_;
v___y_4449_ = v_a_4459_;
v_data_4450_ = v_data_4464_;
goto v___jp_4447_;
}
else
{
lean_object* v_data_4465_; double v___x_4466_; double v___x_4467_; 
lean_dec_ref_known(v_data_4464_, 3);
v_data_4465_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_4465_, 0, v_cls_4430_);
lean_ctor_set(v_data_4465_, 1, v___x_4462_);
lean_ctor_set(v_data_4465_, 2, v_tag_4432_);
v___x_4466_ = lean_unbox_float(v_fst_4453_);
lean_dec(v_fst_4453_);
lean_ctor_set_float(v_data_4465_, sizeof(void*)*3, v___x_4466_);
v___x_4467_ = lean_unbox_float(v_snd_4454_);
lean_dec(v_snd_4454_);
lean_ctor_set_float(v_data_4465_, sizeof(void*)*3 + 8, v___x_4467_);
lean_ctor_set_uint8(v_data_4465_, sizeof(void*)*3 + 16, v_collapsed_4431_);
v___y_4448_ = v___y_4458_;
v___y_4449_ = v_a_4459_;
v_data_4450_ = v_data_4465_;
goto v___jp_4447_;
}
}
v___jp_4468_:
{
lean_object* v_ref_4469_; lean_object* v___x_4470_; 
v_ref_4469_ = lean_ctor_get(v___y_4442_, 2);
lean_inc(v___y_4443_);
lean_inc_ref(v___y_4442_);
lean_inc(v___y_4441_);
lean_inc_ref(v___y_4440_);
lean_inc(v___y_4439_);
lean_inc_ref(v___y_4438_);
lean_inc(v_fst_4445_);
v___x_4470_ = lean_apply_8(v_msg_4436_, v_fst_4445_, v___y_4438_, v___y_4439_, v___y_4440_, v___y_4441_, v___y_4442_, v___y_4443_, lean_box(0));
if (lean_ptr_tag(v___x_4470_) == 0)
{
lean_object* v_a_4471_; 
v_a_4471_ = lean_ctor_get(v___x_4470_, 0);
lean_inc(v_a_4471_);
lean_dec_ref_known(v___x_4470_, 1);
v___y_4458_ = v_ref_4469_;
v_a_4459_ = v_a_4471_;
goto v___jp_4457_;
}
else
{
lean_object* v___x_4472_; 
lean_dec_ref_known(v___x_4470_, 1);
v___x_4472_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2___closed__1);
v___y_4458_ = v_ref_4469_;
v_a_4459_ = v___x_4472_;
goto v___jp_4457_;
}
}
v___jp_4473_:
{
if (v_clsEnabled_4434_ == 0)
{
if (v___y_4474_ == 0)
{
lean_object* v___x_4475_; lean_object* v_traceState_4476_; lean_object* v_env_4477_; lean_object* v_nextMacroScope_4478_; lean_object* v_ngen_4479_; lean_object* v_auxDeclNGen_4480_; lean_object* v_cache_4481_; lean_object* v_recordedDeps_4482_; lean_object* v_messages_4483_; lean_object* v_infoState_4484_; lean_object* v_snapshotTasks_4485_; lean_object* v___x_4487_; uint8_t v_isShared_4488_; uint8_t v_isSharedCheck_4504_; 
lean_dec(v_snd_4454_);
lean_dec(v_fst_4453_);
lean_dec_ref(v_msg_4436_);
lean_dec_ref(v_tag_4432_);
lean_dec(v_cls_4430_);
v___x_4475_ = lean_st_ref_take(v___y_4443_);
v_traceState_4476_ = lean_ctor_get(v___x_4475_, 4);
v_env_4477_ = lean_ctor_get(v___x_4475_, 0);
v_nextMacroScope_4478_ = lean_ctor_get(v___x_4475_, 1);
v_ngen_4479_ = lean_ctor_get(v___x_4475_, 2);
v_auxDeclNGen_4480_ = lean_ctor_get(v___x_4475_, 3);
v_cache_4481_ = lean_ctor_get(v___x_4475_, 5);
v_recordedDeps_4482_ = lean_ctor_get(v___x_4475_, 6);
v_messages_4483_ = lean_ctor_get(v___x_4475_, 7);
v_infoState_4484_ = lean_ctor_get(v___x_4475_, 8);
v_snapshotTasks_4485_ = lean_ctor_get(v___x_4475_, 9);
v_isSharedCheck_4504_ = !lean_is_exclusive(v___x_4475_);
if (v_isSharedCheck_4504_ == 0)
{
v___x_4487_ = v___x_4475_;
v_isShared_4488_ = v_isSharedCheck_4504_;
goto v_resetjp_4486_;
}
else
{
lean_inc(v_snapshotTasks_4485_);
lean_inc(v_infoState_4484_);
lean_inc(v_messages_4483_);
lean_inc(v_recordedDeps_4482_);
lean_inc(v_cache_4481_);
lean_inc(v_traceState_4476_);
lean_inc(v_auxDeclNGen_4480_);
lean_inc(v_ngen_4479_);
lean_inc(v_nextMacroScope_4478_);
lean_inc(v_env_4477_);
lean_dec(v___x_4475_);
v___x_4487_ = lean_box(0);
v_isShared_4488_ = v_isSharedCheck_4504_;
goto v_resetjp_4486_;
}
v_resetjp_4486_:
{
uint64_t v_tid_4489_; lean_object* v_traces_4490_; lean_object* v___x_4492_; uint8_t v_isShared_4493_; uint8_t v_isSharedCheck_4503_; 
v_tid_4489_ = lean_ctor_get_uint64(v_traceState_4476_, sizeof(void*)*1);
v_traces_4490_ = lean_ctor_get(v_traceState_4476_, 0);
v_isSharedCheck_4503_ = !lean_is_exclusive(v_traceState_4476_);
if (v_isSharedCheck_4503_ == 0)
{
v___x_4492_ = v_traceState_4476_;
v_isShared_4493_ = v_isSharedCheck_4503_;
goto v_resetjp_4491_;
}
else
{
lean_inc(v_traces_4490_);
lean_dec(v_traceState_4476_);
v___x_4492_ = lean_box(0);
v_isShared_4493_ = v_isSharedCheck_4503_;
goto v_resetjp_4491_;
}
v_resetjp_4491_:
{
lean_object* v___x_4494_; lean_object* v___x_4496_; 
v___x_4494_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_4435_, v_traces_4490_);
lean_dec_ref(v_traces_4490_);
if (v_isShared_4493_ == 0)
{
lean_ctor_set(v___x_4492_, 0, v___x_4494_);
v___x_4496_ = v___x_4492_;
goto v_reusejp_4495_;
}
else
{
lean_object* v_reuseFailAlloc_4502_; 
v_reuseFailAlloc_4502_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_4502_, 0, v___x_4494_);
lean_ctor_set_uint64(v_reuseFailAlloc_4502_, sizeof(void*)*1, v_tid_4489_);
v___x_4496_ = v_reuseFailAlloc_4502_;
goto v_reusejp_4495_;
}
v_reusejp_4495_:
{
lean_object* v___x_4498_; 
if (v_isShared_4488_ == 0)
{
lean_ctor_set(v___x_4487_, 4, v___x_4496_);
v___x_4498_ = v___x_4487_;
goto v_reusejp_4497_;
}
else
{
lean_object* v_reuseFailAlloc_4501_; 
v_reuseFailAlloc_4501_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4501_, 0, v_env_4477_);
lean_ctor_set(v_reuseFailAlloc_4501_, 1, v_nextMacroScope_4478_);
lean_ctor_set(v_reuseFailAlloc_4501_, 2, v_ngen_4479_);
lean_ctor_set(v_reuseFailAlloc_4501_, 3, v_auxDeclNGen_4480_);
lean_ctor_set(v_reuseFailAlloc_4501_, 4, v___x_4496_);
lean_ctor_set(v_reuseFailAlloc_4501_, 5, v_cache_4481_);
lean_ctor_set(v_reuseFailAlloc_4501_, 6, v_recordedDeps_4482_);
lean_ctor_set(v_reuseFailAlloc_4501_, 7, v_messages_4483_);
lean_ctor_set(v_reuseFailAlloc_4501_, 8, v_infoState_4484_);
lean_ctor_set(v_reuseFailAlloc_4501_, 9, v_snapshotTasks_4485_);
v___x_4498_ = v_reuseFailAlloc_4501_;
goto v_reusejp_4497_;
}
v_reusejp_4497_:
{
lean_object* v___x_4499_; lean_object* v___x_4500_; 
v___x_4499_ = lean_st_ref_put(v___y_4443_, v___x_4498_);
v___x_4500_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__3___redArg(v_fst_4445_);
return v___x_4500_;
}
}
}
}
}
else
{
goto v___jp_4468_;
}
}
else
{
goto v___jp_4468_;
}
}
v___jp_4505_:
{
double v___x_4507_; double v___x_4508_; double v___x_4509_; uint8_t v___x_4510_; 
v___x_4507_ = lean_unbox_float(v_snd_4454_);
v___x_4508_ = lean_unbox_float(v_fst_4453_);
v___x_4509_ = lean_float_sub(v___x_4507_, v___x_4508_);
v___x_4510_ = lean_float_decLt(v___y_4506_, v___x_4509_);
v___y_4474_ = v___x_4510_;
goto v___jp_4473_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2___boxed(lean_object* v_cls_4521_, lean_object* v_collapsed_4522_, lean_object* v_tag_4523_, lean_object* v_opts_4524_, lean_object* v_clsEnabled_4525_, lean_object* v_oldTraces_4526_, lean_object* v_msg_4527_, lean_object* v_resStartStop_4528_, lean_object* v___y_4529_, lean_object* v___y_4530_, lean_object* v___y_4531_, lean_object* v___y_4532_, lean_object* v___y_4533_, lean_object* v___y_4534_, lean_object* v___y_4535_){
_start:
{
uint8_t v_collapsed_boxed_4536_; uint8_t v_clsEnabled_boxed_4537_; lean_object* v_res_4538_; 
v_collapsed_boxed_4536_ = lean_unbox(v_collapsed_4522_);
v_clsEnabled_boxed_4537_ = lean_unbox(v_clsEnabled_4525_);
v_res_4538_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2(v_cls_4521_, v_collapsed_boxed_4536_, v_tag_4523_, v_opts_4524_, v_clsEnabled_boxed_4537_, v_oldTraces_4526_, v_msg_4527_, v_resStartStop_4528_, v___y_4529_, v___y_4530_, v___y_4531_, v___y_4532_, v___y_4533_, v___y_4534_);
lean_dec(v___y_4534_);
lean_dec_ref(v___y_4533_);
lean_dec(v___y_4532_);
lean_dec_ref(v___y_4531_);
lean_dec(v___y_4530_);
lean_dec_ref(v___y_4529_);
lean_dec_ref(v_opts_4524_);
return v_res_4538_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__6(void){
_start:
{
lean_object* v___x_4550_; lean_object* v___x_4551_; lean_object* v___x_4552_; 
v___x_4550_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__2));
v___x_4551_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__5));
v___x_4552_ = l_Lean_Name_append(v___x_4551_, v___x_4550_);
return v___x_4552_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg(lean_object* v_upperBound_4553_, lean_object* v___x_4554_, lean_object* v_a_4555_, lean_object* v_b_4556_, lean_object* v___y_4557_, lean_object* v___y_4558_, lean_object* v___y_4559_, lean_object* v___y_4560_, lean_object* v___y_4561_, lean_object* v___y_4562_){
_start:
{
lean_object* v_a_4565_; uint8_t v___x_4569_; 
v___x_4569_ = lean_nat_dec_lt(v_a_4555_, v_upperBound_4553_);
if (v___x_4569_ == 0)
{
lean_object* v___x_4570_; 
lean_dec(v_a_4555_);
v___x_4570_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4570_, 0, v_b_4556_);
return v___x_4570_;
}
else
{
lean_object* v___x_4571_; lean_object* v_toSignature_4572_; lean_object* v_value_4573_; lean_object* v_name_4574_; lean_object* v_params_4575_; uint8_t v_safe_4576_; lean_object* v___x_4577_; lean_object* v___x_4578_; 
lean_dec_ref(v_b_4556_);
v___x_4571_ = lean_array_fget_borrowed(v___x_4554_, v_a_4555_);
v_toSignature_4572_ = lean_ctor_get(v___x_4571_, 0);
v_value_4573_ = lean_ctor_get(v___x_4571_, 1);
v_name_4574_ = lean_ctor_get(v_toSignature_4572_, 0);
v_params_4575_ = lean_ctor_get(v_toSignature_4572_, 3);
v_safe_4576_ = lean_ctor_get_uint8(v_toSignature_4572_, sizeof(void*)*4);
v___x_4577_ = lean_box(0);
v___x_4578_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__0));
if (v_safe_4576_ == 0)
{
v_a_4565_ = v___x_4578_;
goto v___jp_4564_;
}
else
{
lean_object* v___f_4579_; lean_object* v___x_4580_; 
lean_inc(v_name_4574_);
v___f_4579_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___lam__0___boxed), 9, 1);
lean_closure_set(v___f_4579_, 0, v_name_4574_);
v___x_4580_ = l_Lean_Compiler_LCNF_UnreachableBranches_getFunVal___redArg(v_a_4555_, v___y_4558_);
if (lean_ptr_tag(v___x_4580_) == 0)
{
lean_object* v_a_4581_; lean_object* v___y_4583_; lean_object* v_decls_4613_; lean_object* v___x_4614_; lean_object* v___x_4615_; lean_object* v___x_4616_; uint8_t v___y_4618_; lean_object* v___y_4619_; lean_object* v___y_4620_; lean_object* v___y_4621_; lean_object* v___y_4622_; lean_object* v___y_4623_; lean_object* v_a_4624_; uint8_t v___y_4637_; lean_object* v___y_4638_; lean_object* v___y_4639_; lean_object* v___y_4640_; lean_object* v___y_4641_; lean_object* v___y_4642_; lean_object* v_a_4643_; lean_object* v___y_4653_; uint8_t v___y_4654_; lean_object* v___y_4655_; lean_object* v___y_4656_; lean_object* v___y_4657_; uint8_t v___x_4723_; 
v_a_4581_ = lean_ctor_get(v___x_4580_, 0);
lean_inc(v_a_4581_);
lean_dec_ref_known(v___x_4580_, 1);
v_decls_4613_ = lean_ctor_get(v___y_4557_, 0);
v___x_4614_ = lean_unsigned_to_nat(0u);
v___x_4615_ = lean_array_get_size(v_params_4575_);
lean_inc(v_a_4555_);
lean_inc_ref(v_decls_4613_);
v___x_4616_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4616_, 0, v_decls_4613_);
lean_ctor_set(v___x_4616_, 1, v_a_4555_);
v___x_4723_ = lean_nat_dec_lt(v___x_4614_, v___x_4615_);
if (v___x_4723_ == 0)
{
goto v___jp_4706_;
}
else
{
size_t v___x_4724_; size_t v___x_4725_; lean_object* v___x_4726_; 
v___x_4724_ = ((size_t)0ULL);
v___x_4725_ = lean_usize_of_nat(v___x_4615_);
v___x_4726_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__7___redArg(v_params_4575_, v___x_4724_, v___x_4725_, v___x_4577_, v___x_4616_, v___y_4558_, v___y_4562_);
if (lean_ptr_tag(v___x_4726_) == 0)
{
lean_dec_ref_known(v___x_4726_, 1);
goto v___jp_4706_;
}
else
{
lean_object* v_a_4727_; lean_object* v___x_4729_; uint8_t v_isShared_4730_; uint8_t v_isSharedCheck_4734_; 
lean_dec_ref_known(v___x_4616_, 2);
lean_dec(v_a_4581_);
lean_dec_ref(v___f_4579_);
lean_dec(v_a_4555_);
v_a_4727_ = lean_ctor_get(v___x_4726_, 0);
v_isSharedCheck_4734_ = !lean_is_exclusive(v___x_4726_);
if (v_isSharedCheck_4734_ == 0)
{
v___x_4729_ = v___x_4726_;
v_isShared_4730_ = v_isSharedCheck_4734_;
goto v_resetjp_4728_;
}
else
{
lean_inc(v_a_4727_);
lean_dec(v___x_4726_);
v___x_4729_ = lean_box(0);
v_isShared_4730_ = v_isSharedCheck_4734_;
goto v_resetjp_4728_;
}
v_resetjp_4728_:
{
lean_object* v___x_4732_; 
if (v_isShared_4730_ == 0)
{
v___x_4732_ = v___x_4729_;
goto v_reusejp_4731_;
}
else
{
lean_object* v_reuseFailAlloc_4733_; 
v_reuseFailAlloc_4733_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4733_, 0, v_a_4727_);
v___x_4732_ = v_reuseFailAlloc_4733_;
goto v_reusejp_4731_;
}
v_reusejp_4731_:
{
return v___x_4732_;
}
}
}
}
v___jp_4582_:
{
if (lean_ptr_tag(v___y_4583_) == 0)
{
lean_object* v___x_4584_; 
lean_dec_ref_known(v___y_4583_, 1);
v___x_4584_ = l_Lean_Compiler_LCNF_UnreachableBranches_getFunVal___redArg(v_a_4555_, v___y_4558_);
if (lean_ptr_tag(v___x_4584_) == 0)
{
lean_object* v_a_4585_; lean_object* v___x_4587_; uint8_t v_isShared_4588_; uint8_t v_isSharedCheck_4596_; 
v_a_4585_ = lean_ctor_get(v___x_4584_, 0);
v_isSharedCheck_4596_ = !lean_is_exclusive(v___x_4584_);
if (v_isSharedCheck_4596_ == 0)
{
v___x_4587_ = v___x_4584_;
v_isShared_4588_ = v_isSharedCheck_4596_;
goto v_resetjp_4586_;
}
else
{
lean_inc(v_a_4585_);
lean_dec(v___x_4584_);
v___x_4587_ = lean_box(0);
v_isShared_4588_ = v_isSharedCheck_4596_;
goto v_resetjp_4586_;
}
v_resetjp_4586_:
{
uint8_t v___x_4589_; 
v___x_4589_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_beq(v_a_4581_, v_a_4585_);
lean_dec(v_a_4585_);
lean_dec(v_a_4581_);
if (v___x_4589_ == 0)
{
lean_object* v___x_4590_; lean_object* v___x_4591_; lean_object* v___x_4592_; lean_object* v___x_4594_; 
lean_dec(v_a_4555_);
v___x_4590_ = lean_box(v___x_4569_);
v___x_4591_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4591_, 0, v___x_4590_);
v___x_4592_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4592_, 0, v___x_4591_);
lean_ctor_set(v___x_4592_, 1, v___x_4577_);
if (v_isShared_4588_ == 0)
{
lean_ctor_set(v___x_4587_, 0, v___x_4592_);
v___x_4594_ = v___x_4587_;
goto v_reusejp_4593_;
}
else
{
lean_object* v_reuseFailAlloc_4595_; 
v_reuseFailAlloc_4595_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4595_, 0, v___x_4592_);
v___x_4594_ = v_reuseFailAlloc_4595_;
goto v_reusejp_4593_;
}
v_reusejp_4593_:
{
return v___x_4594_;
}
}
else
{
lean_del_object(v___x_4587_);
v_a_4565_ = v___x_4578_;
goto v___jp_4564_;
}
}
}
else
{
lean_object* v_a_4597_; lean_object* v___x_4599_; uint8_t v_isShared_4600_; uint8_t v_isSharedCheck_4604_; 
lean_dec(v_a_4581_);
lean_dec(v_a_4555_);
v_a_4597_ = lean_ctor_get(v___x_4584_, 0);
v_isSharedCheck_4604_ = !lean_is_exclusive(v___x_4584_);
if (v_isSharedCheck_4604_ == 0)
{
v___x_4599_ = v___x_4584_;
v_isShared_4600_ = v_isSharedCheck_4604_;
goto v_resetjp_4598_;
}
else
{
lean_inc(v_a_4597_);
lean_dec(v___x_4584_);
v___x_4599_ = lean_box(0);
v_isShared_4600_ = v_isSharedCheck_4604_;
goto v_resetjp_4598_;
}
v_resetjp_4598_:
{
lean_object* v___x_4602_; 
if (v_isShared_4600_ == 0)
{
v___x_4602_ = v___x_4599_;
goto v_reusejp_4601_;
}
else
{
lean_object* v_reuseFailAlloc_4603_; 
v_reuseFailAlloc_4603_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4603_, 0, v_a_4597_);
v___x_4602_ = v_reuseFailAlloc_4603_;
goto v_reusejp_4601_;
}
v_reusejp_4601_:
{
return v___x_4602_;
}
}
}
}
else
{
lean_object* v_a_4605_; lean_object* v___x_4607_; uint8_t v_isShared_4608_; uint8_t v_isSharedCheck_4612_; 
lean_dec(v_a_4581_);
lean_dec(v_a_4555_);
v_a_4605_ = lean_ctor_get(v___y_4583_, 0);
v_isSharedCheck_4612_ = !lean_is_exclusive(v___y_4583_);
if (v_isSharedCheck_4612_ == 0)
{
v___x_4607_ = v___y_4583_;
v_isShared_4608_ = v_isSharedCheck_4612_;
goto v_resetjp_4606_;
}
else
{
lean_inc(v_a_4605_);
lean_dec(v___y_4583_);
v___x_4607_ = lean_box(0);
v_isShared_4608_ = v_isSharedCheck_4612_;
goto v_resetjp_4606_;
}
v_resetjp_4606_:
{
lean_object* v___x_4610_; 
if (v_isShared_4608_ == 0)
{
v___x_4610_ = v___x_4607_;
goto v_reusejp_4609_;
}
else
{
lean_object* v_reuseFailAlloc_4611_; 
v_reuseFailAlloc_4611_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4611_, 0, v_a_4605_);
v___x_4610_ = v_reuseFailAlloc_4611_;
goto v_reusejp_4609_;
}
v_reusejp_4609_:
{
return v___x_4610_;
}
}
}
}
v___jp_4617_:
{
lean_object* v___x_4625_; double v___x_4626_; double v___x_4627_; double v___x_4628_; double v___x_4629_; double v___x_4630_; lean_object* v___x_4631_; lean_object* v___x_4632_; lean_object* v___x_4633_; lean_object* v___x_4634_; lean_object* v___x_4635_; 
v___x_4625_ = lean_io_mono_nanos_now();
v___x_4626_ = lean_float_of_nat(v___y_4623_);
lean_dec(v___y_4623_);
v___x_4627_ = lean_float_of_bits(4741671816366391296ULL);
v___x_4628_ = lean_float_div(v___x_4626_, v___x_4627_);
v___x_4629_ = lean_float_of_nat(v___x_4625_);
lean_dec(v___x_4625_);
v___x_4630_ = lean_float_div(v___x_4629_, v___x_4627_);
v___x_4631_ = lean_box_float(v___x_4628_);
v___x_4632_ = lean_box_float(v___x_4630_);
v___x_4633_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4633_, 0, v___x_4631_);
lean_ctor_set(v___x_4633_, 1, v___x_4632_);
v___x_4634_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4634_, 0, v_a_4624_);
lean_ctor_set(v___x_4634_, 1, v___x_4633_);
lean_inc_ref(v___y_4622_);
lean_inc(v___y_4619_);
v___x_4635_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2(v___y_4619_, v___x_4569_, v___y_4622_, v___y_4620_, v___y_4618_, v___y_4621_, v___f_4579_, v___x_4634_, v___x_4616_, v___y_4558_, v___y_4559_, v___y_4560_, v___y_4561_, v___y_4562_);
lean_dec_ref_known(v___x_4616_, 2);
v___y_4583_ = v___x_4635_;
goto v___jp_4582_;
}
v___jp_4636_:
{
lean_object* v___x_4644_; double v___x_4645_; double v___x_4646_; lean_object* v___x_4647_; lean_object* v___x_4648_; lean_object* v___x_4649_; lean_object* v___x_4650_; lean_object* v___x_4651_; 
v___x_4644_ = lean_io_get_num_heartbeats();
v___x_4645_ = lean_float_of_nat(v___y_4640_);
lean_dec(v___y_4640_);
v___x_4646_ = lean_float_of_nat(v___x_4644_);
lean_dec(v___x_4644_);
v___x_4647_ = lean_box_float(v___x_4645_);
v___x_4648_ = lean_box_float(v___x_4646_);
v___x_4649_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4649_, 0, v___x_4647_);
lean_ctor_set(v___x_4649_, 1, v___x_4648_);
v___x_4650_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4650_, 0, v_a_4643_);
lean_ctor_set(v___x_4650_, 1, v___x_4649_);
lean_inc_ref(v___y_4642_);
lean_inc(v___y_4638_);
v___x_4651_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2(v___y_4638_, v___x_4569_, v___y_4642_, v___y_4639_, v___y_4637_, v___y_4641_, v___f_4579_, v___x_4650_, v___x_4616_, v___y_4558_, v___y_4559_, v___y_4560_, v___y_4561_, v___y_4562_);
lean_dec_ref_known(v___x_4616_, 2);
v___y_4583_ = v___x_4651_;
goto v___jp_4582_;
}
v___jp_4652_:
{
lean_object* v___x_4658_; 
v___x_4658_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0___redArg(v___y_4562_);
if (lean_ptr_tag(v___x_4658_) == 0)
{
lean_object* v_a_4659_; lean_object* v___x_4660_; uint8_t v___x_4661_; 
v_a_4659_ = lean_ctor_get(v___x_4658_, 0);
lean_inc(v_a_4659_);
lean_dec_ref_known(v___x_4658_, 1);
v___x_4660_ = l_Lean_trace_profiler_useHeartbeats;
v___x_4661_ = l_Lean_Option_get___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__1(v___y_4655_, v___x_4660_);
if (v___x_4661_ == 0)
{
lean_object* v___x_4662_; lean_object* v___x_4663_; 
v___x_4662_ = lean_io_mono_nanos_now();
v___x_4663_ = l_Lean_Compiler_LCNF_UnreachableBranches_interpCode(v___y_4656_, v___x_4616_, v___y_4558_, v___y_4559_, v___y_4560_, v___y_4561_, v___y_4562_);
if (lean_ptr_tag(v___x_4663_) == 0)
{
lean_object* v_a_4664_; lean_object* v___x_4666_; uint8_t v_isShared_4667_; uint8_t v_isSharedCheck_4671_; 
v_a_4664_ = lean_ctor_get(v___x_4663_, 0);
v_isSharedCheck_4671_ = !lean_is_exclusive(v___x_4663_);
if (v_isSharedCheck_4671_ == 0)
{
v___x_4666_ = v___x_4663_;
v_isShared_4667_ = v_isSharedCheck_4671_;
goto v_resetjp_4665_;
}
else
{
lean_inc(v_a_4664_);
lean_dec(v___x_4663_);
v___x_4666_ = lean_box(0);
v_isShared_4667_ = v_isSharedCheck_4671_;
goto v_resetjp_4665_;
}
v_resetjp_4665_:
{
lean_object* v___x_4669_; 
if (v_isShared_4667_ == 0)
{
lean_ctor_set_tag(v___x_4666_, 1);
v___x_4669_ = v___x_4666_;
goto v_reusejp_4668_;
}
else
{
lean_object* v_reuseFailAlloc_4670_; 
v_reuseFailAlloc_4670_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4670_, 0, v_a_4664_);
v___x_4669_ = v_reuseFailAlloc_4670_;
goto v_reusejp_4668_;
}
v_reusejp_4668_:
{
v___y_4618_ = v___y_4654_;
v___y_4619_ = v___y_4653_;
v___y_4620_ = v___y_4655_;
v___y_4621_ = v_a_4659_;
v___y_4622_ = v___y_4657_;
v___y_4623_ = v___x_4662_;
v_a_4624_ = v___x_4669_;
goto v___jp_4617_;
}
}
}
else
{
lean_object* v_a_4672_; lean_object* v___x_4674_; uint8_t v_isShared_4675_; uint8_t v_isSharedCheck_4679_; 
v_a_4672_ = lean_ctor_get(v___x_4663_, 0);
v_isSharedCheck_4679_ = !lean_is_exclusive(v___x_4663_);
if (v_isSharedCheck_4679_ == 0)
{
v___x_4674_ = v___x_4663_;
v_isShared_4675_ = v_isSharedCheck_4679_;
goto v_resetjp_4673_;
}
else
{
lean_inc(v_a_4672_);
lean_dec(v___x_4663_);
v___x_4674_ = lean_box(0);
v_isShared_4675_ = v_isSharedCheck_4679_;
goto v_resetjp_4673_;
}
v_resetjp_4673_:
{
lean_object* v___x_4677_; 
if (v_isShared_4675_ == 0)
{
lean_ctor_set_tag(v___x_4674_, 0);
v___x_4677_ = v___x_4674_;
goto v_reusejp_4676_;
}
else
{
lean_object* v_reuseFailAlloc_4678_; 
v_reuseFailAlloc_4678_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4678_, 0, v_a_4672_);
v___x_4677_ = v_reuseFailAlloc_4678_;
goto v_reusejp_4676_;
}
v_reusejp_4676_:
{
v___y_4618_ = v___y_4654_;
v___y_4619_ = v___y_4653_;
v___y_4620_ = v___y_4655_;
v___y_4621_ = v_a_4659_;
v___y_4622_ = v___y_4657_;
v___y_4623_ = v___x_4662_;
v_a_4624_ = v___x_4677_;
goto v___jp_4617_;
}
}
}
}
else
{
lean_object* v___x_4680_; lean_object* v___x_4681_; 
v___x_4680_ = lean_io_get_num_heartbeats();
v___x_4681_ = l_Lean_Compiler_LCNF_UnreachableBranches_interpCode(v___y_4656_, v___x_4616_, v___y_4558_, v___y_4559_, v___y_4560_, v___y_4561_, v___y_4562_);
if (lean_ptr_tag(v___x_4681_) == 0)
{
lean_object* v_a_4682_; lean_object* v___x_4684_; uint8_t v_isShared_4685_; uint8_t v_isSharedCheck_4689_; 
v_a_4682_ = lean_ctor_get(v___x_4681_, 0);
v_isSharedCheck_4689_ = !lean_is_exclusive(v___x_4681_);
if (v_isSharedCheck_4689_ == 0)
{
v___x_4684_ = v___x_4681_;
v_isShared_4685_ = v_isSharedCheck_4689_;
goto v_resetjp_4683_;
}
else
{
lean_inc(v_a_4682_);
lean_dec(v___x_4681_);
v___x_4684_ = lean_box(0);
v_isShared_4685_ = v_isSharedCheck_4689_;
goto v_resetjp_4683_;
}
v_resetjp_4683_:
{
lean_object* v___x_4687_; 
if (v_isShared_4685_ == 0)
{
lean_ctor_set_tag(v___x_4684_, 1);
v___x_4687_ = v___x_4684_;
goto v_reusejp_4686_;
}
else
{
lean_object* v_reuseFailAlloc_4688_; 
v_reuseFailAlloc_4688_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4688_, 0, v_a_4682_);
v___x_4687_ = v_reuseFailAlloc_4688_;
goto v_reusejp_4686_;
}
v_reusejp_4686_:
{
v___y_4637_ = v___y_4654_;
v___y_4638_ = v___y_4653_;
v___y_4639_ = v___y_4655_;
v___y_4640_ = v___x_4680_;
v___y_4641_ = v_a_4659_;
v___y_4642_ = v___y_4657_;
v_a_4643_ = v___x_4687_;
goto v___jp_4636_;
}
}
}
else
{
lean_object* v_a_4690_; lean_object* v___x_4692_; uint8_t v_isShared_4693_; uint8_t v_isSharedCheck_4697_; 
v_a_4690_ = lean_ctor_get(v___x_4681_, 0);
v_isSharedCheck_4697_ = !lean_is_exclusive(v___x_4681_);
if (v_isSharedCheck_4697_ == 0)
{
v___x_4692_ = v___x_4681_;
v_isShared_4693_ = v_isSharedCheck_4697_;
goto v_resetjp_4691_;
}
else
{
lean_inc(v_a_4690_);
lean_dec(v___x_4681_);
v___x_4692_ = lean_box(0);
v_isShared_4693_ = v_isSharedCheck_4697_;
goto v_resetjp_4691_;
}
v_resetjp_4691_:
{
lean_object* v___x_4695_; 
if (v_isShared_4693_ == 0)
{
lean_ctor_set_tag(v___x_4692_, 0);
v___x_4695_ = v___x_4692_;
goto v_reusejp_4694_;
}
else
{
lean_object* v_reuseFailAlloc_4696_; 
v_reuseFailAlloc_4696_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4696_, 0, v_a_4690_);
v___x_4695_ = v_reuseFailAlloc_4696_;
goto v_reusejp_4694_;
}
v_reusejp_4694_:
{
v___y_4637_ = v___y_4654_;
v___y_4638_ = v___y_4653_;
v___y_4639_ = v___y_4655_;
v___y_4640_ = v___x_4680_;
v___y_4641_ = v_a_4659_;
v___y_4642_ = v___y_4657_;
v_a_4643_ = v___x_4695_;
goto v___jp_4636_;
}
}
}
}
}
else
{
lean_object* v_a_4698_; lean_object* v___x_4700_; uint8_t v_isShared_4701_; uint8_t v_isSharedCheck_4705_; 
lean_dec_ref(v___y_4656_);
lean_dec_ref_known(v___x_4616_, 2);
lean_dec(v_a_4581_);
lean_dec_ref(v___f_4579_);
lean_dec(v_a_4555_);
v_a_4698_ = lean_ctor_get(v___x_4658_, 0);
v_isSharedCheck_4705_ = !lean_is_exclusive(v___x_4658_);
if (v_isSharedCheck_4705_ == 0)
{
v___x_4700_ = v___x_4658_;
v_isShared_4701_ = v_isSharedCheck_4705_;
goto v_resetjp_4699_;
}
else
{
lean_inc(v_a_4698_);
lean_dec(v___x_4658_);
v___x_4700_ = lean_box(0);
v_isShared_4701_ = v_isSharedCheck_4705_;
goto v_resetjp_4699_;
}
v_resetjp_4699_:
{
lean_object* v___x_4703_; 
if (v_isShared_4701_ == 0)
{
v___x_4703_ = v___x_4700_;
goto v_reusejp_4702_;
}
else
{
lean_object* v_reuseFailAlloc_4704_; 
v_reuseFailAlloc_4704_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4704_, 0, v_a_4698_);
v___x_4703_ = v_reuseFailAlloc_4704_;
goto v_reusejp_4702_;
}
v_reusejp_4702_:
{
return v___x_4703_;
}
}
}
}
v___jp_4706_:
{
if (lean_ptr_tag(v_value_4573_) == 0)
{
lean_object* v_toCold_4707_; lean_object* v_options_4708_; uint8_t v_hasTrace_4709_; 
v_toCold_4707_ = lean_ctor_get(v___y_4561_, 0);
v_options_4708_ = lean_ctor_get(v_toCold_4707_, 2);
v_hasTrace_4709_ = lean_ctor_get_uint8(v_options_4708_, sizeof(void*)*1);
if (v_hasTrace_4709_ == 0)
{
lean_object* v_code_4710_; lean_object* v___x_4711_; 
lean_dec_ref(v___f_4579_);
v_code_4710_ = lean_ctor_get(v_value_4573_, 0);
lean_inc_ref(v_code_4710_);
v___x_4711_ = l_Lean_Compiler_LCNF_UnreachableBranches_interpCode(v_code_4710_, v___x_4616_, v___y_4558_, v___y_4559_, v___y_4560_, v___y_4561_, v___y_4562_);
lean_dec_ref_known(v___x_4616_, 2);
v___y_4583_ = v___x_4711_;
goto v___jp_4582_;
}
else
{
lean_object* v_code_4712_; lean_object* v_inheritedTraceOptions_4713_; lean_object* v___x_4714_; lean_object* v___x_4715_; lean_object* v___x_4716_; uint8_t v___x_4717_; 
v_code_4712_ = lean_ctor_get(v_value_4573_, 0);
v_inheritedTraceOptions_4713_ = lean_ctor_get(v_toCold_4707_, 11);
v___x_4714_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__2));
v___x_4715_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__3));
v___x_4716_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__6, &l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__6_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__6);
v___x_4717_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4713_, v_options_4708_, v___x_4716_);
if (v___x_4717_ == 0)
{
lean_object* v___x_4718_; uint8_t v___x_4719_; 
v___x_4718_ = l_Lean_trace_profiler;
v___x_4719_ = l_Lean_Option_get___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__1(v_options_4708_, v___x_4718_);
if (v___x_4719_ == 0)
{
lean_object* v___x_4720_; 
lean_dec_ref(v___f_4579_);
lean_inc_ref(v_code_4712_);
v___x_4720_ = l_Lean_Compiler_LCNF_UnreachableBranches_interpCode(v_code_4712_, v___x_4616_, v___y_4558_, v___y_4559_, v___y_4560_, v___y_4561_, v___y_4562_);
lean_dec_ref_known(v___x_4616_, 2);
v___y_4583_ = v___x_4720_;
goto v___jp_4582_;
}
else
{
lean_inc_ref(v_code_4712_);
v___y_4653_ = v___x_4714_;
v___y_4654_ = v___x_4717_;
v___y_4655_ = v_options_4708_;
v___y_4656_ = v_code_4712_;
v___y_4657_ = v___x_4715_;
goto v___jp_4652_;
}
}
else
{
lean_inc_ref(v_code_4712_);
v___y_4653_ = v___x_4714_;
v___y_4654_ = v___x_4717_;
v___y_4655_ = v_options_4708_;
v___y_4656_ = v_code_4712_;
v___y_4657_ = v___x_4715_;
goto v___jp_4652_;
}
}
}
else
{
lean_object* v___x_4721_; lean_object* v___x_4722_; 
lean_dec_ref(v___f_4579_);
v___x_4721_ = lean_box(1);
v___x_4722_ = l_Lean_Compiler_LCNF_UnreachableBranches_updateCurrFnSummary___redArg(v___x_4721_, v___x_4616_, v___y_4558_, v___y_4562_);
lean_dec_ref_known(v___x_4616_, 2);
v___y_4583_ = v___x_4722_;
goto v___jp_4582_;
}
}
}
else
{
lean_object* v_a_4735_; lean_object* v___x_4737_; uint8_t v_isShared_4738_; uint8_t v_isSharedCheck_4742_; 
lean_dec_ref(v___f_4579_);
lean_dec(v_a_4555_);
v_a_4735_ = lean_ctor_get(v___x_4580_, 0);
v_isSharedCheck_4742_ = !lean_is_exclusive(v___x_4580_);
if (v_isSharedCheck_4742_ == 0)
{
v___x_4737_ = v___x_4580_;
v_isShared_4738_ = v_isSharedCheck_4742_;
goto v_resetjp_4736_;
}
else
{
lean_inc(v_a_4735_);
lean_dec(v___x_4580_);
v___x_4737_ = lean_box(0);
v_isShared_4738_ = v_isSharedCheck_4742_;
goto v_resetjp_4736_;
}
v_resetjp_4736_:
{
lean_object* v___x_4740_; 
if (v_isShared_4738_ == 0)
{
v___x_4740_ = v___x_4737_;
goto v_reusejp_4739_;
}
else
{
lean_object* v_reuseFailAlloc_4741_; 
v_reuseFailAlloc_4741_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4741_, 0, v_a_4735_);
v___x_4740_ = v_reuseFailAlloc_4741_;
goto v_reusejp_4739_;
}
v_reusejp_4739_:
{
return v___x_4740_;
}
}
}
}
}
v___jp_4564_:
{
lean_object* v___x_4566_; lean_object* v___x_4567_; 
v___x_4566_ = lean_unsigned_to_nat(1u);
v___x_4567_ = lean_nat_add(v_a_4555_, v___x_4566_);
lean_dec(v_a_4555_);
lean_inc_ref(v_a_4565_);
v_a_4555_ = v___x_4567_;
v_b_4556_ = v_a_4565_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___boxed(lean_object* v_upperBound_4743_, lean_object* v___x_4744_, lean_object* v_a_4745_, lean_object* v_b_4746_, lean_object* v___y_4747_, lean_object* v___y_4748_, lean_object* v___y_4749_, lean_object* v___y_4750_, lean_object* v___y_4751_, lean_object* v___y_4752_, lean_object* v___y_4753_){
_start:
{
lean_object* v_res_4754_; 
v_res_4754_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg(v_upperBound_4743_, v___x_4744_, v_a_4745_, v_b_4746_, v___y_4747_, v___y_4748_, v___y_4749_, v___y_4750_, v___y_4751_, v___y_4752_);
lean_dec(v___y_4752_);
lean_dec_ref(v___y_4751_);
lean_dec(v___y_4750_);
lean_dec_ref(v___y_4749_);
lean_dec(v___y_4748_);
lean_dec_ref(v___y_4747_);
lean_dec_ref(v___x_4744_);
lean_dec(v_upperBound_4743_);
return v_res_4754_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_inferStep(lean_object* v_a_4755_, lean_object* v_a_4756_, lean_object* v_a_4757_, lean_object* v_a_4758_, lean_object* v_a_4759_, lean_object* v_a_4760_){
_start:
{
lean_object* v_decls_4762_; lean_object* v___x_4763_; lean_object* v___x_4764_; lean_object* v___x_4765_; lean_object* v___x_4766_; 
v_decls_4762_ = lean_ctor_get(v_a_4755_, 0);
v___x_4763_ = lean_array_get_size(v_decls_4762_);
v___x_4764_ = lean_unsigned_to_nat(0u);
v___x_4765_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__0));
v___x_4766_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg(v___x_4763_, v_decls_4762_, v___x_4764_, v___x_4765_, v_a_4755_, v_a_4756_, v_a_4757_, v_a_4758_, v_a_4759_, v_a_4760_);
if (lean_ptr_tag(v___x_4766_) == 0)
{
lean_object* v_a_4767_; lean_object* v___x_4769_; uint8_t v_isShared_4770_; uint8_t v_isSharedCheck_4781_; 
v_a_4767_ = lean_ctor_get(v___x_4766_, 0);
v_isSharedCheck_4781_ = !lean_is_exclusive(v___x_4766_);
if (v_isSharedCheck_4781_ == 0)
{
v___x_4769_ = v___x_4766_;
v_isShared_4770_ = v_isSharedCheck_4781_;
goto v_resetjp_4768_;
}
else
{
lean_inc(v_a_4767_);
lean_dec(v___x_4766_);
v___x_4769_ = lean_box(0);
v_isShared_4770_ = v_isSharedCheck_4781_;
goto v_resetjp_4768_;
}
v_resetjp_4768_:
{
lean_object* v_fst_4771_; 
v_fst_4771_ = lean_ctor_get(v_a_4767_, 0);
lean_inc(v_fst_4771_);
lean_dec(v_a_4767_);
if (!lean_is_scalar(v_fst_4771_))
{
lean_object* v_val_4777_; lean_object* v___x_4779_; 
v_val_4777_ = lean_ctor_get(v_fst_4771_, 0);
lean_inc(v_val_4777_);
lean_dec_ref_known(v_fst_4771_, 1);
if (v_isShared_4770_ == 0)
{
lean_ctor_set(v___x_4769_, 0, v_val_4777_);
v___x_4779_ = v___x_4769_;
goto v_reusejp_4778_;
}
else
{
lean_object* v_reuseFailAlloc_4780_; 
v_reuseFailAlloc_4780_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4780_, 0, v_val_4777_);
v___x_4779_ = v_reuseFailAlloc_4780_;
goto v_reusejp_4778_;
}
v_reusejp_4778_:
{
return v___x_4779_;
}
}
else
{
uint8_t v___x_4772_; lean_object* v___x_4773_; lean_object* v___x_4775_; 
v___x_4772_ = 0;
v___x_4773_ = lean_box(v___x_4772_);
if (v_isShared_4770_ == 0)
{
lean_ctor_set(v___x_4769_, 0, v___x_4773_);
v___x_4775_ = v___x_4769_;
goto v_reusejp_4774_;
}
else
{
lean_object* v_reuseFailAlloc_4776_; 
v_reuseFailAlloc_4776_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4776_, 0, v___x_4773_);
v___x_4775_ = v_reuseFailAlloc_4776_;
goto v_reusejp_4774_;
}
v_reusejp_4774_:
{
return v___x_4775_;
}
}
}
}
else
{
lean_object* v_a_4782_; lean_object* v___x_4784_; uint8_t v_isShared_4785_; uint8_t v_isSharedCheck_4789_; 
v_a_4782_ = lean_ctor_get(v___x_4766_, 0);
v_isSharedCheck_4789_ = !lean_is_exclusive(v___x_4766_);
if (v_isSharedCheck_4789_ == 0)
{
v___x_4784_ = v___x_4766_;
v_isShared_4785_ = v_isSharedCheck_4789_;
goto v_resetjp_4783_;
}
else
{
lean_inc(v_a_4782_);
lean_dec(v___x_4766_);
v___x_4784_ = lean_box(0);
v_isShared_4785_ = v_isSharedCheck_4789_;
goto v_resetjp_4783_;
}
v_resetjp_4783_:
{
lean_object* v___x_4787_; 
if (v_isShared_4785_ == 0)
{
v___x_4787_ = v___x_4784_;
goto v_reusejp_4786_;
}
else
{
lean_object* v_reuseFailAlloc_4788_; 
v_reuseFailAlloc_4788_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4788_, 0, v_a_4782_);
v___x_4787_ = v_reuseFailAlloc_4788_;
goto v_reusejp_4786_;
}
v_reusejp_4786_:
{
return v___x_4787_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_inferStep___boxed(lean_object* v_a_4790_, lean_object* v_a_4791_, lean_object* v_a_4792_, lean_object* v_a_4793_, lean_object* v_a_4794_, lean_object* v_a_4795_, lean_object* v_a_4796_){
_start:
{
lean_object* v_res_4797_; 
v_res_4797_ = l_Lean_Compiler_LCNF_UnreachableBranches_inferStep(v_a_4790_, v_a_4791_, v_a_4792_, v_a_4793_, v_a_4794_, v_a_4795_);
lean_dec(v_a_4795_);
lean_dec_ref(v_a_4794_);
lean_dec(v_a_4793_);
lean_dec_ref(v_a_4792_);
lean_dec(v_a_4791_);
lean_dec_ref(v_a_4790_);
return v_res_4797_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__3(lean_object* v_00_u03b1_4798_, lean_object* v_x_4799_, lean_object* v___y_4800_, lean_object* v___y_4801_, lean_object* v___y_4802_, lean_object* v___y_4803_, lean_object* v___y_4804_, lean_object* v___y_4805_){
_start:
{
lean_object* v___x_4807_; 
v___x_4807_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__3___redArg(v_x_4799_);
return v___x_4807_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__3___boxed(lean_object* v_00_u03b1_4808_, lean_object* v_x_4809_, lean_object* v___y_4810_, lean_object* v___y_4811_, lean_object* v___y_4812_, lean_object* v___y_4813_, lean_object* v___y_4814_, lean_object* v___y_4815_, lean_object* v___y_4816_){
_start:
{
lean_object* v_res_4817_; 
v_res_4817_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__3(v_00_u03b1_4808_, v_x_4809_, v___y_4810_, v___y_4811_, v___y_4812_, v___y_4813_, v___y_4814_, v___y_4815_);
lean_dec(v___y_4815_);
lean_dec_ref(v___y_4814_);
lean_dec(v___y_4813_);
lean_dec_ref(v___y_4812_);
lean_dec(v___y_4811_);
lean_dec_ref(v___y_4810_);
return v_res_4817_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3(lean_object* v_upperBound_4818_, lean_object* v___x_4819_, lean_object* v_inst_4820_, lean_object* v_R_4821_, lean_object* v_a_4822_, lean_object* v_b_4823_, lean_object* v_c_4824_, lean_object* v___y_4825_, lean_object* v___y_4826_, lean_object* v___y_4827_, lean_object* v___y_4828_, lean_object* v___y_4829_, lean_object* v___y_4830_){
_start:
{
lean_object* v___x_4832_; 
v___x_4832_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg(v_upperBound_4818_, v___x_4819_, v_a_4822_, v_b_4823_, v___y_4825_, v___y_4826_, v___y_4827_, v___y_4828_, v___y_4829_, v___y_4830_);
return v___x_4832_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___boxed(lean_object* v_upperBound_4833_, lean_object* v___x_4834_, lean_object* v_inst_4835_, lean_object* v_R_4836_, lean_object* v_a_4837_, lean_object* v_b_4838_, lean_object* v_c_4839_, lean_object* v___y_4840_, lean_object* v___y_4841_, lean_object* v___y_4842_, lean_object* v___y_4843_, lean_object* v___y_4844_, lean_object* v___y_4845_, lean_object* v___y_4846_){
_start:
{
lean_object* v_res_4847_; 
v_res_4847_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3(v_upperBound_4833_, v___x_4834_, v_inst_4835_, v_R_4836_, v_a_4837_, v_b_4838_, v_c_4839_, v___y_4840_, v___y_4841_, v___y_4842_, v___y_4843_, v___y_4844_, v___y_4845_);
lean_dec(v___y_4845_);
lean_dec_ref(v___y_4844_);
lean_dec(v___y_4843_);
lean_dec_ref(v___y_4842_);
lean_dec(v___y_4841_);
lean_dec_ref(v___y_4840_);
lean_dec_ref(v___x_4834_);
lean_dec(v_upperBound_4833_);
return v_res_4847_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2(lean_object* v_oldTraces_4848_, lean_object* v_data_4849_, lean_object* v_ref_4850_, lean_object* v_msg_4851_, lean_object* v___y_4852_, lean_object* v___y_4853_, lean_object* v___y_4854_, lean_object* v___y_4855_, lean_object* v___y_4856_, lean_object* v___y_4857_){
_start:
{
lean_object* v___x_4859_; 
v___x_4859_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg(v_oldTraces_4848_, v_data_4849_, v_ref_4850_, v_msg_4851_, v___y_4854_, v___y_4855_, v___y_4856_, v___y_4857_);
return v___x_4859_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___boxed(lean_object* v_oldTraces_4860_, lean_object* v_data_4861_, lean_object* v_ref_4862_, lean_object* v_msg_4863_, lean_object* v___y_4864_, lean_object* v___y_4865_, lean_object* v___y_4866_, lean_object* v___y_4867_, lean_object* v___y_4868_, lean_object* v___y_4869_, lean_object* v___y_4870_){
_start:
{
lean_object* v_res_4871_; 
v_res_4871_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2(v_oldTraces_4860_, v_data_4861_, v_ref_4862_, v_msg_4863_, v___y_4864_, v___y_4865_, v___y_4866_, v___y_4867_, v___y_4868_, v___y_4869_);
lean_dec(v___y_4869_);
lean_dec_ref(v___y_4868_);
lean_dec(v___y_4867_);
lean_dec_ref(v___y_4866_);
lean_dec(v___y_4865_);
lean_dec_ref(v___y_4864_);
return v_res_4871_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__1___redArg(lean_object* v_cls_4874_, lean_object* v_msg_4875_, lean_object* v___y_4876_, lean_object* v___y_4877_, lean_object* v___y_4878_, lean_object* v___y_4879_){
_start:
{
lean_object* v_ref_4881_; lean_object* v___x_4882_; lean_object* v_env_4883_; lean_object* v___x_4884_; lean_object* v___x_4885_; 
v_ref_4881_ = lean_ctor_get(v___y_4878_, 2);
v___x_4882_ = lean_st_ref_get(v___y_4879_);
v_env_4883_ = lean_ctor_get(v___x_4882_, 0);
lean_inc_ref(v_env_4883_);
lean_dec(v___x_4882_);
v___x_4884_ = lean_st_ref_get(v___y_4877_);
v___x_4885_ = l_Lean_Compiler_LCNF_getPurity___redArg(v___y_4876_);
if (lean_ptr_tag(v___x_4885_) == 0)
{
lean_object* v_a_4886_; lean_object* v___x_4888_; uint8_t v_isShared_4889_; uint8_t v_isSharedCheck_4945_; 
v_a_4886_ = lean_ctor_get(v___x_4885_, 0);
v_isSharedCheck_4945_ = !lean_is_exclusive(v___x_4885_);
if (v_isSharedCheck_4945_ == 0)
{
v___x_4888_ = v___x_4885_;
v_isShared_4889_ = v_isSharedCheck_4945_;
goto v_resetjp_4887_;
}
else
{
lean_inc(v_a_4886_);
lean_dec(v___x_4885_);
v___x_4888_ = lean_box(0);
v_isShared_4889_ = v_isSharedCheck_4945_;
goto v_resetjp_4887_;
}
v_resetjp_4887_:
{
lean_object* v_lctx_4890_; lean_object* v___x_4892_; uint8_t v_isShared_4893_; uint8_t v_isSharedCheck_4943_; 
v_lctx_4890_ = lean_ctor_get(v___x_4884_, 0);
v_isSharedCheck_4943_ = !lean_is_exclusive(v___x_4884_);
if (v_isSharedCheck_4943_ == 0)
{
lean_object* v_unused_4944_; 
v_unused_4944_ = lean_ctor_get(v___x_4884_, 1);
lean_dec(v_unused_4944_);
v___x_4892_ = v___x_4884_;
v_isShared_4893_ = v_isSharedCheck_4943_;
goto v_resetjp_4891_;
}
else
{
lean_inc(v_lctx_4890_);
lean_dec(v___x_4884_);
v___x_4892_ = lean_box(0);
v_isShared_4893_ = v_isSharedCheck_4943_;
goto v_resetjp_4891_;
}
v_resetjp_4891_:
{
uint8_t v___x_4894_; lean_object* v___x_4895_; lean_object* v___x_4896_; lean_object* v___x_4897_; lean_object* v___x_4898_; lean_object* v___x_4900_; 
v___x_4894_ = lean_unbox(v_a_4886_);
lean_dec(v_a_4886_);
v___x_4895_ = l_Lean_Compiler_LCNF_LCtx_toLocalContext(v_lctx_4890_, v___x_4894_);
lean_dec_ref(v_lctx_4890_);
v___x_4896_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_4878_);
v___x_4897_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg___closed__1);
v___x_4898_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_4898_, 0, v_env_4883_);
lean_ctor_set(v___x_4898_, 1, v___x_4897_);
lean_ctor_set(v___x_4898_, 2, v___x_4895_);
lean_ctor_set(v___x_4898_, 3, v___x_4896_);
if (v_isShared_4893_ == 0)
{
lean_ctor_set_tag(v___x_4892_, 4);
lean_ctor_set(v___x_4892_, 1, v_msg_4875_);
lean_ctor_set(v___x_4892_, 0, v___x_4898_);
v___x_4900_ = v___x_4892_;
goto v_reusejp_4899_;
}
else
{
lean_object* v_reuseFailAlloc_4942_; 
v_reuseFailAlloc_4942_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4942_, 0, v___x_4898_);
lean_ctor_set(v_reuseFailAlloc_4942_, 1, v_msg_4875_);
v___x_4900_ = v_reuseFailAlloc_4942_;
goto v_reusejp_4899_;
}
v_reusejp_4899_:
{
lean_object* v___x_4901_; lean_object* v_traceState_4902_; lean_object* v_env_4903_; lean_object* v_nextMacroScope_4904_; lean_object* v_ngen_4905_; lean_object* v_auxDeclNGen_4906_; lean_object* v_cache_4907_; lean_object* v_recordedDeps_4908_; lean_object* v_messages_4909_; lean_object* v_infoState_4910_; lean_object* v_snapshotTasks_4911_; lean_object* v___x_4913_; uint8_t v_isShared_4914_; uint8_t v_isSharedCheck_4941_; 
v___x_4901_ = lean_st_ref_take(v___y_4879_);
v_traceState_4902_ = lean_ctor_get(v___x_4901_, 4);
v_env_4903_ = lean_ctor_get(v___x_4901_, 0);
v_nextMacroScope_4904_ = lean_ctor_get(v___x_4901_, 1);
v_ngen_4905_ = lean_ctor_get(v___x_4901_, 2);
v_auxDeclNGen_4906_ = lean_ctor_get(v___x_4901_, 3);
v_cache_4907_ = lean_ctor_get(v___x_4901_, 5);
v_recordedDeps_4908_ = lean_ctor_get(v___x_4901_, 6);
v_messages_4909_ = lean_ctor_get(v___x_4901_, 7);
v_infoState_4910_ = lean_ctor_get(v___x_4901_, 8);
v_snapshotTasks_4911_ = lean_ctor_get(v___x_4901_, 9);
v_isSharedCheck_4941_ = !lean_is_exclusive(v___x_4901_);
if (v_isSharedCheck_4941_ == 0)
{
v___x_4913_ = v___x_4901_;
v_isShared_4914_ = v_isSharedCheck_4941_;
goto v_resetjp_4912_;
}
else
{
lean_inc(v_snapshotTasks_4911_);
lean_inc(v_infoState_4910_);
lean_inc(v_messages_4909_);
lean_inc(v_recordedDeps_4908_);
lean_inc(v_cache_4907_);
lean_inc(v_traceState_4902_);
lean_inc(v_auxDeclNGen_4906_);
lean_inc(v_ngen_4905_);
lean_inc(v_nextMacroScope_4904_);
lean_inc(v_env_4903_);
lean_dec(v___x_4901_);
v___x_4913_ = lean_box(0);
v_isShared_4914_ = v_isSharedCheck_4941_;
goto v_resetjp_4912_;
}
v_resetjp_4912_:
{
uint64_t v_tid_4915_; lean_object* v_traces_4916_; lean_object* v___x_4918_; uint8_t v_isShared_4919_; uint8_t v_isSharedCheck_4940_; 
v_tid_4915_ = lean_ctor_get_uint64(v_traceState_4902_, sizeof(void*)*1);
v_traces_4916_ = lean_ctor_get(v_traceState_4902_, 0);
v_isSharedCheck_4940_ = !lean_is_exclusive(v_traceState_4902_);
if (v_isSharedCheck_4940_ == 0)
{
v___x_4918_ = v_traceState_4902_;
v_isShared_4919_ = v_isSharedCheck_4940_;
goto v_resetjp_4917_;
}
else
{
lean_inc(v_traces_4916_);
lean_dec(v_traceState_4902_);
v___x_4918_ = lean_box(0);
v_isShared_4919_ = v_isSharedCheck_4940_;
goto v_resetjp_4917_;
}
v_resetjp_4917_:
{
lean_object* v___x_4920_; lean_object* v___x_4921_; double v___x_4922_; uint8_t v___x_4923_; lean_object* v___x_4924_; lean_object* v___x_4925_; lean_object* v___x_4926_; lean_object* v___x_4927_; lean_object* v___x_4928_; lean_object* v___x_4929_; lean_object* v___x_4931_; 
v___x_4920_ = lean_box(0);
v___x_4921_ = lean_box(0);
v___x_4922_ = lean_float_of_bits(0ULL);
v___x_4923_ = 0;
v___x_4924_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__3));
v___x_4925_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_4925_, 0, v_cls_4874_);
lean_ctor_set(v___x_4925_, 1, v___x_4921_);
lean_ctor_set(v___x_4925_, 2, v___x_4924_);
lean_ctor_set_float(v___x_4925_, sizeof(void*)*3, v___x_4922_);
lean_ctor_set_float(v___x_4925_, sizeof(void*)*3 + 8, v___x_4922_);
lean_ctor_set_uint8(v___x_4925_, sizeof(void*)*3 + 16, v___x_4923_);
v___x_4926_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__1___redArg___closed__0));
v___x_4927_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_4927_, 0, v___x_4925_);
lean_ctor_set(v___x_4927_, 1, v___x_4900_);
lean_ctor_set(v___x_4927_, 2, v___x_4926_);
lean_inc(v_ref_4881_);
v___x_4928_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4928_, 0, v_ref_4881_);
lean_ctor_set(v___x_4928_, 1, v___x_4927_);
v___x_4929_ = l_Lean_PersistentArray_push___redArg(v_traces_4916_, v___x_4928_);
if (v_isShared_4919_ == 0)
{
lean_ctor_set(v___x_4918_, 0, v___x_4929_);
v___x_4931_ = v___x_4918_;
goto v_reusejp_4930_;
}
else
{
lean_object* v_reuseFailAlloc_4939_; 
v_reuseFailAlloc_4939_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_4939_, 0, v___x_4929_);
lean_ctor_set_uint64(v_reuseFailAlloc_4939_, sizeof(void*)*1, v_tid_4915_);
v___x_4931_ = v_reuseFailAlloc_4939_;
goto v_reusejp_4930_;
}
v_reusejp_4930_:
{
lean_object* v___x_4933_; 
if (v_isShared_4914_ == 0)
{
lean_ctor_set(v___x_4913_, 4, v___x_4931_);
v___x_4933_ = v___x_4913_;
goto v_reusejp_4932_;
}
else
{
lean_object* v_reuseFailAlloc_4938_; 
v_reuseFailAlloc_4938_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4938_, 0, v_env_4903_);
lean_ctor_set(v_reuseFailAlloc_4938_, 1, v_nextMacroScope_4904_);
lean_ctor_set(v_reuseFailAlloc_4938_, 2, v_ngen_4905_);
lean_ctor_set(v_reuseFailAlloc_4938_, 3, v_auxDeclNGen_4906_);
lean_ctor_set(v_reuseFailAlloc_4938_, 4, v___x_4931_);
lean_ctor_set(v_reuseFailAlloc_4938_, 5, v_cache_4907_);
lean_ctor_set(v_reuseFailAlloc_4938_, 6, v_recordedDeps_4908_);
lean_ctor_set(v_reuseFailAlloc_4938_, 7, v_messages_4909_);
lean_ctor_set(v_reuseFailAlloc_4938_, 8, v_infoState_4910_);
lean_ctor_set(v_reuseFailAlloc_4938_, 9, v_snapshotTasks_4911_);
v___x_4933_ = v_reuseFailAlloc_4938_;
goto v_reusejp_4932_;
}
v_reusejp_4932_:
{
lean_object* v___x_4934_; lean_object* v___x_4936_; 
v___x_4934_ = lean_st_ref_put(v___y_4879_, v___x_4933_);
if (v_isShared_4889_ == 0)
{
lean_ctor_set(v___x_4888_, 0, v___x_4920_);
v___x_4936_ = v___x_4888_;
goto v_reusejp_4935_;
}
else
{
lean_object* v_reuseFailAlloc_4937_; 
v_reuseFailAlloc_4937_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4937_, 0, v___x_4920_);
v___x_4936_ = v_reuseFailAlloc_4937_;
goto v_reusejp_4935_;
}
v_reusejp_4935_:
{
return v___x_4936_;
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
lean_object* v_a_4946_; lean_object* v___x_4948_; uint8_t v_isShared_4949_; uint8_t v_isSharedCheck_4953_; 
lean_dec(v___x_4884_);
lean_dec_ref(v_env_4883_);
lean_dec_ref(v_msg_4875_);
lean_dec(v_cls_4874_);
v_a_4946_ = lean_ctor_get(v___x_4885_, 0);
v_isSharedCheck_4953_ = !lean_is_exclusive(v___x_4885_);
if (v_isSharedCheck_4953_ == 0)
{
v___x_4948_ = v___x_4885_;
v_isShared_4949_ = v_isSharedCheck_4953_;
goto v_resetjp_4947_;
}
else
{
lean_inc(v_a_4946_);
lean_dec(v___x_4885_);
v___x_4948_ = lean_box(0);
v_isShared_4949_ = v_isSharedCheck_4953_;
goto v_resetjp_4947_;
}
v_resetjp_4947_:
{
lean_object* v___x_4951_; 
if (v_isShared_4949_ == 0)
{
v___x_4951_ = v___x_4948_;
goto v_reusejp_4950_;
}
else
{
lean_object* v_reuseFailAlloc_4952_; 
v_reuseFailAlloc_4952_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4952_, 0, v_a_4946_);
v___x_4951_ = v_reuseFailAlloc_4952_;
goto v_reusejp_4950_;
}
v_reusejp_4950_:
{
return v___x_4951_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__1___redArg___boxed(lean_object* v_cls_4954_, lean_object* v_msg_4955_, lean_object* v___y_4956_, lean_object* v___y_4957_, lean_object* v___y_4958_, lean_object* v___y_4959_, lean_object* v___y_4960_){
_start:
{
lean_object* v_res_4961_; 
v_res_4961_ = l_Lean_addTrace___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__1___redArg(v_cls_4954_, v_msg_4955_, v___y_4956_, v___y_4957_, v___y_4958_, v___y_4959_);
lean_dec(v___y_4959_);
lean_dec_ref(v___y_4958_);
lean_dec(v___y_4957_);
lean_dec_ref(v___y_4956_);
return v_res_4961_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__1(lean_object* v_cls_4962_, lean_object* v_msg_4963_, lean_object* v___y_4964_, lean_object* v___y_4965_, lean_object* v___y_4966_, lean_object* v___y_4967_, lean_object* v___y_4968_, lean_object* v___y_4969_){
_start:
{
lean_object* v___x_4971_; 
v___x_4971_ = l_Lean_addTrace___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__1___redArg(v_cls_4962_, v_msg_4963_, v___y_4966_, v___y_4967_, v___y_4968_, v___y_4969_);
return v___x_4971_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__1___boxed(lean_object* v_cls_4972_, lean_object* v_msg_4973_, lean_object* v___y_4974_, lean_object* v___y_4975_, lean_object* v___y_4976_, lean_object* v___y_4977_, lean_object* v___y_4978_, lean_object* v___y_4979_, lean_object* v___y_4980_){
_start:
{
lean_object* v_res_4981_; 
v_res_4981_ = l_Lean_addTrace___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__1(v_cls_4972_, v_msg_4973_, v___y_4974_, v___y_4975_, v___y_4976_, v___y_4977_, v___y_4978_, v___y_4979_);
lean_dec(v___y_4979_);
lean_dec_ref(v___y_4978_);
lean_dec(v___y_4977_);
lean_dec_ref(v___y_4976_);
lean_dec(v___y_4975_);
lean_dec_ref(v___y_4974_);
return v_res_4981_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__0___closed__0(void){
_start:
{
lean_object* v___x_4982_; lean_object* v___x_4983_; lean_object* v___x_4984_; 
v___x_4982_ = lean_box(0);
v___x_4983_ = lean_unsigned_to_nat(16u);
v___x_4984_ = lean_mk_array(v___x_4983_, v___x_4982_);
return v___x_4984_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__0___closed__1(void){
_start:
{
lean_object* v___x_4985_; lean_object* v___x_4986_; lean_object* v___x_4987_; 
v___x_4985_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__0___closed__0, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__0___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__0___closed__0);
v___x_4986_ = lean_unsigned_to_nat(0u);
v___x_4987_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4987_, 0, v___x_4986_);
lean_ctor_set(v___x_4987_, 1, v___x_4985_);
return v___x_4987_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__0(size_t v_sz_4988_, size_t v_i_4989_, lean_object* v_bs_4990_){
_start:
{
uint8_t v___x_4991_; 
v___x_4991_ = lean_usize_dec_lt(v_i_4989_, v_sz_4988_);
if (v___x_4991_ == 0)
{
return v_bs_4990_;
}
else
{
lean_object* v___x_4992_; lean_object* v_bs_x27_4993_; lean_object* v___x_4994_; size_t v___x_4995_; size_t v___x_4996_; lean_object* v___x_4997_; 
v___x_4992_ = lean_unsigned_to_nat(0u);
v_bs_x27_4993_ = lean_array_uset(v_bs_4990_, v_i_4989_, v___x_4992_);
v___x_4994_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__0___closed__1, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__0___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__0___closed__1);
v___x_4995_ = ((size_t)1ULL);
v___x_4996_ = lean_usize_add(v_i_4989_, v___x_4995_);
v___x_4997_ = lean_array_uset(v_bs_x27_4993_, v_i_4989_, v___x_4994_);
v_i_4989_ = v___x_4996_;
v_bs_4990_ = v___x_4997_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__0___boxed(lean_object* v_sz_4999_, lean_object* v_i_5000_, lean_object* v_bs_5001_){
_start:
{
size_t v_sz_boxed_5002_; size_t v_i_boxed_5003_; lean_object* v_res_5004_; 
v_sz_boxed_5002_ = lean_unbox_usize(v_sz_4999_);
lean_dec(v_sz_4999_);
v_i_boxed_5003_ = lean_unbox_usize(v_i_5000_);
lean_dec(v_i_5000_);
v_res_5004_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__0(v_sz_boxed_5002_, v_i_boxed_5003_, v_bs_5001_);
return v_res_5004_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_UnreachableBranches_inferMain___closed__1(void){
_start:
{
lean_object* v___x_5006_; lean_object* v___x_5007_; 
v___x_5006_ = ((lean_object*)(l_Lean_Compiler_LCNF_UnreachableBranches_inferMain___closed__0));
v___x_5007_ = l_Lean_stringToMessageData(v___x_5006_);
return v___x_5007_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_UnreachableBranches_inferMain___closed__3(void){
_start:
{
lean_object* v___x_5009_; lean_object* v___x_5010_; 
v___x_5009_ = ((lean_object*)(l_Lean_Compiler_LCNF_UnreachableBranches_inferMain___closed__2));
v___x_5010_ = l_Lean_stringToMessageData(v___x_5009_);
return v___x_5010_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_inferMain(lean_object* v_n_5011_, lean_object* v_a_5012_, lean_object* v_a_5013_, lean_object* v_a_5014_, lean_object* v_a_5015_, lean_object* v_a_5016_, lean_object* v_a_5017_){
_start:
{
lean_object* v___x_5022_; lean_object* v_decls_5023_; lean_object* v_funVals_5024_; lean_object* v___x_5026_; uint8_t v_isShared_5027_; uint8_t v_isSharedCheck_5064_; 
v___x_5022_ = lean_st_ref_take(v_a_5013_);
v_decls_5023_ = lean_ctor_get(v_a_5012_, 0);
v_funVals_5024_ = lean_ctor_get(v___x_5022_, 1);
v_isSharedCheck_5064_ = !lean_is_exclusive(v___x_5022_);
if (v_isSharedCheck_5064_ == 0)
{
lean_object* v_unused_5065_; 
v_unused_5065_ = lean_ctor_get(v___x_5022_, 0);
lean_dec(v_unused_5065_);
v___x_5026_ = v___x_5022_;
v_isShared_5027_ = v_isSharedCheck_5064_;
goto v_resetjp_5025_;
}
else
{
lean_inc(v_funVals_5024_);
lean_dec(v___x_5022_);
v___x_5026_ = lean_box(0);
v_isShared_5027_ = v_isSharedCheck_5064_;
goto v_resetjp_5025_;
}
v___jp_5019_:
{
lean_object* v___x_5020_; lean_object* v___x_5021_; 
v___x_5020_ = lean_box(0);
v___x_5021_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5021_, 0, v___x_5020_);
return v___x_5021_;
}
v_resetjp_5025_:
{
size_t v_sz_5028_; size_t v___x_5029_; lean_object* v___x_5030_; lean_object* v___x_5032_; 
v_sz_5028_ = lean_array_size(v_decls_5023_);
v___x_5029_ = ((size_t)0ULL);
lean_inc_ref(v_decls_5023_);
v___x_5030_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__0(v_sz_5028_, v___x_5029_, v_decls_5023_);
if (v_isShared_5027_ == 0)
{
lean_ctor_set(v___x_5026_, 0, v___x_5030_);
v___x_5032_ = v___x_5026_;
goto v_reusejp_5031_;
}
else
{
lean_object* v_reuseFailAlloc_5063_; 
v_reuseFailAlloc_5063_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5063_, 0, v___x_5030_);
lean_ctor_set(v_reuseFailAlloc_5063_, 1, v_funVals_5024_);
v___x_5032_ = v_reuseFailAlloc_5063_;
goto v_reusejp_5031_;
}
v_reusejp_5031_:
{
lean_object* v___x_5033_; lean_object* v___x_5034_; 
v___x_5033_ = lean_st_ref_put(v_a_5013_, v___x_5032_);
v___x_5034_ = l_Lean_Compiler_LCNF_UnreachableBranches_inferStep(v_a_5012_, v_a_5013_, v_a_5014_, v_a_5015_, v_a_5016_, v_a_5017_);
if (lean_ptr_tag(v___x_5034_) == 0)
{
lean_object* v_a_5035_; uint8_t v___x_5036_; 
v_a_5035_ = lean_ctor_get(v___x_5034_, 0);
lean_inc(v_a_5035_);
lean_dec_ref_known(v___x_5034_, 1);
v___x_5036_ = lean_unbox(v_a_5035_);
lean_dec(v_a_5035_);
if (v___x_5036_ == 0)
{
lean_object* v_toCold_5037_; lean_object* v_options_5038_; uint8_t v_hasTrace_5039_; 
v_toCold_5037_ = lean_ctor_get(v_a_5016_, 0);
v_options_5038_ = lean_ctor_get(v_toCold_5037_, 2);
v_hasTrace_5039_ = lean_ctor_get_uint8(v_options_5038_, sizeof(void*)*1);
if (v_hasTrace_5039_ == 0)
{
lean_dec(v_n_5011_);
goto v___jp_5019_;
}
else
{
lean_object* v_inheritedTraceOptions_5040_; lean_object* v___x_5041_; lean_object* v___x_5042_; uint8_t v___x_5043_; 
v_inheritedTraceOptions_5040_ = lean_ctor_get(v_toCold_5037_, 11);
v___x_5041_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__2));
v___x_5042_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__6, &l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__6_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__6);
v___x_5043_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_5040_, v_options_5038_, v___x_5042_);
if (v___x_5043_ == 0)
{
lean_dec(v_n_5011_);
goto v___jp_5019_;
}
else
{
lean_object* v___x_5044_; lean_object* v___x_5045_; lean_object* v___x_5046_; lean_object* v___x_5047_; lean_object* v___x_5048_; lean_object* v___x_5049_; lean_object* v___x_5050_; lean_object* v___x_5051_; 
v___x_5044_ = lean_obj_once(&l_Lean_Compiler_LCNF_UnreachableBranches_inferMain___closed__1, &l_Lean_Compiler_LCNF_UnreachableBranches_inferMain___closed__1_once, _init_l_Lean_Compiler_LCNF_UnreachableBranches_inferMain___closed__1);
v___x_5045_ = l_Nat_reprFast(v_n_5011_);
lean_dec(v_n_5011_);
v___x_5046_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_5046_, 0, v___x_5045_);
v___x_5047_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5047_, 0, v___x_5046_);
v___x_5048_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5048_, 0, v___x_5044_);
lean_ctor_set(v___x_5048_, 1, v___x_5047_);
v___x_5049_ = lean_obj_once(&l_Lean_Compiler_LCNF_UnreachableBranches_inferMain___closed__3, &l_Lean_Compiler_LCNF_UnreachableBranches_inferMain___closed__3_once, _init_l_Lean_Compiler_LCNF_UnreachableBranches_inferMain___closed__3);
v___x_5050_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5050_, 0, v___x_5048_);
lean_ctor_set(v___x_5050_, 1, v___x_5049_);
v___x_5051_ = l_Lean_addTrace___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__1___redArg(v___x_5041_, v___x_5050_, v_a_5014_, v_a_5015_, v_a_5016_, v_a_5017_);
if (lean_ptr_tag(v___x_5051_) == 0)
{
lean_dec_ref_known(v___x_5051_, 1);
goto v___jp_5019_;
}
else
{
return v___x_5051_;
}
}
}
}
else
{
lean_object* v___x_5052_; lean_object* v___x_5053_; 
v___x_5052_ = lean_unsigned_to_nat(1u);
v___x_5053_ = lean_nat_add(v_n_5011_, v___x_5052_);
lean_dec(v_n_5011_);
v_n_5011_ = v___x_5053_;
goto _start;
}
}
else
{
lean_object* v_a_5055_; lean_object* v___x_5057_; uint8_t v_isShared_5058_; uint8_t v_isSharedCheck_5062_; 
lean_dec(v_n_5011_);
v_a_5055_ = lean_ctor_get(v___x_5034_, 0);
v_isSharedCheck_5062_ = !lean_is_exclusive(v___x_5034_);
if (v_isSharedCheck_5062_ == 0)
{
v___x_5057_ = v___x_5034_;
v_isShared_5058_ = v_isSharedCheck_5062_;
goto v_resetjp_5056_;
}
else
{
lean_inc(v_a_5055_);
lean_dec(v___x_5034_);
v___x_5057_ = lean_box(0);
v_isShared_5058_ = v_isSharedCheck_5062_;
goto v_resetjp_5056_;
}
v_resetjp_5056_:
{
lean_object* v___x_5060_; 
if (v_isShared_5058_ == 0)
{
v___x_5060_ = v___x_5057_;
goto v_reusejp_5059_;
}
else
{
lean_object* v_reuseFailAlloc_5061_; 
v_reuseFailAlloc_5061_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5061_, 0, v_a_5055_);
v___x_5060_ = v_reuseFailAlloc_5061_;
goto v_reusejp_5059_;
}
v_reusejp_5059_:
{
return v___x_5060_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_inferMain___boxed(lean_object* v_n_5066_, lean_object* v_a_5067_, lean_object* v_a_5068_, lean_object* v_a_5069_, lean_object* v_a_5070_, lean_object* v_a_5071_, lean_object* v_a_5072_, lean_object* v_a_5073_){
_start:
{
lean_object* v_res_5074_; 
v_res_5074_ = l_Lean_Compiler_LCNF_UnreachableBranches_inferMain(v_n_5066_, v_a_5067_, v_a_5068_, v_a_5069_, v_a_5070_, v_a_5071_, v_a_5072_);
lean_dec(v_a_5072_);
lean_dec_ref(v_a_5071_);
lean_dec(v_a_5070_);
lean_dec_ref(v_a_5069_);
lean_dec(v_a_5068_);
lean_dec_ref(v_a_5067_);
return v_res_5074_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__0___closed__0(void){
_start:
{
lean_object* v___x_5075_; 
v___x_5075_ = l_Lean_Compiler_LCNF_instInhabitedCode_default__1___redArg();
return v___x_5075_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__0(lean_object* v_msg_5076_){
_start:
{
lean_object* v___x_5077_; lean_object* v___x_5078_; 
v___x_5077_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__0___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__0___closed__0);
v___x_5078_ = lean_panic_fn_borrowed(v___x_5077_, v_msg_5076_);
return v___x_5078_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__2(lean_object* v_cls_5079_, lean_object* v_msg_5080_, lean_object* v___y_5081_, lean_object* v___y_5082_, lean_object* v___y_5083_, lean_object* v___y_5084_){
_start:
{
lean_object* v_ref_5086_; lean_object* v___x_5087_; lean_object* v_env_5088_; lean_object* v___x_5089_; lean_object* v___x_5090_; 
v_ref_5086_ = lean_ctor_get(v___y_5083_, 2);
v___x_5087_ = lean_st_ref_get(v___y_5084_);
v_env_5088_ = lean_ctor_get(v___x_5087_, 0);
lean_inc_ref(v_env_5088_);
lean_dec(v___x_5087_);
v___x_5089_ = lean_st_ref_get(v___y_5082_);
v___x_5090_ = l_Lean_Compiler_LCNF_getPurity___redArg(v___y_5081_);
if (lean_ptr_tag(v___x_5090_) == 0)
{
lean_object* v_a_5091_; lean_object* v___x_5093_; uint8_t v_isShared_5094_; uint8_t v_isSharedCheck_5150_; 
v_a_5091_ = lean_ctor_get(v___x_5090_, 0);
v_isSharedCheck_5150_ = !lean_is_exclusive(v___x_5090_);
if (v_isSharedCheck_5150_ == 0)
{
v___x_5093_ = v___x_5090_;
v_isShared_5094_ = v_isSharedCheck_5150_;
goto v_resetjp_5092_;
}
else
{
lean_inc(v_a_5091_);
lean_dec(v___x_5090_);
v___x_5093_ = lean_box(0);
v_isShared_5094_ = v_isSharedCheck_5150_;
goto v_resetjp_5092_;
}
v_resetjp_5092_:
{
lean_object* v_lctx_5095_; lean_object* v___x_5097_; uint8_t v_isShared_5098_; uint8_t v_isSharedCheck_5148_; 
v_lctx_5095_ = lean_ctor_get(v___x_5089_, 0);
v_isSharedCheck_5148_ = !lean_is_exclusive(v___x_5089_);
if (v_isSharedCheck_5148_ == 0)
{
lean_object* v_unused_5149_; 
v_unused_5149_ = lean_ctor_get(v___x_5089_, 1);
lean_dec(v_unused_5149_);
v___x_5097_ = v___x_5089_;
v_isShared_5098_ = v_isSharedCheck_5148_;
goto v_resetjp_5096_;
}
else
{
lean_inc(v_lctx_5095_);
lean_dec(v___x_5089_);
v___x_5097_ = lean_box(0);
v_isShared_5098_ = v_isSharedCheck_5148_;
goto v_resetjp_5096_;
}
v_resetjp_5096_:
{
uint8_t v___x_5099_; lean_object* v___x_5100_; lean_object* v___x_5101_; lean_object* v___x_5102_; lean_object* v___x_5103_; lean_object* v___x_5105_; 
v___x_5099_ = lean_unbox(v_a_5091_);
lean_dec(v_a_5091_);
v___x_5100_ = l_Lean_Compiler_LCNF_LCtx_toLocalContext(v_lctx_5095_, v___x_5099_);
lean_dec_ref(v_lctx_5095_);
v___x_5101_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_5083_);
v___x_5102_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg___closed__1);
v___x_5103_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_5103_, 0, v_env_5088_);
lean_ctor_set(v___x_5103_, 1, v___x_5102_);
lean_ctor_set(v___x_5103_, 2, v___x_5100_);
lean_ctor_set(v___x_5103_, 3, v___x_5101_);
if (v_isShared_5098_ == 0)
{
lean_ctor_set_tag(v___x_5097_, 4);
lean_ctor_set(v___x_5097_, 1, v_msg_5080_);
lean_ctor_set(v___x_5097_, 0, v___x_5103_);
v___x_5105_ = v___x_5097_;
goto v_reusejp_5104_;
}
else
{
lean_object* v_reuseFailAlloc_5147_; 
v_reuseFailAlloc_5147_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5147_, 0, v___x_5103_);
lean_ctor_set(v_reuseFailAlloc_5147_, 1, v_msg_5080_);
v___x_5105_ = v_reuseFailAlloc_5147_;
goto v_reusejp_5104_;
}
v_reusejp_5104_:
{
lean_object* v___x_5106_; lean_object* v_traceState_5107_; lean_object* v_env_5108_; lean_object* v_nextMacroScope_5109_; lean_object* v_ngen_5110_; lean_object* v_auxDeclNGen_5111_; lean_object* v_cache_5112_; lean_object* v_recordedDeps_5113_; lean_object* v_messages_5114_; lean_object* v_infoState_5115_; lean_object* v_snapshotTasks_5116_; lean_object* v___x_5118_; uint8_t v_isShared_5119_; uint8_t v_isSharedCheck_5146_; 
v___x_5106_ = lean_st_ref_take(v___y_5084_);
v_traceState_5107_ = lean_ctor_get(v___x_5106_, 4);
v_env_5108_ = lean_ctor_get(v___x_5106_, 0);
v_nextMacroScope_5109_ = lean_ctor_get(v___x_5106_, 1);
v_ngen_5110_ = lean_ctor_get(v___x_5106_, 2);
v_auxDeclNGen_5111_ = lean_ctor_get(v___x_5106_, 3);
v_cache_5112_ = lean_ctor_get(v___x_5106_, 5);
v_recordedDeps_5113_ = lean_ctor_get(v___x_5106_, 6);
v_messages_5114_ = lean_ctor_get(v___x_5106_, 7);
v_infoState_5115_ = lean_ctor_get(v___x_5106_, 8);
v_snapshotTasks_5116_ = lean_ctor_get(v___x_5106_, 9);
v_isSharedCheck_5146_ = !lean_is_exclusive(v___x_5106_);
if (v_isSharedCheck_5146_ == 0)
{
v___x_5118_ = v___x_5106_;
v_isShared_5119_ = v_isSharedCheck_5146_;
goto v_resetjp_5117_;
}
else
{
lean_inc(v_snapshotTasks_5116_);
lean_inc(v_infoState_5115_);
lean_inc(v_messages_5114_);
lean_inc(v_recordedDeps_5113_);
lean_inc(v_cache_5112_);
lean_inc(v_traceState_5107_);
lean_inc(v_auxDeclNGen_5111_);
lean_inc(v_ngen_5110_);
lean_inc(v_nextMacroScope_5109_);
lean_inc(v_env_5108_);
lean_dec(v___x_5106_);
v___x_5118_ = lean_box(0);
v_isShared_5119_ = v_isSharedCheck_5146_;
goto v_resetjp_5117_;
}
v_resetjp_5117_:
{
uint64_t v_tid_5120_; lean_object* v_traces_5121_; lean_object* v___x_5123_; uint8_t v_isShared_5124_; uint8_t v_isSharedCheck_5145_; 
v_tid_5120_ = lean_ctor_get_uint64(v_traceState_5107_, sizeof(void*)*1);
v_traces_5121_ = lean_ctor_get(v_traceState_5107_, 0);
v_isSharedCheck_5145_ = !lean_is_exclusive(v_traceState_5107_);
if (v_isSharedCheck_5145_ == 0)
{
v___x_5123_ = v_traceState_5107_;
v_isShared_5124_ = v_isSharedCheck_5145_;
goto v_resetjp_5122_;
}
else
{
lean_inc(v_traces_5121_);
lean_dec(v_traceState_5107_);
v___x_5123_ = lean_box(0);
v_isShared_5124_ = v_isSharedCheck_5145_;
goto v_resetjp_5122_;
}
v_resetjp_5122_:
{
lean_object* v___x_5125_; lean_object* v___x_5126_; double v___x_5127_; uint8_t v___x_5128_; lean_object* v___x_5129_; lean_object* v___x_5130_; lean_object* v___x_5131_; lean_object* v___x_5132_; lean_object* v___x_5133_; lean_object* v___x_5134_; lean_object* v___x_5136_; 
v___x_5125_ = lean_box(0);
v___x_5126_ = lean_box(0);
v___x_5127_ = lean_float_of_bits(0ULL);
v___x_5128_ = 0;
v___x_5129_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__3));
v___x_5130_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_5130_, 0, v_cls_5079_);
lean_ctor_set(v___x_5130_, 1, v___x_5126_);
lean_ctor_set(v___x_5130_, 2, v___x_5129_);
lean_ctor_set_float(v___x_5130_, sizeof(void*)*3, v___x_5127_);
lean_ctor_set_float(v___x_5130_, sizeof(void*)*3 + 8, v___x_5127_);
lean_ctor_set_uint8(v___x_5130_, sizeof(void*)*3 + 16, v___x_5128_);
v___x_5131_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__1___redArg___closed__0));
v___x_5132_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_5132_, 0, v___x_5130_);
lean_ctor_set(v___x_5132_, 1, v___x_5105_);
lean_ctor_set(v___x_5132_, 2, v___x_5131_);
lean_inc(v_ref_5086_);
v___x_5133_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5133_, 0, v_ref_5086_);
lean_ctor_set(v___x_5133_, 1, v___x_5132_);
v___x_5134_ = l_Lean_PersistentArray_push___redArg(v_traces_5121_, v___x_5133_);
if (v_isShared_5124_ == 0)
{
lean_ctor_set(v___x_5123_, 0, v___x_5134_);
v___x_5136_ = v___x_5123_;
goto v_reusejp_5135_;
}
else
{
lean_object* v_reuseFailAlloc_5144_; 
v_reuseFailAlloc_5144_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_5144_, 0, v___x_5134_);
lean_ctor_set_uint64(v_reuseFailAlloc_5144_, sizeof(void*)*1, v_tid_5120_);
v___x_5136_ = v_reuseFailAlloc_5144_;
goto v_reusejp_5135_;
}
v_reusejp_5135_:
{
lean_object* v___x_5138_; 
if (v_isShared_5119_ == 0)
{
lean_ctor_set(v___x_5118_, 4, v___x_5136_);
v___x_5138_ = v___x_5118_;
goto v_reusejp_5137_;
}
else
{
lean_object* v_reuseFailAlloc_5143_; 
v_reuseFailAlloc_5143_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_5143_, 0, v_env_5108_);
lean_ctor_set(v_reuseFailAlloc_5143_, 1, v_nextMacroScope_5109_);
lean_ctor_set(v_reuseFailAlloc_5143_, 2, v_ngen_5110_);
lean_ctor_set(v_reuseFailAlloc_5143_, 3, v_auxDeclNGen_5111_);
lean_ctor_set(v_reuseFailAlloc_5143_, 4, v___x_5136_);
lean_ctor_set(v_reuseFailAlloc_5143_, 5, v_cache_5112_);
lean_ctor_set(v_reuseFailAlloc_5143_, 6, v_recordedDeps_5113_);
lean_ctor_set(v_reuseFailAlloc_5143_, 7, v_messages_5114_);
lean_ctor_set(v_reuseFailAlloc_5143_, 8, v_infoState_5115_);
lean_ctor_set(v_reuseFailAlloc_5143_, 9, v_snapshotTasks_5116_);
v___x_5138_ = v_reuseFailAlloc_5143_;
goto v_reusejp_5137_;
}
v_reusejp_5137_:
{
lean_object* v___x_5139_; lean_object* v___x_5141_; 
v___x_5139_ = lean_st_ref_put(v___y_5084_, v___x_5138_);
if (v_isShared_5094_ == 0)
{
lean_ctor_set(v___x_5093_, 0, v___x_5125_);
v___x_5141_ = v___x_5093_;
goto v_reusejp_5140_;
}
else
{
lean_object* v_reuseFailAlloc_5142_; 
v_reuseFailAlloc_5142_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5142_, 0, v___x_5125_);
v___x_5141_ = v_reuseFailAlloc_5142_;
goto v_reusejp_5140_;
}
v_reusejp_5140_:
{
return v___x_5141_;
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
lean_object* v_a_5151_; lean_object* v___x_5153_; uint8_t v_isShared_5154_; uint8_t v_isSharedCheck_5158_; 
lean_dec(v___x_5089_);
lean_dec_ref(v_env_5088_);
lean_dec_ref(v_msg_5080_);
lean_dec(v_cls_5079_);
v_a_5151_ = lean_ctor_get(v___x_5090_, 0);
v_isSharedCheck_5158_ = !lean_is_exclusive(v___x_5090_);
if (v_isSharedCheck_5158_ == 0)
{
v___x_5153_ = v___x_5090_;
v_isShared_5154_ = v_isSharedCheck_5158_;
goto v_resetjp_5152_;
}
else
{
lean_inc(v_a_5151_);
lean_dec(v___x_5090_);
v___x_5153_ = lean_box(0);
v_isShared_5154_ = v_isSharedCheck_5158_;
goto v_resetjp_5152_;
}
v_resetjp_5152_:
{
lean_object* v___x_5156_; 
if (v_isShared_5154_ == 0)
{
v___x_5156_ = v___x_5153_;
goto v_reusejp_5155_;
}
else
{
lean_object* v_reuseFailAlloc_5157_; 
v_reuseFailAlloc_5157_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5157_, 0, v_a_5151_);
v___x_5156_ = v_reuseFailAlloc_5157_;
goto v_reusejp_5155_;
}
v_reusejp_5155_:
{
return v___x_5156_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__2___boxed(lean_object* v_cls_5159_, lean_object* v_msg_5160_, lean_object* v___y_5161_, lean_object* v___y_5162_, lean_object* v___y_5163_, lean_object* v___y_5164_, lean_object* v___y_5165_){
_start:
{
lean_object* v_res_5166_; 
v_res_5166_ = l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__2(v_cls_5159_, v_msg_5160_, v___y_5161_, v___y_5162_, v___y_5163_, v___y_5164_);
lean_dec(v___y_5164_);
lean_dec_ref(v___y_5163_);
lean_dec(v___y_5162_);
lean_dec_ref(v___y_5161_);
return v_res_5166_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__4___redArg(lean_object* v_as_5167_, size_t v_i_5168_, size_t v_stop_5169_, lean_object* v_b_5170_){
_start:
{
uint8_t v___x_5172_; 
v___x_5172_ = lean_usize_dec_eq(v_i_5168_, v_stop_5169_);
if (v___x_5172_ == 0)
{
lean_object* v_fst_5173_; lean_object* v_snd_5174_; lean_object* v___x_5175_; lean_object* v_snd_5176_; lean_object* v_fst_5177_; lean_object* v_fst_5178_; lean_object* v_snd_5179_; lean_object* v___x_5181_; uint8_t v_isShared_5182_; uint8_t v_isSharedCheck_5193_; 
v_fst_5173_ = lean_ctor_get(v_b_5170_, 0);
lean_inc(v_fst_5173_);
v_snd_5174_ = lean_ctor_get(v_b_5170_, 1);
lean_inc(v_snd_5174_);
lean_dec_ref(v_b_5170_);
v___x_5175_ = lean_array_uget_borrowed(v_as_5167_, v_i_5168_);
v_snd_5176_ = lean_ctor_get(v___x_5175_, 1);
lean_inc(v_snd_5176_);
v_fst_5177_ = lean_ctor_get(v___x_5175_, 0);
v_fst_5178_ = lean_ctor_get(v_snd_5176_, 0);
v_snd_5179_ = lean_ctor_get(v_snd_5176_, 1);
v_isSharedCheck_5193_ = !lean_is_exclusive(v_snd_5176_);
if (v_isSharedCheck_5193_ == 0)
{
v___x_5181_ = v_snd_5176_;
v_isShared_5182_ = v_isSharedCheck_5193_;
goto v_resetjp_5180_;
}
else
{
lean_inc(v_snd_5179_);
lean_inc(v_fst_5178_);
lean_dec(v_snd_5176_);
v___x_5181_ = lean_box(0);
v_isShared_5182_ = v_isSharedCheck_5193_;
goto v_resetjp_5180_;
}
v_resetjp_5180_:
{
lean_object* v_fvarId_5183_; lean_object* v___x_5184_; lean_object* v___x_5185_; lean_object* v___x_5186_; lean_object* v___x_5188_; 
v_fvarId_5183_ = lean_ctor_get(v_fst_5177_, 0);
v___x_5184_ = l_Lean_Compiler_LCNF_attachCodeDecls___redArg(v_fst_5178_, v_fst_5173_);
lean_dec(v_fst_5178_);
v___x_5185_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5185_, 0, v_snd_5179_);
lean_inc(v_fvarId_5183_);
v___x_5186_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0___redArg(v_snd_5174_, v_fvarId_5183_, v___x_5185_);
if (v_isShared_5182_ == 0)
{
lean_ctor_set(v___x_5181_, 1, v___x_5186_);
lean_ctor_set(v___x_5181_, 0, v___x_5184_);
v___x_5188_ = v___x_5181_;
goto v_reusejp_5187_;
}
else
{
lean_object* v_reuseFailAlloc_5192_; 
v_reuseFailAlloc_5192_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5192_, 0, v___x_5184_);
lean_ctor_set(v_reuseFailAlloc_5192_, 1, v___x_5186_);
v___x_5188_ = v_reuseFailAlloc_5192_;
goto v_reusejp_5187_;
}
v_reusejp_5187_:
{
size_t v___x_5189_; size_t v___x_5190_; 
v___x_5189_ = ((size_t)1ULL);
v___x_5190_ = lean_usize_add(v_i_5168_, v___x_5189_);
v_i_5168_ = v___x_5190_;
v_b_5170_ = v___x_5188_;
goto _start;
}
}
}
else
{
lean_object* v___x_5194_; 
v___x_5194_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5194_, 0, v_b_5170_);
return v___x_5194_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__4___redArg___boxed(lean_object* v_as_5195_, lean_object* v_i_5196_, lean_object* v_stop_5197_, lean_object* v_b_5198_, lean_object* v___y_5199_){
_start:
{
size_t v_i_boxed_5200_; size_t v_stop_boxed_5201_; lean_object* v_res_5202_; 
v_i_boxed_5200_ = lean_unbox_usize(v_i_5196_);
lean_dec(v_i_5196_);
v_stop_boxed_5201_ = lean_unbox_usize(v_stop_5197_);
lean_dec(v_stop_5197_);
v_res_5202_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__4___redArg(v_as_5195_, v_i_boxed_5200_, v_stop_boxed_5201_, v_b_5198_);
lean_dec_ref(v_as_5195_);
return v_res_5202_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1_spec__1___redArg(lean_object* v_a_5203_, lean_object* v_x_5204_){
_start:
{
if (!lean_is_scalar(v_x_5204_))
{
lean_object* v_key_5206_; lean_object* v_value_5207_; lean_object* v_tail_5208_; uint8_t v___x_5209_; 
v_key_5206_ = lean_ctor_get(v_x_5204_, 0);
v_value_5207_ = lean_ctor_get(v_x_5204_, 1);
v_tail_5208_ = lean_ctor_get(v_x_5204_, 2);
v___x_5209_ = l_Lean_instBEqFVarId_beq(v_key_5206_, v_a_5203_);
if (v___x_5209_ == 0)
{
v_x_5204_ = v_tail_5208_;
goto _start;
}
else
{
lean_object* v___x_5211_; 
lean_inc(v_value_5207_);
v___x_5211_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5211_, 0, v_value_5207_);
return v___x_5211_;
}
}
else
{
lean_object* v___x_5205_; 
v___x_5205_ = lean_box(0);
return v___x_5205_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1_spec__1___redArg___boxed(lean_object* v_a_5212_, lean_object* v_x_5213_){
_start:
{
lean_object* v_res_5214_; 
v_res_5214_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1_spec__1___redArg(v_a_5212_, v_x_5213_);
lean_dec(v_x_5213_);
lean_dec(v_a_5212_);
return v_res_5214_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1___redArg(lean_object* v_m_5215_, lean_object* v_a_5216_){
_start:
{
lean_object* v_buckets_5217_; lean_object* v___x_5218_; uint64_t v___x_5219_; uint64_t v___x_5220_; uint64_t v___x_5221_; uint64_t v_fold_5222_; uint64_t v___x_5223_; uint64_t v___x_5224_; uint64_t v___x_5225_; size_t v___x_5226_; size_t v___x_5227_; size_t v___x_5228_; size_t v___x_5229_; size_t v___x_5230_; lean_object* v___x_5231_; lean_object* v___x_5232_; 
v_buckets_5217_ = lean_ctor_get(v_m_5215_, 1);
v___x_5218_ = lean_array_get_size(v_buckets_5217_);
v___x_5219_ = l_Lean_instHashableFVarId_hash(v_a_5216_);
v___x_5220_ = 32ULL;
v___x_5221_ = lean_uint64_shift_right(v___x_5219_, v___x_5220_);
v_fold_5222_ = lean_uint64_xor(v___x_5219_, v___x_5221_);
v___x_5223_ = 16ULL;
v___x_5224_ = lean_uint64_shift_right(v_fold_5222_, v___x_5223_);
v___x_5225_ = lean_uint64_xor(v_fold_5222_, v___x_5224_);
v___x_5226_ = lean_uint64_to_usize(v___x_5225_);
v___x_5227_ = lean_usize_of_nat(v___x_5218_);
v___x_5228_ = ((size_t)1ULL);
v___x_5229_ = lean_usize_sub(v___x_5227_, v___x_5228_);
v___x_5230_ = lean_usize_land(v___x_5226_, v___x_5229_);
v___x_5231_ = lean_array_uget_borrowed(v_buckets_5217_, v___x_5230_);
v___x_5232_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1_spec__1___redArg(v_a_5216_, v___x_5231_);
return v___x_5232_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1___redArg___boxed(lean_object* v_m_5233_, lean_object* v_a_5234_){
_start:
{
lean_object* v_res_5235_; 
v_res_5235_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1___redArg(v_m_5233_, v_a_5234_);
lean_dec(v_a_5234_);
lean_dec_ref(v_m_5233_);
return v_res_5235_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__3_spec__4(lean_object* v_assignment_5236_, lean_object* v_as_5237_, size_t v_i_5238_, size_t v_stop_5239_, lean_object* v_b_5240_, lean_object* v___y_5241_, lean_object* v___y_5242_, lean_object* v___y_5243_, lean_object* v___y_5244_){
_start:
{
lean_object* v_a_5247_; uint8_t v___x_5251_; 
v___x_5251_ = lean_usize_dec_eq(v_i_5238_, v_stop_5239_);
if (v___x_5251_ == 0)
{
lean_object* v___x_5252_; lean_object* v_fvarId_5253_; lean_object* v___x_5254_; 
v___x_5252_ = lean_array_uget_borrowed(v_as_5237_, v_i_5238_);
v_fvarId_5253_ = lean_ctor_get(v___x_5252_, 0);
v___x_5254_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1___redArg(v_assignment_5236_, v_fvarId_5253_);
if (lean_obj_tag(v___x_5254_) == 1)
{
lean_object* v_val_5255_; lean_object* v___x_5256_; 
v_val_5255_ = lean_ctor_get(v___x_5254_, 0);
lean_inc(v_val_5255_);
lean_dec_ref_known(v___x_5254_, 1);
v___x_5256_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral(v_val_5255_, v___y_5241_, v___y_5242_, v___y_5243_, v___y_5244_);
if (lean_ptr_tag(v___x_5256_) == 0)
{
lean_object* v_a_5257_; 
v_a_5257_ = lean_ctor_get(v___x_5256_, 0);
lean_inc(v_a_5257_);
lean_dec_ref_known(v___x_5256_, 1);
if (lean_obj_tag(v_a_5257_) == 1)
{
lean_object* v_val_5258_; lean_object* v___x_5259_; lean_object* v___x_5260_; 
v_val_5258_ = lean_ctor_get(v_a_5257_, 0);
lean_inc(v_val_5258_);
lean_dec_ref_known(v_a_5257_, 1);
lean_inc(v___x_5252_);
v___x_5259_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5259_, 0, v___x_5252_);
lean_ctor_set(v___x_5259_, 1, v_val_5258_);
v___x_5260_ = lean_array_push(v_b_5240_, v___x_5259_);
v_a_5247_ = v___x_5260_;
goto v___jp_5246_;
}
else
{
lean_dec(v_a_5257_);
v_a_5247_ = v_b_5240_;
goto v___jp_5246_;
}
}
else
{
lean_object* v_a_5261_; lean_object* v___x_5263_; uint8_t v_isShared_5264_; uint8_t v_isSharedCheck_5268_; 
lean_dec_ref(v_b_5240_);
v_a_5261_ = lean_ctor_get(v___x_5256_, 0);
v_isSharedCheck_5268_ = !lean_is_exclusive(v___x_5256_);
if (v_isSharedCheck_5268_ == 0)
{
v___x_5263_ = v___x_5256_;
v_isShared_5264_ = v_isSharedCheck_5268_;
goto v_resetjp_5262_;
}
else
{
lean_inc(v_a_5261_);
lean_dec(v___x_5256_);
v___x_5263_ = lean_box(0);
v_isShared_5264_ = v_isSharedCheck_5268_;
goto v_resetjp_5262_;
}
v_resetjp_5262_:
{
lean_object* v___x_5266_; 
if (v_isShared_5264_ == 0)
{
v___x_5266_ = v___x_5263_;
goto v_reusejp_5265_;
}
else
{
lean_object* v_reuseFailAlloc_5267_; 
v_reuseFailAlloc_5267_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5267_, 0, v_a_5261_);
v___x_5266_ = v_reuseFailAlloc_5267_;
goto v_reusejp_5265_;
}
v_reusejp_5265_:
{
return v___x_5266_;
}
}
}
}
else
{
lean_dec(v___x_5254_);
v_a_5247_ = v_b_5240_;
goto v___jp_5246_;
}
}
else
{
lean_object* v___x_5269_; 
v___x_5269_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5269_, 0, v_b_5240_);
return v___x_5269_;
}
v___jp_5246_:
{
size_t v___x_5248_; size_t v___x_5249_; 
v___x_5248_ = ((size_t)1ULL);
v___x_5249_ = lean_usize_add(v_i_5238_, v___x_5248_);
v_i_5238_ = v___x_5249_;
v_b_5240_ = v_a_5247_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__3_spec__4___boxed(lean_object* v_assignment_5270_, lean_object* v_as_5271_, lean_object* v_i_5272_, lean_object* v_stop_5273_, lean_object* v_b_5274_, lean_object* v___y_5275_, lean_object* v___y_5276_, lean_object* v___y_5277_, lean_object* v___y_5278_, lean_object* v___y_5279_){
_start:
{
size_t v_i_boxed_5280_; size_t v_stop_boxed_5281_; lean_object* v_res_5282_; 
v_i_boxed_5280_ = lean_unbox_usize(v_i_5272_);
lean_dec(v_i_5272_);
v_stop_boxed_5281_ = lean_unbox_usize(v_stop_5273_);
lean_dec(v_stop_5273_);
v_res_5282_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__3_spec__4(v_assignment_5270_, v_as_5271_, v_i_boxed_5280_, v_stop_boxed_5281_, v_b_5274_, v___y_5275_, v___y_5276_, v___y_5277_, v___y_5278_);
lean_dec(v___y_5278_);
lean_dec_ref(v___y_5277_);
lean_dec(v___y_5276_);
lean_dec_ref(v___y_5275_);
lean_dec_ref(v_as_5271_);
lean_dec_ref(v_assignment_5270_);
return v_res_5282_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__3(lean_object* v_assignment_5285_, lean_object* v_as_5286_, lean_object* v_start_5287_, lean_object* v_stop_5288_, lean_object* v___y_5289_, lean_object* v___y_5290_, lean_object* v___y_5291_, lean_object* v___y_5292_){
_start:
{
lean_object* v___x_5294_; uint8_t v___x_5295_; 
v___x_5294_ = ((lean_object*)(l_Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__3___closed__0));
v___x_5295_ = lean_nat_dec_lt(v_start_5287_, v_stop_5288_);
if (v___x_5295_ == 0)
{
lean_object* v___x_5296_; 
v___x_5296_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5296_, 0, v___x_5294_);
return v___x_5296_;
}
else
{
lean_object* v___x_5297_; uint8_t v___x_5298_; 
v___x_5297_ = lean_array_get_size(v_as_5286_);
v___x_5298_ = lean_nat_dec_le(v_stop_5288_, v___x_5297_);
if (v___x_5298_ == 0)
{
uint8_t v___x_5299_; 
v___x_5299_ = lean_nat_dec_lt(v_start_5287_, v___x_5297_);
if (v___x_5299_ == 0)
{
lean_object* v___x_5300_; 
v___x_5300_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5300_, 0, v___x_5294_);
return v___x_5300_;
}
else
{
size_t v___x_5301_; size_t v___x_5302_; lean_object* v___x_5303_; 
v___x_5301_ = lean_usize_of_nat(v_start_5287_);
v___x_5302_ = lean_usize_of_nat(v___x_5297_);
v___x_5303_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__3_spec__4(v_assignment_5285_, v_as_5286_, v___x_5301_, v___x_5302_, v___x_5294_, v___y_5289_, v___y_5290_, v___y_5291_, v___y_5292_);
return v___x_5303_;
}
}
else
{
size_t v___x_5304_; size_t v___x_5305_; lean_object* v___x_5306_; 
v___x_5304_ = lean_usize_of_nat(v_start_5287_);
v___x_5305_ = lean_usize_of_nat(v_stop_5288_);
v___x_5306_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__3_spec__4(v_assignment_5285_, v_as_5286_, v___x_5304_, v___x_5305_, v___x_5294_, v___y_5289_, v___y_5290_, v___y_5291_, v___y_5292_);
return v___x_5306_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__3___boxed(lean_object* v_assignment_5307_, lean_object* v_as_5308_, lean_object* v_start_5309_, lean_object* v_stop_5310_, lean_object* v___y_5311_, lean_object* v___y_5312_, lean_object* v___y_5313_, lean_object* v___y_5314_, lean_object* v___y_5315_){
_start:
{
lean_object* v_res_5316_; 
v_res_5316_ = l_Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__3(v_assignment_5307_, v_as_5308_, v_start_5309_, v_stop_5310_, v___y_5311_, v___y_5312_, v___y_5313_, v___y_5314_);
lean_dec(v___y_5314_);
lean_dec_ref(v___y_5313_);
lean_dec(v___y_5312_);
lean_dec_ref(v___y_5311_);
lean_dec(v_stop_5310_);
lean_dec(v_start_5309_);
lean_dec_ref(v_as_5308_);
lean_dec_ref(v_assignment_5307_);
return v_res_5316_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go___closed__2(void){
_start:
{
lean_object* v___x_5319_; lean_object* v___x_5320_; lean_object* v___x_5321_; lean_object* v___x_5322_; lean_object* v___x_5323_; lean_object* v___x_5324_; 
v___x_5319_ = ((lean_object*)(l_Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor___closed__2));
v___x_5320_ = lean_unsigned_to_nat(9u);
v___x_5321_ = lean_unsigned_to_nat(675u);
v___x_5322_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go___closed__1));
v___x_5323_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go___closed__0));
v___x_5324_ = l_mkPanicMessageWithDecl(v___x_5323_, v___x_5322_, v___x_5321_, v___x_5320_, v___x_5319_);
return v___x_5324_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__5(lean_object* v_resultType_5327_, lean_object* v_discrVal_5328_, lean_object* v_discr_5329_, lean_object* v_assignment_5330_, lean_object* v_i_5331_, lean_object* v_as_5332_, lean_object* v___y_5333_, lean_object* v___y_5334_, lean_object* v___y_5335_, lean_object* v___y_5336_){
_start:
{
lean_object* v___x_5338_; uint8_t v___x_5339_; 
v___x_5338_ = lean_array_get_size(v_as_5332_);
v___x_5339_ = lean_nat_dec_lt(v_i_5331_, v___x_5338_);
if (v___x_5339_ == 0)
{
lean_object* v___x_5340_; 
lean_dec(v_i_5331_);
lean_dec(v_discr_5329_);
lean_dec_ref(v_resultType_5327_);
v___x_5340_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5340_, 0, v_as_5332_);
return v___x_5340_;
}
else
{
lean_object* v_a_5341_; lean_object* v_a_5343_; 
v_a_5341_ = lean_array_fget_borrowed(v_as_5332_, v_i_5331_);
if (lean_obj_tag(v_a_5341_) == 0)
{
lean_object* v_ctorName_5354_; lean_object* v_params_5355_; lean_object* v_code_5356_; uint8_t v___x_5357_; lean_object* v___y_5359_; lean_object* v___y_5360_; uint8_t v___x_5372_; 
v_ctorName_5354_ = lean_ctor_get(v_a_5341_, 0);
v_params_5355_ = lean_ctor_get(v_a_5341_, 1);
v_code_5356_ = lean_ctor_get(v_a_5341_, 2);
v___x_5357_ = 0;
v___x_5372_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_containsCtor(v_discrVal_5328_, v_ctorName_5354_);
if (v___x_5372_ == 0)
{
lean_object* v_toCold_5373_; lean_object* v_options_5374_; uint8_t v_hasTrace_5375_; 
v_toCold_5373_ = lean_ctor_get(v___y_5335_, 0);
v_options_5374_ = lean_ctor_get(v_toCold_5373_, 2);
v_hasTrace_5375_ = lean_ctor_get_uint8(v_options_5374_, sizeof(void*)*1);
if (v_hasTrace_5375_ == 0)
{
lean_inc_ref(v_code_5356_);
v___y_5359_ = v___y_5334_;
v___y_5360_ = v_code_5356_;
goto v___jp_5358_;
}
else
{
lean_object* v_inheritedTraceOptions_5376_; lean_object* v_cls_5377_; lean_object* v___x_5378_; uint8_t v___x_5379_; 
v_inheritedTraceOptions_5376_ = lean_ctor_get(v_toCold_5373_, 11);
v_cls_5377_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__2));
v___x_5378_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__6, &l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__6_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__6);
v___x_5379_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_5376_, v_options_5374_, v___x_5378_);
if (v___x_5379_ == 0)
{
lean_inc_ref(v_code_5356_);
v___y_5359_ = v___y_5334_;
v___y_5360_ = v_code_5356_;
goto v___jp_5358_;
}
else
{
lean_object* v___x_5380_; 
lean_inc(v_discr_5329_);
v___x_5380_ = l_Lean_Compiler_LCNF_getBinderName(v_discr_5329_, v___y_5333_, v___y_5334_, v___y_5335_, v___y_5336_);
if (lean_ptr_tag(v___x_5380_) == 0)
{
lean_object* v_a_5381_; lean_object* v___x_5382_; lean_object* v___x_5383_; lean_object* v___x_5384_; lean_object* v___x_5385_; lean_object* v___x_5386_; lean_object* v___x_5387_; lean_object* v___x_5388_; lean_object* v___x_5389_; lean_object* v___x_5390_; lean_object* v___x_5391_; 
v_a_5381_ = lean_ctor_get(v___x_5380_, 0);
lean_inc(v_a_5381_);
lean_dec_ref_known(v___x_5380_, 1);
v___x_5382_ = ((lean_object*)(l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__5___closed__0));
v___x_5383_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_a_5381_, v___x_5379_);
v___x_5384_ = lean_string_append(v___x_5382_, v___x_5383_);
lean_dec_ref(v___x_5383_);
v___x_5385_ = ((lean_object*)(l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__5___closed__1));
v___x_5386_ = lean_string_append(v___x_5384_, v___x_5385_);
lean_inc(v_ctorName_5354_);
v___x_5387_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_ctorName_5354_, v___x_5379_);
v___x_5388_ = lean_string_append(v___x_5386_, v___x_5387_);
lean_dec_ref(v___x_5387_);
v___x_5389_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_5389_, 0, v___x_5388_);
v___x_5390_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5390_, 0, v___x_5389_);
v___x_5391_ = l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__2(v_cls_5377_, v___x_5390_, v___y_5333_, v___y_5334_, v___y_5335_, v___y_5336_);
if (lean_ptr_tag(v___x_5391_) == 0)
{
lean_dec_ref_known(v___x_5391_, 1);
lean_inc_ref(v_code_5356_);
v___y_5359_ = v___y_5334_;
v___y_5360_ = v_code_5356_;
goto v___jp_5358_;
}
else
{
lean_object* v_a_5392_; lean_object* v___x_5394_; uint8_t v_isShared_5395_; uint8_t v_isSharedCheck_5399_; 
lean_dec_ref(v_as_5332_);
lean_dec(v_i_5331_);
lean_dec(v_discr_5329_);
lean_dec_ref(v_resultType_5327_);
v_a_5392_ = lean_ctor_get(v___x_5391_, 0);
v_isSharedCheck_5399_ = !lean_is_exclusive(v___x_5391_);
if (v_isSharedCheck_5399_ == 0)
{
v___x_5394_ = v___x_5391_;
v_isShared_5395_ = v_isSharedCheck_5399_;
goto v_resetjp_5393_;
}
else
{
lean_inc(v_a_5392_);
lean_dec(v___x_5391_);
v___x_5394_ = lean_box(0);
v_isShared_5395_ = v_isSharedCheck_5399_;
goto v_resetjp_5393_;
}
v_resetjp_5393_:
{
lean_object* v___x_5397_; 
if (v_isShared_5395_ == 0)
{
v___x_5397_ = v___x_5394_;
goto v_reusejp_5396_;
}
else
{
lean_object* v_reuseFailAlloc_5398_; 
v_reuseFailAlloc_5398_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5398_, 0, v_a_5392_);
v___x_5397_ = v_reuseFailAlloc_5398_;
goto v_reusejp_5396_;
}
v_reusejp_5396_:
{
return v___x_5397_;
}
}
}
}
else
{
lean_object* v_a_5400_; lean_object* v___x_5402_; uint8_t v_isShared_5403_; uint8_t v_isSharedCheck_5407_; 
lean_dec_ref(v_as_5332_);
lean_dec(v_i_5331_);
lean_dec(v_discr_5329_);
lean_dec_ref(v_resultType_5327_);
v_a_5400_ = lean_ctor_get(v___x_5380_, 0);
v_isSharedCheck_5407_ = !lean_is_exclusive(v___x_5380_);
if (v_isSharedCheck_5407_ == 0)
{
v___x_5402_ = v___x_5380_;
v_isShared_5403_ = v_isSharedCheck_5407_;
goto v_resetjp_5401_;
}
else
{
lean_inc(v_a_5400_);
lean_dec(v___x_5380_);
v___x_5402_ = lean_box(0);
v_isShared_5403_ = v_isSharedCheck_5407_;
goto v_resetjp_5401_;
}
v_resetjp_5401_:
{
lean_object* v___x_5405_; 
if (v_isShared_5403_ == 0)
{
v___x_5405_ = v___x_5402_;
goto v_reusejp_5404_;
}
else
{
lean_object* v_reuseFailAlloc_5406_; 
v_reuseFailAlloc_5406_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5406_, 0, v_a_5400_);
v___x_5405_ = v_reuseFailAlloc_5406_;
goto v_reusejp_5404_;
}
v_reusejp_5404_:
{
return v___x_5405_;
}
}
}
}
}
}
else
{
lean_object* v___x_5408_; lean_object* v___x_5409_; lean_object* v___x_5410_; 
v___x_5408_ = lean_unsigned_to_nat(0u);
v___x_5409_ = lean_array_get_size(v_params_5355_);
v___x_5410_ = l_Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__3(v_assignment_5330_, v_params_5355_, v___x_5408_, v___x_5409_, v___y_5333_, v___y_5334_, v___y_5335_, v___y_5336_);
if (lean_ptr_tag(v___x_5410_) == 0)
{
lean_object* v_a_5411_; lean_object* v___x_5412_; uint8_t v___x_5413_; lean_object* v_fst_5415_; lean_object* v_snd_5416_; 
v_a_5411_ = lean_ctor_get(v___x_5410_, 0);
lean_inc(v_a_5411_);
lean_dec_ref_known(v___x_5410_, 1);
v___x_5412_ = lean_array_get_size(v_a_5411_);
v___x_5413_ = lean_nat_dec_eq(v___x_5412_, v___x_5408_);
if (v___x_5413_ == 0)
{
lean_object* v___x_5428_; 
lean_inc_ref(v_code_5356_);
v___x_5428_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go(v_assignment_5330_, v_code_5356_, v___y_5333_, v___y_5334_, v___y_5335_, v___y_5336_);
if (lean_ptr_tag(v___x_5428_) == 0)
{
lean_object* v_a_5429_; lean_object* v___x_5430_; uint8_t v___x_5431_; 
v_a_5429_ = lean_ctor_get(v___x_5428_, 0);
lean_inc(v_a_5429_);
lean_dec_ref_known(v___x_5428_, 1);
v___x_5430_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__0___closed__1, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__0___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__0___closed__1);
v___x_5431_ = lean_nat_dec_lt(v___x_5408_, v___x_5412_);
if (v___x_5431_ == 0)
{
lean_dec(v_a_5411_);
v_fst_5415_ = v_a_5429_;
v_snd_5416_ = v___x_5430_;
goto v___jp_5414_;
}
else
{
lean_object* v___x_5432_; size_t v___x_5433_; size_t v___x_5434_; lean_object* v___x_5435_; 
v___x_5432_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5432_, 0, v_a_5429_);
lean_ctor_set(v___x_5432_, 1, v___x_5430_);
v___x_5433_ = ((size_t)0ULL);
v___x_5434_ = lean_usize_of_nat(v___x_5412_);
v___x_5435_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__4___redArg(v_a_5411_, v___x_5433_, v___x_5434_, v___x_5432_);
lean_dec(v_a_5411_);
if (lean_ptr_tag(v___x_5435_) == 0)
{
lean_object* v_a_5436_; lean_object* v_fst_5437_; lean_object* v_snd_5438_; 
v_a_5436_ = lean_ctor_get(v___x_5435_, 0);
lean_inc(v_a_5436_);
lean_dec_ref_known(v___x_5435_, 1);
v_fst_5437_ = lean_ctor_get(v_a_5436_, 0);
lean_inc(v_fst_5437_);
v_snd_5438_ = lean_ctor_get(v_a_5436_, 1);
lean_inc(v_snd_5438_);
lean_dec(v_a_5436_);
v_fst_5415_ = v_fst_5437_;
v_snd_5416_ = v_snd_5438_;
goto v___jp_5414_;
}
else
{
lean_object* v_a_5439_; lean_object* v___x_5441_; uint8_t v_isShared_5442_; uint8_t v_isSharedCheck_5446_; 
lean_dec_ref(v_as_5332_);
lean_dec(v_i_5331_);
lean_dec(v_discr_5329_);
lean_dec_ref(v_resultType_5327_);
v_a_5439_ = lean_ctor_get(v___x_5435_, 0);
v_isSharedCheck_5446_ = !lean_is_exclusive(v___x_5435_);
if (v_isSharedCheck_5446_ == 0)
{
v___x_5441_ = v___x_5435_;
v_isShared_5442_ = v_isSharedCheck_5446_;
goto v_resetjp_5440_;
}
else
{
lean_inc(v_a_5439_);
lean_dec(v___x_5435_);
v___x_5441_ = lean_box(0);
v_isShared_5442_ = v_isSharedCheck_5446_;
goto v_resetjp_5440_;
}
v_resetjp_5440_:
{
lean_object* v___x_5444_; 
if (v_isShared_5442_ == 0)
{
v___x_5444_ = v___x_5441_;
goto v_reusejp_5443_;
}
else
{
lean_object* v_reuseFailAlloc_5445_; 
v_reuseFailAlloc_5445_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5445_, 0, v_a_5439_);
v___x_5444_ = v_reuseFailAlloc_5445_;
goto v_reusejp_5443_;
}
v_reusejp_5443_:
{
return v___x_5444_;
}
}
}
}
}
else
{
lean_object* v_a_5447_; lean_object* v___x_5449_; uint8_t v_isShared_5450_; uint8_t v_isSharedCheck_5454_; 
lean_dec(v_a_5411_);
lean_dec_ref(v_as_5332_);
lean_dec(v_i_5331_);
lean_dec(v_discr_5329_);
lean_dec_ref(v_resultType_5327_);
v_a_5447_ = lean_ctor_get(v___x_5428_, 0);
v_isSharedCheck_5454_ = !lean_is_exclusive(v___x_5428_);
if (v_isSharedCheck_5454_ == 0)
{
v___x_5449_ = v___x_5428_;
v_isShared_5450_ = v_isSharedCheck_5454_;
goto v_resetjp_5448_;
}
else
{
lean_inc(v_a_5447_);
lean_dec(v___x_5428_);
v___x_5449_ = lean_box(0);
v_isShared_5450_ = v_isSharedCheck_5454_;
goto v_resetjp_5448_;
}
v_resetjp_5448_:
{
lean_object* v___x_5452_; 
if (v_isShared_5450_ == 0)
{
v___x_5452_ = v___x_5449_;
goto v_reusejp_5451_;
}
else
{
lean_object* v_reuseFailAlloc_5453_; 
v_reuseFailAlloc_5453_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5453_, 0, v_a_5447_);
v___x_5452_ = v_reuseFailAlloc_5453_;
goto v_reusejp_5451_;
}
v_reusejp_5451_:
{
return v___x_5452_;
}
}
}
}
else
{
lean_object* v___x_5455_; 
lean_dec(v_a_5411_);
lean_inc_ref(v_code_5356_);
v___x_5455_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go(v_assignment_5330_, v_code_5356_, v___y_5333_, v___y_5334_, v___y_5335_, v___y_5336_);
if (lean_ptr_tag(v___x_5455_) == 0)
{
lean_object* v_a_5456_; lean_object* v___x_5457_; 
v_a_5456_ = lean_ctor_get(v___x_5455_, 0);
lean_inc(v_a_5456_);
lean_dec_ref_known(v___x_5455_, 1);
lean_inc_ref(v_a_5341_);
v___x_5457_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_a_5341_, v_a_5456_);
v_a_5343_ = v___x_5457_;
goto v___jp_5342_;
}
else
{
lean_object* v_a_5458_; lean_object* v___x_5460_; uint8_t v_isShared_5461_; uint8_t v_isSharedCheck_5465_; 
lean_dec_ref(v_as_5332_);
lean_dec(v_i_5331_);
lean_dec(v_discr_5329_);
lean_dec_ref(v_resultType_5327_);
v_a_5458_ = lean_ctor_get(v___x_5455_, 0);
v_isSharedCheck_5465_ = !lean_is_exclusive(v___x_5455_);
if (v_isSharedCheck_5465_ == 0)
{
v___x_5460_ = v___x_5455_;
v_isShared_5461_ = v_isSharedCheck_5465_;
goto v_resetjp_5459_;
}
else
{
lean_inc(v_a_5458_);
lean_dec(v___x_5455_);
v___x_5460_ = lean_box(0);
v_isShared_5461_ = v_isSharedCheck_5465_;
goto v_resetjp_5459_;
}
v_resetjp_5459_:
{
lean_object* v___x_5463_; 
if (v_isShared_5461_ == 0)
{
v___x_5463_ = v___x_5460_;
goto v_reusejp_5462_;
}
else
{
lean_object* v_reuseFailAlloc_5464_; 
v_reuseFailAlloc_5464_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5464_, 0, v_a_5458_);
v___x_5463_ = v_reuseFailAlloc_5464_;
goto v_reusejp_5462_;
}
v_reusejp_5462_:
{
return v___x_5463_;
}
}
}
}
v___jp_5414_:
{
lean_object* v___x_5417_; 
v___x_5417_ = l_Lean_Compiler_LCNF_replaceFVars(v___x_5357_, v_fst_5415_, v_snd_5416_, v___x_5413_, v___y_5333_, v___y_5334_, v___y_5335_, v___y_5336_);
lean_dec_ref(v_snd_5416_);
if (lean_ptr_tag(v___x_5417_) == 0)
{
lean_object* v_a_5418_; lean_object* v___x_5419_; 
v_a_5418_ = lean_ctor_get(v___x_5417_, 0);
lean_inc(v_a_5418_);
lean_dec_ref_known(v___x_5417_, 1);
lean_inc_ref(v_a_5341_);
v___x_5419_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_a_5341_, v_a_5418_);
v_a_5343_ = v___x_5419_;
goto v___jp_5342_;
}
else
{
lean_object* v_a_5420_; lean_object* v___x_5422_; uint8_t v_isShared_5423_; uint8_t v_isSharedCheck_5427_; 
lean_dec_ref(v_as_5332_);
lean_dec(v_i_5331_);
lean_dec(v_discr_5329_);
lean_dec_ref(v_resultType_5327_);
v_a_5420_ = lean_ctor_get(v___x_5417_, 0);
v_isSharedCheck_5427_ = !lean_is_exclusive(v___x_5417_);
if (v_isSharedCheck_5427_ == 0)
{
v___x_5422_ = v___x_5417_;
v_isShared_5423_ = v_isSharedCheck_5427_;
goto v_resetjp_5421_;
}
else
{
lean_inc(v_a_5420_);
lean_dec(v___x_5417_);
v___x_5422_ = lean_box(0);
v_isShared_5423_ = v_isSharedCheck_5427_;
goto v_resetjp_5421_;
}
v_resetjp_5421_:
{
lean_object* v___x_5425_; 
if (v_isShared_5423_ == 0)
{
v___x_5425_ = v___x_5422_;
goto v_reusejp_5424_;
}
else
{
lean_object* v_reuseFailAlloc_5426_; 
v_reuseFailAlloc_5426_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5426_, 0, v_a_5420_);
v___x_5425_ = v_reuseFailAlloc_5426_;
goto v_reusejp_5424_;
}
v_reusejp_5424_:
{
return v___x_5425_;
}
}
}
}
}
else
{
lean_object* v_a_5466_; lean_object* v___x_5468_; uint8_t v_isShared_5469_; uint8_t v_isSharedCheck_5473_; 
lean_dec_ref(v_as_5332_);
lean_dec(v_i_5331_);
lean_dec(v_discr_5329_);
lean_dec_ref(v_resultType_5327_);
v_a_5466_ = lean_ctor_get(v___x_5410_, 0);
v_isSharedCheck_5473_ = !lean_is_exclusive(v___x_5410_);
if (v_isSharedCheck_5473_ == 0)
{
v___x_5468_ = v___x_5410_;
v_isShared_5469_ = v_isSharedCheck_5473_;
goto v_resetjp_5467_;
}
else
{
lean_inc(v_a_5466_);
lean_dec(v___x_5410_);
v___x_5468_ = lean_box(0);
v_isShared_5469_ = v_isSharedCheck_5473_;
goto v_resetjp_5467_;
}
v_resetjp_5467_:
{
lean_object* v___x_5471_; 
if (v_isShared_5469_ == 0)
{
v___x_5471_ = v___x_5468_;
goto v_reusejp_5470_;
}
else
{
lean_object* v_reuseFailAlloc_5472_; 
v_reuseFailAlloc_5472_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5472_, 0, v_a_5466_);
v___x_5471_ = v_reuseFailAlloc_5472_;
goto v_reusejp_5470_;
}
v_reusejp_5470_:
{
return v___x_5471_;
}
}
}
}
v___jp_5358_:
{
lean_object* v___x_5361_; 
v___x_5361_ = l_Lean_Compiler_LCNF_eraseCode___redArg(v___x_5357_, v___y_5360_, v___y_5359_);
lean_dec_ref(v___y_5360_);
if (lean_ptr_tag(v___x_5361_) == 0)
{
lean_object* v___x_5362_; lean_object* v___x_5363_; 
lean_dec_ref_known(v___x_5361_, 1);
lean_inc_ref(v_resultType_5327_);
v___x_5362_ = lean_alloc_ctor(6, 1, 0);
lean_ctor_set(v___x_5362_, 0, v_resultType_5327_);
lean_inc_ref(v_a_5341_);
v___x_5363_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_a_5341_, v___x_5362_);
v_a_5343_ = v___x_5363_;
goto v___jp_5342_;
}
else
{
lean_object* v_a_5364_; lean_object* v___x_5366_; uint8_t v_isShared_5367_; uint8_t v_isSharedCheck_5371_; 
lean_dec_ref(v_as_5332_);
lean_dec(v_i_5331_);
lean_dec(v_discr_5329_);
lean_dec_ref(v_resultType_5327_);
v_a_5364_ = lean_ctor_get(v___x_5361_, 0);
v_isSharedCheck_5371_ = !lean_is_exclusive(v___x_5361_);
if (v_isSharedCheck_5371_ == 0)
{
v___x_5366_ = v___x_5361_;
v_isShared_5367_ = v_isSharedCheck_5371_;
goto v_resetjp_5365_;
}
else
{
lean_inc(v_a_5364_);
lean_dec(v___x_5361_);
v___x_5366_ = lean_box(0);
v_isShared_5367_ = v_isSharedCheck_5371_;
goto v_resetjp_5365_;
}
v_resetjp_5365_:
{
lean_object* v___x_5369_; 
if (v_isShared_5367_ == 0)
{
v___x_5369_ = v___x_5366_;
goto v_reusejp_5368_;
}
else
{
lean_object* v_reuseFailAlloc_5370_; 
v_reuseFailAlloc_5370_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5370_, 0, v_a_5364_);
v___x_5369_ = v_reuseFailAlloc_5370_;
goto v_reusejp_5368_;
}
v_reusejp_5368_:
{
return v___x_5369_;
}
}
}
}
}
else
{
lean_object* v_code_5474_; lean_object* v___x_5475_; 
v_code_5474_ = lean_ctor_get(v_a_5341_, 0);
lean_inc_ref(v_code_5474_);
v___x_5475_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go(v_assignment_5330_, v_code_5474_, v___y_5333_, v___y_5334_, v___y_5335_, v___y_5336_);
if (lean_ptr_tag(v___x_5475_) == 0)
{
lean_object* v_a_5476_; lean_object* v___x_5477_; 
v_a_5476_ = lean_ctor_get(v___x_5475_, 0);
lean_inc(v_a_5476_);
lean_dec_ref_known(v___x_5475_, 1);
lean_inc_ref(v_a_5341_);
v___x_5477_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_a_5341_, v_a_5476_);
v_a_5343_ = v___x_5477_;
goto v___jp_5342_;
}
else
{
lean_object* v_a_5478_; lean_object* v___x_5480_; uint8_t v_isShared_5481_; uint8_t v_isSharedCheck_5485_; 
lean_dec_ref(v_as_5332_);
lean_dec(v_i_5331_);
lean_dec(v_discr_5329_);
lean_dec_ref(v_resultType_5327_);
v_a_5478_ = lean_ctor_get(v___x_5475_, 0);
v_isSharedCheck_5485_ = !lean_is_exclusive(v___x_5475_);
if (v_isSharedCheck_5485_ == 0)
{
v___x_5480_ = v___x_5475_;
v_isShared_5481_ = v_isSharedCheck_5485_;
goto v_resetjp_5479_;
}
else
{
lean_inc(v_a_5478_);
lean_dec(v___x_5475_);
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
v___jp_5342_:
{
size_t v___x_5344_; size_t v___x_5345_; uint8_t v___x_5346_; 
v___x_5344_ = lean_ptr_addr(v_a_5341_);
v___x_5345_ = lean_ptr_addr(v_a_5343_);
v___x_5346_ = lean_usize_dec_eq(v___x_5344_, v___x_5345_);
if (v___x_5346_ == 0)
{
lean_object* v___x_5347_; lean_object* v___x_5348_; lean_object* v___x_5349_; 
v___x_5347_ = lean_unsigned_to_nat(1u);
v___x_5348_ = lean_nat_add(v_i_5331_, v___x_5347_);
v___x_5349_ = lean_array_fset(v_as_5332_, v_i_5331_, v_a_5343_);
lean_dec(v_i_5331_);
v_i_5331_ = v___x_5348_;
v_as_5332_ = v___x_5349_;
goto _start;
}
else
{
lean_object* v___x_5351_; lean_object* v___x_5352_; 
lean_dec_ref(v_a_5343_);
v___x_5351_ = lean_unsigned_to_nat(1u);
v___x_5352_ = lean_nat_add(v_i_5331_, v___x_5351_);
lean_dec(v_i_5331_);
v_i_5331_ = v___x_5352_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go(lean_object* v_assignment_5486_, lean_object* v_code_5487_, lean_object* v_a_5488_, lean_object* v_a_5489_, lean_object* v_a_5490_, lean_object* v_a_5491_){
_start:
{
lean_object* v_decl_5494_; lean_object* v_k_5495_; lean_object* v___y_5496_; lean_object* v___y_5497_; lean_object* v___y_5498_; lean_object* v___y_5499_; 
switch(lean_ptr_tag(v_code_5487_))
{
case 0:
{
lean_object* v_decl_5607_; lean_object* v_k_5608_; lean_object* v___x_5609_; 
v_decl_5607_ = lean_ctor_get(v_code_5487_, 0);
v_k_5608_ = lean_ctor_get(v_code_5487_, 1);
lean_inc_ref(v_k_5608_);
v___x_5609_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go(v_assignment_5486_, v_k_5608_, v_a_5488_, v_a_5489_, v_a_5490_, v_a_5491_);
if (lean_ptr_tag(v___x_5609_) == 0)
{
lean_object* v_a_5610_; lean_object* v___x_5612_; uint8_t v_isShared_5613_; uint8_t v_isSharedCheck_5647_; 
v_a_5610_ = lean_ctor_get(v___x_5609_, 0);
v_isSharedCheck_5647_ = !lean_is_exclusive(v___x_5609_);
if (v_isSharedCheck_5647_ == 0)
{
v___x_5612_ = v___x_5609_;
v_isShared_5613_ = v_isSharedCheck_5647_;
goto v_resetjp_5611_;
}
else
{
lean_inc(v_a_5610_);
lean_dec(v___x_5609_);
v___x_5612_ = lean_box(0);
v_isShared_5613_ = v_isSharedCheck_5647_;
goto v_resetjp_5611_;
}
v_resetjp_5611_:
{
size_t v___x_5614_; size_t v___x_5615_; uint8_t v___x_5616_; 
v___x_5614_ = lean_ptr_addr(v_k_5608_);
v___x_5615_ = lean_ptr_addr(v_a_5610_);
v___x_5616_ = lean_usize_dec_eq(v___x_5614_, v___x_5615_);
if (v___x_5616_ == 0)
{
lean_object* v___x_5618_; uint8_t v_isShared_5619_; uint8_t v_isSharedCheck_5626_; 
lean_inc_ref(v_decl_5607_);
v_isSharedCheck_5626_ = !lean_is_exclusive(v_code_5487_);
if (v_isSharedCheck_5626_ == 0)
{
lean_object* v_unused_5627_; lean_object* v_unused_5628_; 
v_unused_5627_ = lean_ctor_get(v_code_5487_, 1);
lean_dec(v_unused_5627_);
v_unused_5628_ = lean_ctor_get(v_code_5487_, 0);
lean_dec(v_unused_5628_);
v___x_5618_ = v_code_5487_;
v_isShared_5619_ = v_isSharedCheck_5626_;
goto v_resetjp_5617_;
}
else
{
lean_dec(v_code_5487_);
v___x_5618_ = lean_box(0);
v_isShared_5619_ = v_isSharedCheck_5626_;
goto v_resetjp_5617_;
}
v_resetjp_5617_:
{
lean_object* v___x_5621_; 
if (v_isShared_5619_ == 0)
{
lean_ctor_set(v___x_5618_, 1, v_a_5610_);
v___x_5621_ = v___x_5618_;
goto v_reusejp_5620_;
}
else
{
lean_object* v_reuseFailAlloc_5625_; 
v_reuseFailAlloc_5625_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5625_, 0, v_decl_5607_);
lean_ctor_set(v_reuseFailAlloc_5625_, 1, v_a_5610_);
v___x_5621_ = v_reuseFailAlloc_5625_;
goto v_reusejp_5620_;
}
v_reusejp_5620_:
{
lean_object* v___x_5623_; 
if (v_isShared_5613_ == 0)
{
lean_ctor_set(v___x_5612_, 0, v___x_5621_);
v___x_5623_ = v___x_5612_;
goto v_reusejp_5622_;
}
else
{
lean_object* v_reuseFailAlloc_5624_; 
v_reuseFailAlloc_5624_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5624_, 0, v___x_5621_);
v___x_5623_ = v_reuseFailAlloc_5624_;
goto v_reusejp_5622_;
}
v_reusejp_5622_:
{
return v___x_5623_;
}
}
}
}
else
{
size_t v___x_5629_; size_t v___x_5630_; uint8_t v___x_5631_; 
v___x_5629_ = lean_ptr_addr(v_decl_5607_);
v___x_5630_ = lean_ptr_addr(v_decl_5607_);
v___x_5631_ = lean_usize_dec_eq(v___x_5629_, v___x_5630_);
if (v___x_5631_ == 0)
{
lean_object* v___x_5633_; uint8_t v_isShared_5634_; uint8_t v_isSharedCheck_5641_; 
lean_inc_ref(v_decl_5607_);
v_isSharedCheck_5641_ = !lean_is_exclusive(v_code_5487_);
if (v_isSharedCheck_5641_ == 0)
{
lean_object* v_unused_5642_; lean_object* v_unused_5643_; 
v_unused_5642_ = lean_ctor_get(v_code_5487_, 1);
lean_dec(v_unused_5642_);
v_unused_5643_ = lean_ctor_get(v_code_5487_, 0);
lean_dec(v_unused_5643_);
v___x_5633_ = v_code_5487_;
v_isShared_5634_ = v_isSharedCheck_5641_;
goto v_resetjp_5632_;
}
else
{
lean_dec(v_code_5487_);
v___x_5633_ = lean_box(0);
v_isShared_5634_ = v_isSharedCheck_5641_;
goto v_resetjp_5632_;
}
v_resetjp_5632_:
{
lean_object* v___x_5636_; 
if (v_isShared_5634_ == 0)
{
lean_ctor_set(v___x_5633_, 1, v_a_5610_);
v___x_5636_ = v___x_5633_;
goto v_reusejp_5635_;
}
else
{
lean_object* v_reuseFailAlloc_5640_; 
v_reuseFailAlloc_5640_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5640_, 0, v_decl_5607_);
lean_ctor_set(v_reuseFailAlloc_5640_, 1, v_a_5610_);
v___x_5636_ = v_reuseFailAlloc_5640_;
goto v_reusejp_5635_;
}
v_reusejp_5635_:
{
lean_object* v___x_5638_; 
if (v_isShared_5613_ == 0)
{
lean_ctor_set(v___x_5612_, 0, v___x_5636_);
v___x_5638_ = v___x_5612_;
goto v_reusejp_5637_;
}
else
{
lean_object* v_reuseFailAlloc_5639_; 
v_reuseFailAlloc_5639_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5639_, 0, v___x_5636_);
v___x_5638_ = v_reuseFailAlloc_5639_;
goto v_reusejp_5637_;
}
v_reusejp_5637_:
{
return v___x_5638_;
}
}
}
}
else
{
lean_object* v___x_5645_; 
lean_dec(v_a_5610_);
if (v_isShared_5613_ == 0)
{
lean_ctor_set(v___x_5612_, 0, v_code_5487_);
v___x_5645_ = v___x_5612_;
goto v_reusejp_5644_;
}
else
{
lean_object* v_reuseFailAlloc_5646_; 
v_reuseFailAlloc_5646_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5646_, 0, v_code_5487_);
v___x_5645_ = v_reuseFailAlloc_5646_;
goto v_reusejp_5644_;
}
v_reusejp_5644_:
{
return v___x_5645_;
}
}
}
}
}
else
{
lean_dec_ref_known(v_code_5487_, 2);
return v___x_5609_;
}
}
case 1:
{
lean_object* v_decl_5648_; lean_object* v_k_5649_; 
v_decl_5648_ = lean_ctor_get(v_code_5487_, 0);
v_k_5649_ = lean_ctor_get(v_code_5487_, 1);
lean_inc_ref(v_k_5649_);
lean_inc_ref(v_decl_5648_);
v_decl_5494_ = v_decl_5648_;
v_k_5495_ = v_k_5649_;
v___y_5496_ = v_a_5488_;
v___y_5497_ = v_a_5489_;
v___y_5498_ = v_a_5490_;
v___y_5499_ = v_a_5491_;
goto v___jp_5493_;
}
case 2:
{
lean_object* v_decl_5650_; lean_object* v_k_5651_; 
v_decl_5650_ = lean_ctor_get(v_code_5487_, 0);
v_k_5651_ = lean_ctor_get(v_code_5487_, 1);
lean_inc_ref(v_k_5651_);
lean_inc_ref(v_decl_5650_);
v_decl_5494_ = v_decl_5650_;
v_k_5495_ = v_k_5651_;
v___y_5496_ = v_a_5488_;
v___y_5497_ = v_a_5489_;
v___y_5498_ = v_a_5490_;
v___y_5499_ = v_a_5491_;
goto v___jp_5493_;
}
case 4:
{
lean_object* v_cases_5652_; lean_object* v_typeName_5653_; lean_object* v_resultType_5654_; lean_object* v_discr_5655_; lean_object* v_alts_5656_; lean_object* v___x_5658_; uint8_t v_isShared_5659_; uint8_t v_isSharedCheck_5697_; 
v_cases_5652_ = lean_ctor_get(v_code_5487_, 0);
lean_inc_ref(v_cases_5652_);
v_typeName_5653_ = lean_ctor_get(v_cases_5652_, 0);
v_resultType_5654_ = lean_ctor_get(v_cases_5652_, 1);
v_discr_5655_ = lean_ctor_get(v_cases_5652_, 2);
v_alts_5656_ = lean_ctor_get(v_cases_5652_, 3);
v_isSharedCheck_5697_ = !lean_is_exclusive(v_cases_5652_);
if (v_isSharedCheck_5697_ == 0)
{
v___x_5658_ = v_cases_5652_;
v_isShared_5659_ = v_isSharedCheck_5697_;
goto v_resetjp_5657_;
}
else
{
lean_inc(v_alts_5656_);
lean_inc(v_discr_5655_);
lean_inc(v_resultType_5654_);
lean_inc(v_typeName_5653_);
lean_dec(v_cases_5652_);
v___x_5658_ = lean_box(0);
v_isShared_5659_ = v_isSharedCheck_5697_;
goto v_resetjp_5657_;
}
v_resetjp_5657_:
{
lean_object* v___x_5660_; lean_object* v_discrVal_5661_; lean_object* v___x_5662_; lean_object* v___x_5663_; 
v___x_5660_ = lean_box(0);
v_discrVal_5661_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0___redArg(v_assignment_5486_, v_discr_5655_, v___x_5660_);
v___x_5662_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_alts_5656_);
lean_inc(v_discr_5655_);
lean_inc_ref(v_resultType_5654_);
v___x_5663_ = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__5(v_resultType_5654_, v_discrVal_5661_, v_discr_5655_, v_assignment_5486_, v___x_5662_, v_alts_5656_, v_a_5488_, v_a_5489_, v_a_5490_, v_a_5491_);
lean_dec(v_discrVal_5661_);
if (lean_ptr_tag(v___x_5663_) == 0)
{
lean_object* v_a_5664_; lean_object* v___x_5666_; uint8_t v_isShared_5667_; uint8_t v_isSharedCheck_5688_; 
v_a_5664_ = lean_ctor_get(v___x_5663_, 0);
v_isSharedCheck_5688_ = !lean_is_exclusive(v___x_5663_);
if (v_isSharedCheck_5688_ == 0)
{
v___x_5666_ = v___x_5663_;
v_isShared_5667_ = v_isSharedCheck_5688_;
goto v_resetjp_5665_;
}
else
{
lean_inc(v_a_5664_);
lean_dec(v___x_5663_);
v___x_5666_ = lean_box(0);
v_isShared_5667_ = v_isSharedCheck_5688_;
goto v_resetjp_5665_;
}
v_resetjp_5665_:
{
size_t v___x_5668_; size_t v___x_5669_; uint8_t v___x_5670_; 
v___x_5668_ = lean_ptr_addr(v_alts_5656_);
lean_dec_ref(v_alts_5656_);
v___x_5669_ = lean_ptr_addr(v_a_5664_);
v___x_5670_ = lean_usize_dec_eq(v___x_5668_, v___x_5669_);
if (v___x_5670_ == 0)
{
lean_object* v___x_5672_; uint8_t v_isShared_5673_; uint8_t v_isSharedCheck_5683_; 
v_isSharedCheck_5683_ = !lean_is_exclusive(v_code_5487_);
if (v_isSharedCheck_5683_ == 0)
{
lean_object* v_unused_5684_; 
v_unused_5684_ = lean_ctor_get(v_code_5487_, 0);
lean_dec(v_unused_5684_);
v___x_5672_ = v_code_5487_;
v_isShared_5673_ = v_isSharedCheck_5683_;
goto v_resetjp_5671_;
}
else
{
lean_dec(v_code_5487_);
v___x_5672_ = lean_box(0);
v_isShared_5673_ = v_isSharedCheck_5683_;
goto v_resetjp_5671_;
}
v_resetjp_5671_:
{
lean_object* v___x_5675_; 
if (v_isShared_5659_ == 0)
{
lean_ctor_set(v___x_5658_, 3, v_a_5664_);
v___x_5675_ = v___x_5658_;
goto v_reusejp_5674_;
}
else
{
lean_object* v_reuseFailAlloc_5682_; 
v_reuseFailAlloc_5682_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_5682_, 0, v_typeName_5653_);
lean_ctor_set(v_reuseFailAlloc_5682_, 1, v_resultType_5654_);
lean_ctor_set(v_reuseFailAlloc_5682_, 2, v_discr_5655_);
lean_ctor_set(v_reuseFailAlloc_5682_, 3, v_a_5664_);
v___x_5675_ = v_reuseFailAlloc_5682_;
goto v_reusejp_5674_;
}
v_reusejp_5674_:
{
lean_object* v___x_5677_; 
if (v_isShared_5673_ == 0)
{
lean_ctor_set(v___x_5672_, 0, v___x_5675_);
v___x_5677_ = v___x_5672_;
goto v_reusejp_5676_;
}
else
{
lean_object* v_reuseFailAlloc_5681_; 
v_reuseFailAlloc_5681_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5681_, 0, v___x_5675_);
v___x_5677_ = v_reuseFailAlloc_5681_;
goto v_reusejp_5676_;
}
v_reusejp_5676_:
{
lean_object* v___x_5679_; 
if (v_isShared_5667_ == 0)
{
lean_ctor_set(v___x_5666_, 0, v___x_5677_);
v___x_5679_ = v___x_5666_;
goto v_reusejp_5678_;
}
else
{
lean_object* v_reuseFailAlloc_5680_; 
v_reuseFailAlloc_5680_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5680_, 0, v___x_5677_);
v___x_5679_ = v_reuseFailAlloc_5680_;
goto v_reusejp_5678_;
}
v_reusejp_5678_:
{
return v___x_5679_;
}
}
}
}
}
else
{
lean_object* v___x_5686_; 
lean_dec(v_a_5664_);
lean_del_object(v___x_5658_);
lean_dec(v_discr_5655_);
lean_dec_ref(v_resultType_5654_);
lean_dec(v_typeName_5653_);
if (v_isShared_5667_ == 0)
{
lean_ctor_set(v___x_5666_, 0, v_code_5487_);
v___x_5686_ = v___x_5666_;
goto v_reusejp_5685_;
}
else
{
lean_object* v_reuseFailAlloc_5687_; 
v_reuseFailAlloc_5687_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5687_, 0, v_code_5487_);
v___x_5686_ = v_reuseFailAlloc_5687_;
goto v_reusejp_5685_;
}
v_reusejp_5685_:
{
return v___x_5686_;
}
}
}
}
else
{
lean_object* v_a_5689_; lean_object* v___x_5691_; uint8_t v_isShared_5692_; uint8_t v_isSharedCheck_5696_; 
lean_del_object(v___x_5658_);
lean_dec_ref(v_alts_5656_);
lean_dec(v_discr_5655_);
lean_dec_ref(v_resultType_5654_);
lean_dec(v_typeName_5653_);
lean_dec_ref_known(v_code_5487_, 1);
v_a_5689_ = lean_ctor_get(v___x_5663_, 0);
v_isSharedCheck_5696_ = !lean_is_exclusive(v___x_5663_);
if (v_isSharedCheck_5696_ == 0)
{
v___x_5691_ = v___x_5663_;
v_isShared_5692_ = v_isSharedCheck_5696_;
goto v_resetjp_5690_;
}
else
{
lean_inc(v_a_5689_);
lean_dec(v___x_5663_);
v___x_5691_ = lean_box(0);
v_isShared_5692_ = v_isSharedCheck_5696_;
goto v_resetjp_5690_;
}
v_resetjp_5690_:
{
lean_object* v___x_5694_; 
if (v_isShared_5692_ == 0)
{
v___x_5694_ = v___x_5691_;
goto v_reusejp_5693_;
}
else
{
lean_object* v_reuseFailAlloc_5695_; 
v_reuseFailAlloc_5695_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5695_, 0, v_a_5689_);
v___x_5694_ = v_reuseFailAlloc_5695_;
goto v_reusejp_5693_;
}
v_reusejp_5693_:
{
return v___x_5694_;
}
}
}
}
}
default: 
{
lean_object* v___x_5698_; 
v___x_5698_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5698_, 0, v_code_5487_);
return v___x_5698_;
}
}
v___jp_5493_:
{
lean_object* v_params_5500_; lean_object* v_type_5501_; lean_object* v_value_5502_; uint8_t v___x_5503_; lean_object* v___x_5504_; 
v_params_5500_ = lean_ctor_get(v_decl_5494_, 2);
lean_inc_ref(v_params_5500_);
v_type_5501_ = lean_ctor_get(v_decl_5494_, 3);
lean_inc_ref(v_type_5501_);
v_value_5502_ = lean_ctor_get(v_decl_5494_, 4);
v___x_5503_ = 0;
lean_inc_ref(v_value_5502_);
v___x_5504_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go(v_assignment_5486_, v_value_5502_, v___y_5496_, v___y_5497_, v___y_5498_, v___y_5499_);
if (lean_ptr_tag(v___x_5504_) == 0)
{
lean_object* v_a_5505_; lean_object* v___x_5506_; 
v_a_5505_ = lean_ctor_get(v___x_5504_, 0);
lean_inc(v_a_5505_);
lean_dec_ref_known(v___x_5504_, 1);
v___x_5506_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v___x_5503_, v_decl_5494_, v_type_5501_, v_params_5500_, v_a_5505_, v___y_5497_);
if (lean_ptr_tag(v___x_5506_) == 0)
{
lean_object* v_a_5507_; lean_object* v___x_5508_; 
v_a_5507_ = lean_ctor_get(v___x_5506_, 0);
lean_inc(v_a_5507_);
lean_dec_ref_known(v___x_5506_, 1);
v___x_5508_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go(v_assignment_5486_, v_k_5495_, v___y_5496_, v___y_5497_, v___y_5498_, v___y_5499_);
if (lean_ptr_tag(v___x_5508_) == 0)
{
switch(lean_ptr_tag(v_code_5487_))
{
case 1:
{
lean_object* v_a_5509_; lean_object* v___x_5511_; uint8_t v_isShared_5512_; uint8_t v_isSharedCheck_5548_; 
v_a_5509_ = lean_ctor_get(v___x_5508_, 0);
v_isSharedCheck_5548_ = !lean_is_exclusive(v___x_5508_);
if (v_isSharedCheck_5548_ == 0)
{
v___x_5511_ = v___x_5508_;
v_isShared_5512_ = v_isSharedCheck_5548_;
goto v_resetjp_5510_;
}
else
{
lean_inc(v_a_5509_);
lean_dec(v___x_5508_);
v___x_5511_ = lean_box(0);
v_isShared_5512_ = v_isSharedCheck_5548_;
goto v_resetjp_5510_;
}
v_resetjp_5510_:
{
lean_object* v_decl_5513_; lean_object* v_k_5514_; size_t v___x_5515_; size_t v___x_5516_; uint8_t v___x_5517_; 
v_decl_5513_ = lean_ctor_get(v_code_5487_, 0);
v_k_5514_ = lean_ctor_get(v_code_5487_, 1);
v___x_5515_ = lean_ptr_addr(v_k_5514_);
v___x_5516_ = lean_ptr_addr(v_a_5509_);
v___x_5517_ = lean_usize_dec_eq(v___x_5515_, v___x_5516_);
if (v___x_5517_ == 0)
{
lean_object* v___x_5519_; uint8_t v_isShared_5520_; uint8_t v_isSharedCheck_5527_; 
v_isSharedCheck_5527_ = !lean_is_exclusive(v_code_5487_);
if (v_isSharedCheck_5527_ == 0)
{
lean_object* v_unused_5528_; lean_object* v_unused_5529_; 
v_unused_5528_ = lean_ctor_get(v_code_5487_, 1);
lean_dec(v_unused_5528_);
v_unused_5529_ = lean_ctor_get(v_code_5487_, 0);
lean_dec(v_unused_5529_);
v___x_5519_ = v_code_5487_;
v_isShared_5520_ = v_isSharedCheck_5527_;
goto v_resetjp_5518_;
}
else
{
lean_dec(v_code_5487_);
v___x_5519_ = lean_box(0);
v_isShared_5520_ = v_isSharedCheck_5527_;
goto v_resetjp_5518_;
}
v_resetjp_5518_:
{
lean_object* v___x_5522_; 
if (v_isShared_5520_ == 0)
{
lean_ctor_set(v___x_5519_, 1, v_a_5509_);
lean_ctor_set(v___x_5519_, 0, v_a_5507_);
v___x_5522_ = v___x_5519_;
goto v_reusejp_5521_;
}
else
{
lean_object* v_reuseFailAlloc_5526_; 
v_reuseFailAlloc_5526_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5526_, 0, v_a_5507_);
lean_ctor_set(v_reuseFailAlloc_5526_, 1, v_a_5509_);
v___x_5522_ = v_reuseFailAlloc_5526_;
goto v_reusejp_5521_;
}
v_reusejp_5521_:
{
lean_object* v___x_5524_; 
if (v_isShared_5512_ == 0)
{
lean_ctor_set(v___x_5511_, 0, v___x_5522_);
v___x_5524_ = v___x_5511_;
goto v_reusejp_5523_;
}
else
{
lean_object* v_reuseFailAlloc_5525_; 
v_reuseFailAlloc_5525_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5525_, 0, v___x_5522_);
v___x_5524_ = v_reuseFailAlloc_5525_;
goto v_reusejp_5523_;
}
v_reusejp_5523_:
{
return v___x_5524_;
}
}
}
}
else
{
size_t v___x_5530_; size_t v___x_5531_; uint8_t v___x_5532_; 
v___x_5530_ = lean_ptr_addr(v_decl_5513_);
v___x_5531_ = lean_ptr_addr(v_a_5507_);
v___x_5532_ = lean_usize_dec_eq(v___x_5530_, v___x_5531_);
if (v___x_5532_ == 0)
{
lean_object* v___x_5534_; uint8_t v_isShared_5535_; uint8_t v_isSharedCheck_5542_; 
v_isSharedCheck_5542_ = !lean_is_exclusive(v_code_5487_);
if (v_isSharedCheck_5542_ == 0)
{
lean_object* v_unused_5543_; lean_object* v_unused_5544_; 
v_unused_5543_ = lean_ctor_get(v_code_5487_, 1);
lean_dec(v_unused_5543_);
v_unused_5544_ = lean_ctor_get(v_code_5487_, 0);
lean_dec(v_unused_5544_);
v___x_5534_ = v_code_5487_;
v_isShared_5535_ = v_isSharedCheck_5542_;
goto v_resetjp_5533_;
}
else
{
lean_dec(v_code_5487_);
v___x_5534_ = lean_box(0);
v_isShared_5535_ = v_isSharedCheck_5542_;
goto v_resetjp_5533_;
}
v_resetjp_5533_:
{
lean_object* v___x_5537_; 
if (v_isShared_5535_ == 0)
{
lean_ctor_set(v___x_5534_, 1, v_a_5509_);
lean_ctor_set(v___x_5534_, 0, v_a_5507_);
v___x_5537_ = v___x_5534_;
goto v_reusejp_5536_;
}
else
{
lean_object* v_reuseFailAlloc_5541_; 
v_reuseFailAlloc_5541_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5541_, 0, v_a_5507_);
lean_ctor_set(v_reuseFailAlloc_5541_, 1, v_a_5509_);
v___x_5537_ = v_reuseFailAlloc_5541_;
goto v_reusejp_5536_;
}
v_reusejp_5536_:
{
lean_object* v___x_5539_; 
if (v_isShared_5512_ == 0)
{
lean_ctor_set(v___x_5511_, 0, v___x_5537_);
v___x_5539_ = v___x_5511_;
goto v_reusejp_5538_;
}
else
{
lean_object* v_reuseFailAlloc_5540_; 
v_reuseFailAlloc_5540_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5540_, 0, v___x_5537_);
v___x_5539_ = v_reuseFailAlloc_5540_;
goto v_reusejp_5538_;
}
v_reusejp_5538_:
{
return v___x_5539_;
}
}
}
}
else
{
lean_object* v___x_5546_; 
lean_dec(v_a_5509_);
lean_dec(v_a_5507_);
if (v_isShared_5512_ == 0)
{
lean_ctor_set(v___x_5511_, 0, v_code_5487_);
v___x_5546_ = v___x_5511_;
goto v_reusejp_5545_;
}
else
{
lean_object* v_reuseFailAlloc_5547_; 
v_reuseFailAlloc_5547_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5547_, 0, v_code_5487_);
v___x_5546_ = v_reuseFailAlloc_5547_;
goto v_reusejp_5545_;
}
v_reusejp_5545_:
{
return v___x_5546_;
}
}
}
}
}
case 2:
{
lean_object* v_a_5549_; lean_object* v___x_5551_; uint8_t v_isShared_5552_; uint8_t v_isSharedCheck_5588_; 
v_a_5549_ = lean_ctor_get(v___x_5508_, 0);
v_isSharedCheck_5588_ = !lean_is_exclusive(v___x_5508_);
if (v_isSharedCheck_5588_ == 0)
{
v___x_5551_ = v___x_5508_;
v_isShared_5552_ = v_isSharedCheck_5588_;
goto v_resetjp_5550_;
}
else
{
lean_inc(v_a_5549_);
lean_dec(v___x_5508_);
v___x_5551_ = lean_box(0);
v_isShared_5552_ = v_isSharedCheck_5588_;
goto v_resetjp_5550_;
}
v_resetjp_5550_:
{
lean_object* v_decl_5553_; lean_object* v_k_5554_; size_t v___x_5555_; size_t v___x_5556_; uint8_t v___x_5557_; 
v_decl_5553_ = lean_ctor_get(v_code_5487_, 0);
v_k_5554_ = lean_ctor_get(v_code_5487_, 1);
v___x_5555_ = lean_ptr_addr(v_k_5554_);
v___x_5556_ = lean_ptr_addr(v_a_5549_);
v___x_5557_ = lean_usize_dec_eq(v___x_5555_, v___x_5556_);
if (v___x_5557_ == 0)
{
lean_object* v___x_5559_; uint8_t v_isShared_5560_; uint8_t v_isSharedCheck_5567_; 
v_isSharedCheck_5567_ = !lean_is_exclusive(v_code_5487_);
if (v_isSharedCheck_5567_ == 0)
{
lean_object* v_unused_5568_; lean_object* v_unused_5569_; 
v_unused_5568_ = lean_ctor_get(v_code_5487_, 1);
lean_dec(v_unused_5568_);
v_unused_5569_ = lean_ctor_get(v_code_5487_, 0);
lean_dec(v_unused_5569_);
v___x_5559_ = v_code_5487_;
v_isShared_5560_ = v_isSharedCheck_5567_;
goto v_resetjp_5558_;
}
else
{
lean_dec(v_code_5487_);
v___x_5559_ = lean_box(0);
v_isShared_5560_ = v_isSharedCheck_5567_;
goto v_resetjp_5558_;
}
v_resetjp_5558_:
{
lean_object* v___x_5562_; 
if (v_isShared_5560_ == 0)
{
lean_ctor_set(v___x_5559_, 1, v_a_5549_);
lean_ctor_set(v___x_5559_, 0, v_a_5507_);
v___x_5562_ = v___x_5559_;
goto v_reusejp_5561_;
}
else
{
lean_object* v_reuseFailAlloc_5566_; 
v_reuseFailAlloc_5566_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5566_, 0, v_a_5507_);
lean_ctor_set(v_reuseFailAlloc_5566_, 1, v_a_5549_);
v___x_5562_ = v_reuseFailAlloc_5566_;
goto v_reusejp_5561_;
}
v_reusejp_5561_:
{
lean_object* v___x_5564_; 
if (v_isShared_5552_ == 0)
{
lean_ctor_set(v___x_5551_, 0, v___x_5562_);
v___x_5564_ = v___x_5551_;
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
}
else
{
size_t v___x_5570_; size_t v___x_5571_; uint8_t v___x_5572_; 
v___x_5570_ = lean_ptr_addr(v_decl_5553_);
v___x_5571_ = lean_ptr_addr(v_a_5507_);
v___x_5572_ = lean_usize_dec_eq(v___x_5570_, v___x_5571_);
if (v___x_5572_ == 0)
{
lean_object* v___x_5574_; uint8_t v_isShared_5575_; uint8_t v_isSharedCheck_5582_; 
v_isSharedCheck_5582_ = !lean_is_exclusive(v_code_5487_);
if (v_isSharedCheck_5582_ == 0)
{
lean_object* v_unused_5583_; lean_object* v_unused_5584_; 
v_unused_5583_ = lean_ctor_get(v_code_5487_, 1);
lean_dec(v_unused_5583_);
v_unused_5584_ = lean_ctor_get(v_code_5487_, 0);
lean_dec(v_unused_5584_);
v___x_5574_ = v_code_5487_;
v_isShared_5575_ = v_isSharedCheck_5582_;
goto v_resetjp_5573_;
}
else
{
lean_dec(v_code_5487_);
v___x_5574_ = lean_box(0);
v_isShared_5575_ = v_isSharedCheck_5582_;
goto v_resetjp_5573_;
}
v_resetjp_5573_:
{
lean_object* v___x_5577_; 
if (v_isShared_5575_ == 0)
{
lean_ctor_set(v___x_5574_, 1, v_a_5549_);
lean_ctor_set(v___x_5574_, 0, v_a_5507_);
v___x_5577_ = v___x_5574_;
goto v_reusejp_5576_;
}
else
{
lean_object* v_reuseFailAlloc_5581_; 
v_reuseFailAlloc_5581_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5581_, 0, v_a_5507_);
lean_ctor_set(v_reuseFailAlloc_5581_, 1, v_a_5549_);
v___x_5577_ = v_reuseFailAlloc_5581_;
goto v_reusejp_5576_;
}
v_reusejp_5576_:
{
lean_object* v___x_5579_; 
if (v_isShared_5552_ == 0)
{
lean_ctor_set(v___x_5551_, 0, v___x_5577_);
v___x_5579_ = v___x_5551_;
goto v_reusejp_5578_;
}
else
{
lean_object* v_reuseFailAlloc_5580_; 
v_reuseFailAlloc_5580_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5580_, 0, v___x_5577_);
v___x_5579_ = v_reuseFailAlloc_5580_;
goto v_reusejp_5578_;
}
v_reusejp_5578_:
{
return v___x_5579_;
}
}
}
}
else
{
lean_object* v___x_5586_; 
lean_dec(v_a_5549_);
lean_dec(v_a_5507_);
if (v_isShared_5552_ == 0)
{
lean_ctor_set(v___x_5551_, 0, v_code_5487_);
v___x_5586_ = v___x_5551_;
goto v_reusejp_5585_;
}
else
{
lean_object* v_reuseFailAlloc_5587_; 
v_reuseFailAlloc_5587_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5587_, 0, v_code_5487_);
v___x_5586_ = v_reuseFailAlloc_5587_;
goto v_reusejp_5585_;
}
v_reusejp_5585_:
{
return v___x_5586_;
}
}
}
}
}
default: 
{
lean_object* v___x_5590_; uint8_t v_isShared_5591_; uint8_t v_isSharedCheck_5597_; 
lean_dec(v_a_5507_);
lean_dec_ref(v_code_5487_);
v_isSharedCheck_5597_ = !lean_is_exclusive(v___x_5508_);
if (v_isSharedCheck_5597_ == 0)
{
lean_object* v_unused_5598_; 
v_unused_5598_ = lean_ctor_get(v___x_5508_, 0);
lean_dec(v_unused_5598_);
v___x_5590_ = v___x_5508_;
v_isShared_5591_ = v_isSharedCheck_5597_;
goto v_resetjp_5589_;
}
else
{
lean_dec(v___x_5508_);
v___x_5590_ = lean_box(0);
v_isShared_5591_ = v_isSharedCheck_5597_;
goto v_resetjp_5589_;
}
v_resetjp_5589_:
{
lean_object* v___x_5592_; lean_object* v___x_5593_; lean_object* v___x_5595_; 
v___x_5592_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go___closed__2, &l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go___closed__2);
v___x_5593_ = l_panic___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__0(v___x_5592_);
if (v_isShared_5591_ == 0)
{
lean_ctor_set(v___x_5590_, 0, v___x_5593_);
v___x_5595_ = v___x_5590_;
goto v_reusejp_5594_;
}
else
{
lean_object* v_reuseFailAlloc_5596_; 
v_reuseFailAlloc_5596_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5596_, 0, v___x_5593_);
v___x_5595_ = v_reuseFailAlloc_5596_;
goto v_reusejp_5594_;
}
v_reusejp_5594_:
{
return v___x_5595_;
}
}
}
}
}
else
{
lean_dec(v_a_5507_);
lean_dec_ref(v_code_5487_);
return v___x_5508_;
}
}
else
{
lean_object* v_a_5599_; lean_object* v___x_5601_; uint8_t v_isShared_5602_; uint8_t v_isSharedCheck_5606_; 
lean_dec_ref(v_k_5495_);
lean_dec_ref(v_code_5487_);
v_a_5599_ = lean_ctor_get(v___x_5506_, 0);
v_isSharedCheck_5606_ = !lean_is_exclusive(v___x_5506_);
if (v_isSharedCheck_5606_ == 0)
{
v___x_5601_ = v___x_5506_;
v_isShared_5602_ = v_isSharedCheck_5606_;
goto v_resetjp_5600_;
}
else
{
lean_inc(v_a_5599_);
lean_dec(v___x_5506_);
v___x_5601_ = lean_box(0);
v_isShared_5602_ = v_isSharedCheck_5606_;
goto v_resetjp_5600_;
}
v_resetjp_5600_:
{
lean_object* v___x_5604_; 
if (v_isShared_5602_ == 0)
{
v___x_5604_ = v___x_5601_;
goto v_reusejp_5603_;
}
else
{
lean_object* v_reuseFailAlloc_5605_; 
v_reuseFailAlloc_5605_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5605_, 0, v_a_5599_);
v___x_5604_ = v_reuseFailAlloc_5605_;
goto v_reusejp_5603_;
}
v_reusejp_5603_:
{
return v___x_5604_;
}
}
}
}
else
{
lean_dec_ref(v_type_5501_);
lean_dec_ref(v_params_5500_);
lean_dec_ref(v_k_5495_);
lean_dec_ref(v_decl_5494_);
lean_dec_ref(v_code_5487_);
return v___x_5504_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go___boxed(lean_object* v_assignment_5699_, lean_object* v_code_5700_, lean_object* v_a_5701_, lean_object* v_a_5702_, lean_object* v_a_5703_, lean_object* v_a_5704_, lean_object* v_a_5705_){
_start:
{
lean_object* v_res_5706_; 
v_res_5706_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go(v_assignment_5699_, v_code_5700_, v_a_5701_, v_a_5702_, v_a_5703_, v_a_5704_);
lean_dec(v_a_5704_);
lean_dec_ref(v_a_5703_);
lean_dec(v_a_5702_);
lean_dec_ref(v_a_5701_);
lean_dec_ref(v_assignment_5699_);
return v_res_5706_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__5___boxed(lean_object* v_resultType_5707_, lean_object* v_discrVal_5708_, lean_object* v_discr_5709_, lean_object* v_assignment_5710_, lean_object* v_i_5711_, lean_object* v_as_5712_, lean_object* v___y_5713_, lean_object* v___y_5714_, lean_object* v___y_5715_, lean_object* v___y_5716_, lean_object* v___y_5717_){
_start:
{
lean_object* v_res_5718_; 
v_res_5718_ = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__5(v_resultType_5707_, v_discrVal_5708_, v_discr_5709_, v_assignment_5710_, v_i_5711_, v_as_5712_, v___y_5713_, v___y_5714_, v___y_5715_, v___y_5716_);
lean_dec(v___y_5716_);
lean_dec_ref(v___y_5715_);
lean_dec(v___y_5714_);
lean_dec_ref(v___y_5713_);
lean_dec_ref(v_assignment_5710_);
lean_dec(v_discrVal_5708_);
return v_res_5718_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1(lean_object* v_00_u03b2_5719_, lean_object* v_m_5720_, lean_object* v_a_5721_){
_start:
{
lean_object* v___x_5722_; 
v___x_5722_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1___redArg(v_m_5720_, v_a_5721_);
return v___x_5722_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1___boxed(lean_object* v_00_u03b2_5723_, lean_object* v_m_5724_, lean_object* v_a_5725_){
_start:
{
lean_object* v_res_5726_; 
v_res_5726_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1(v_00_u03b2_5723_, v_m_5724_, v_a_5725_);
lean_dec(v_a_5725_);
lean_dec_ref(v_m_5724_);
return v_res_5726_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__4(lean_object* v_as_5727_, size_t v_i_5728_, size_t v_stop_5729_, lean_object* v_b_5730_, lean_object* v___y_5731_, lean_object* v___y_5732_, lean_object* v___y_5733_, lean_object* v___y_5734_){
_start:
{
lean_object* v___x_5736_; 
v___x_5736_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__4___redArg(v_as_5727_, v_i_5728_, v_stop_5729_, v_b_5730_);
return v___x_5736_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__4___boxed(lean_object* v_as_5737_, lean_object* v_i_5738_, lean_object* v_stop_5739_, lean_object* v_b_5740_, lean_object* v___y_5741_, lean_object* v___y_5742_, lean_object* v___y_5743_, lean_object* v___y_5744_, lean_object* v___y_5745_){
_start:
{
size_t v_i_boxed_5746_; size_t v_stop_boxed_5747_; lean_object* v_res_5748_; 
v_i_boxed_5746_ = lean_unbox_usize(v_i_5738_);
lean_dec(v_i_5738_);
v_stop_boxed_5747_ = lean_unbox_usize(v_stop_5739_);
lean_dec(v_stop_5739_);
v_res_5748_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__4(v_as_5737_, v_i_boxed_5746_, v_stop_boxed_5747_, v_b_5740_, v___y_5741_, v___y_5742_, v___y_5743_, v___y_5744_);
lean_dec(v___y_5744_);
lean_dec_ref(v___y_5743_);
lean_dec(v___y_5742_);
lean_dec_ref(v___y_5741_);
lean_dec_ref(v_as_5737_);
return v_res_5748_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1_spec__1(lean_object* v_00_u03b2_5749_, lean_object* v_a_5750_, lean_object* v_x_5751_){
_start:
{
lean_object* v___x_5752_; 
v___x_5752_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1_spec__1___redArg(v_a_5750_, v_x_5751_);
return v___x_5752_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1_spec__1___boxed(lean_object* v_00_u03b2_5753_, lean_object* v_a_5754_, lean_object* v_x_5755_){
_start:
{
lean_object* v_res_5756_; 
v_res_5756_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1_spec__1(v_00_u03b2_5753_, v_a_5754_, v_x_5755_);
lean_dec(v_x_5755_);
lean_dec(v_a_5754_);
return v_res_5756_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__0___redArg(lean_object* v_f_5757_, lean_object* v_v_5758_, lean_object* v___y_5759_, lean_object* v___y_5760_, lean_object* v___y_5761_, lean_object* v___y_5762_){
_start:
{
if (lean_ptr_tag(v_v_5758_) == 0)
{
lean_object* v_code_5764_; lean_object* v___x_5766_; uint8_t v_isShared_5767_; uint8_t v_isSharedCheck_5788_; 
v_code_5764_ = lean_ctor_get(v_v_5758_, 0);
v_isSharedCheck_5788_ = !lean_is_exclusive(v_v_5758_);
if (v_isSharedCheck_5788_ == 0)
{
v___x_5766_ = v_v_5758_;
v_isShared_5767_ = v_isSharedCheck_5788_;
goto v_resetjp_5765_;
}
else
{
lean_inc(v_code_5764_);
lean_dec(v_v_5758_);
v___x_5766_ = lean_box(0);
v_isShared_5767_ = v_isSharedCheck_5788_;
goto v_resetjp_5765_;
}
v_resetjp_5765_:
{
lean_object* v___x_5768_; 
lean_inc(v___y_5762_);
lean_inc_ref(v___y_5761_);
lean_inc(v___y_5760_);
lean_inc_ref(v___y_5759_);
v___x_5768_ = lean_apply_6(v_f_5757_, v_code_5764_, v___y_5759_, v___y_5760_, v___y_5761_, v___y_5762_, lean_box(0));
if (lean_ptr_tag(v___x_5768_) == 0)
{
lean_object* v_a_5769_; lean_object* v___x_5771_; uint8_t v_isShared_5772_; uint8_t v_isSharedCheck_5779_; 
v_a_5769_ = lean_ctor_get(v___x_5768_, 0);
v_isSharedCheck_5779_ = !lean_is_exclusive(v___x_5768_);
if (v_isSharedCheck_5779_ == 0)
{
v___x_5771_ = v___x_5768_;
v_isShared_5772_ = v_isSharedCheck_5779_;
goto v_resetjp_5770_;
}
else
{
lean_inc(v_a_5769_);
lean_dec(v___x_5768_);
v___x_5771_ = lean_box(0);
v_isShared_5772_ = v_isSharedCheck_5779_;
goto v_resetjp_5770_;
}
v_resetjp_5770_:
{
lean_object* v___x_5774_; 
if (v_isShared_5767_ == 0)
{
lean_ctor_set(v___x_5766_, 0, v_a_5769_);
v___x_5774_ = v___x_5766_;
goto v_reusejp_5773_;
}
else
{
lean_object* v_reuseFailAlloc_5778_; 
v_reuseFailAlloc_5778_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5778_, 0, v_a_5769_);
v___x_5774_ = v_reuseFailAlloc_5778_;
goto v_reusejp_5773_;
}
v_reusejp_5773_:
{
lean_object* v___x_5776_; 
if (v_isShared_5772_ == 0)
{
lean_ctor_set(v___x_5771_, 0, v___x_5774_);
v___x_5776_ = v___x_5771_;
goto v_reusejp_5775_;
}
else
{
lean_object* v_reuseFailAlloc_5777_; 
v_reuseFailAlloc_5777_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5777_, 0, v___x_5774_);
v___x_5776_ = v_reuseFailAlloc_5777_;
goto v_reusejp_5775_;
}
v_reusejp_5775_:
{
return v___x_5776_;
}
}
}
}
else
{
lean_object* v_a_5780_; lean_object* v___x_5782_; uint8_t v_isShared_5783_; uint8_t v_isSharedCheck_5787_; 
lean_del_object(v___x_5766_);
v_a_5780_ = lean_ctor_get(v___x_5768_, 0);
v_isSharedCheck_5787_ = !lean_is_exclusive(v___x_5768_);
if (v_isSharedCheck_5787_ == 0)
{
v___x_5782_ = v___x_5768_;
v_isShared_5783_ = v_isSharedCheck_5787_;
goto v_resetjp_5781_;
}
else
{
lean_inc(v_a_5780_);
lean_dec(v___x_5768_);
v___x_5782_ = lean_box(0);
v_isShared_5783_ = v_isSharedCheck_5787_;
goto v_resetjp_5781_;
}
v_resetjp_5781_:
{
lean_object* v___x_5785_; 
if (v_isShared_5783_ == 0)
{
v___x_5785_ = v___x_5782_;
goto v_reusejp_5784_;
}
else
{
lean_object* v_reuseFailAlloc_5786_; 
v_reuseFailAlloc_5786_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5786_, 0, v_a_5780_);
v___x_5785_ = v_reuseFailAlloc_5786_;
goto v_reusejp_5784_;
}
v_reusejp_5784_:
{
return v___x_5785_;
}
}
}
}
}
else
{
lean_object* v___x_5789_; 
lean_dec_ref(v_f_5757_);
v___x_5789_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5789_, 0, v_v_5758_);
return v___x_5789_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__0___redArg___boxed(lean_object* v_f_5790_, lean_object* v_v_5791_, lean_object* v___y_5792_, lean_object* v___y_5793_, lean_object* v___y_5794_, lean_object* v___y_5795_, lean_object* v___y_5796_){
_start:
{
lean_object* v_res_5797_; 
v_res_5797_ = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__0___redArg(v_f_5790_, v_v_5791_, v___y_5792_, v___y_5793_, v___y_5794_, v___y_5795_);
lean_dec(v___y_5795_);
lean_dec_ref(v___y_5794_);
lean_dec(v___y_5793_);
lean_dec_ref(v___y_5792_);
return v_res_5797_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__0(uint8_t v_pu_5798_, lean_object* v_f_5799_, lean_object* v_v_5800_, lean_object* v___y_5801_, lean_object* v___y_5802_, lean_object* v___y_5803_, lean_object* v___y_5804_){
_start:
{
lean_object* v___x_5806_; 
v___x_5806_ = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__0___redArg(v_f_5799_, v_v_5800_, v___y_5801_, v___y_5802_, v___y_5803_, v___y_5804_);
return v___x_5806_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__0___boxed(lean_object* v_pu_5807_, lean_object* v_f_5808_, lean_object* v_v_5809_, lean_object* v___y_5810_, lean_object* v___y_5811_, lean_object* v___y_5812_, lean_object* v___y_5813_, lean_object* v___y_5814_){
_start:
{
uint8_t v_pu_boxed_5815_; lean_object* v_res_5816_; 
v_pu_boxed_5815_ = lean_unbox(v_pu_5807_);
v_res_5816_ = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__0(v_pu_boxed_5815_, v_f_5808_, v_v_5809_, v___y_5810_, v___y_5811_, v___y_5812_, v___y_5813_);
lean_dec(v___y_5813_);
lean_dec_ref(v___y_5812_);
lean_dec(v___y_5811_);
lean_dec_ref(v___y_5810_);
return v_res_5816_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__3(lean_object* v_x_5817_, lean_object* v_x_5818_){
_start:
{
if (!lean_is_scalar(v_x_5818_))
{
lean_object* v_key_5819_; lean_object* v_value_5820_; lean_object* v_tail_5821_; lean_object* v___x_5822_; lean_object* v___x_5823_; 
v_key_5819_ = lean_ctor_get(v_x_5818_, 0);
v_value_5820_ = lean_ctor_get(v_x_5818_, 1);
v_tail_5821_ = lean_ctor_get(v_x_5818_, 2);
lean_inc(v_value_5820_);
lean_inc(v_key_5819_);
v___x_5822_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5822_, 0, v_key_5819_);
lean_ctor_set(v___x_5822_, 1, v_value_5820_);
v___x_5823_ = lean_array_push(v_x_5817_, v___x_5822_);
v_x_5817_ = v___x_5823_;
v_x_5818_ = v_tail_5821_;
goto _start;
}
else
{
return v_x_5817_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__3___boxed(lean_object* v_x_5825_, lean_object* v_x_5826_){
_start:
{
lean_object* v_res_5827_; 
v_res_5827_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__3(v_x_5825_, v_x_5826_);
lean_dec(v_x_5826_);
return v_res_5827_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__4(lean_object* v_as_5828_, size_t v_i_5829_, size_t v_stop_5830_, lean_object* v_b_5831_){
_start:
{
uint8_t v___x_5832_; 
v___x_5832_ = lean_usize_dec_eq(v_i_5829_, v_stop_5830_);
if (v___x_5832_ == 0)
{
lean_object* v___x_5833_; lean_object* v___x_5834_; size_t v___x_5835_; size_t v___x_5836_; 
v___x_5833_ = lean_array_uget_borrowed(v_as_5828_, v_i_5829_);
v___x_5834_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__3(v_b_5831_, v___x_5833_);
v___x_5835_ = ((size_t)1ULL);
v___x_5836_ = lean_usize_add(v_i_5829_, v___x_5835_);
v_i_5829_ = v___x_5836_;
v_b_5831_ = v___x_5834_;
goto _start;
}
else
{
return v_b_5831_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__4___boxed(lean_object* v_as_5838_, lean_object* v_i_5839_, lean_object* v_stop_5840_, lean_object* v_b_5841_){
_start:
{
size_t v_i_boxed_5842_; size_t v_stop_boxed_5843_; lean_object* v_res_5844_; 
v_i_boxed_5842_ = lean_unbox_usize(v_i_5839_);
lean_dec(v_i_5839_);
v_stop_boxed_5843_ = lean_unbox_usize(v_stop_5840_);
lean_dec(v_stop_5840_);
v_res_5844_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__4(v_as_5838_, v_i_boxed_5842_, v_stop_boxed_5843_, v_b_5841_);
lean_dec_ref(v_as_5838_);
return v_res_5844_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__1(uint8_t v_a_5845_, size_t v_sz_5846_, size_t v_i_5847_, lean_object* v_bs_5848_, lean_object* v___y_5849_, lean_object* v___y_5850_, lean_object* v___y_5851_, lean_object* v___y_5852_){
_start:
{
uint8_t v___x_5854_; 
v___x_5854_ = lean_usize_dec_lt(v_i_5847_, v_sz_5846_);
if (v___x_5854_ == 0)
{
lean_object* v___x_5855_; 
v___x_5855_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5855_, 0, v_bs_5848_);
return v___x_5855_;
}
else
{
lean_object* v_v_5856_; lean_object* v_fst_5857_; lean_object* v_snd_5858_; lean_object* v___x_5860_; uint8_t v_isShared_5861_; uint8_t v_isSharedCheck_5882_; 
v_v_5856_ = lean_array_uget(v_bs_5848_, v_i_5847_);
v_fst_5857_ = lean_ctor_get(v_v_5856_, 0);
v_snd_5858_ = lean_ctor_get(v_v_5856_, 1);
v_isSharedCheck_5882_ = !lean_is_exclusive(v_v_5856_);
if (v_isSharedCheck_5882_ == 0)
{
v___x_5860_ = v_v_5856_;
v_isShared_5861_ = v_isSharedCheck_5882_;
goto v_resetjp_5859_;
}
else
{
lean_inc(v_snd_5858_);
lean_inc(v_fst_5857_);
lean_dec(v_v_5856_);
v___x_5860_ = lean_box(0);
v_isShared_5861_ = v_isSharedCheck_5882_;
goto v_resetjp_5859_;
}
v_resetjp_5859_:
{
lean_object* v___x_5862_; lean_object* v_bs_x27_5863_; lean_object* v___x_5864_; 
v___x_5862_ = lean_unsigned_to_nat(0u);
v_bs_x27_5863_ = lean_array_uset(v_bs_5848_, v_i_5847_, v___x_5862_);
v___x_5864_ = l_Lean_Compiler_LCNF_getBinderName(v_fst_5857_, v___y_5849_, v___y_5850_, v___y_5851_, v___y_5852_);
if (lean_ptr_tag(v___x_5864_) == 0)
{
lean_object* v_a_5865_; lean_object* v___x_5866_; lean_object* v___x_5868_; 
v_a_5865_ = lean_ctor_get(v___x_5864_, 0);
lean_inc(v_a_5865_);
lean_dec_ref_known(v___x_5864_, 1);
v___x_5866_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_a_5865_, v_a_5845_);
if (v_isShared_5861_ == 0)
{
lean_ctor_set(v___x_5860_, 0, v___x_5866_);
v___x_5868_ = v___x_5860_;
goto v_reusejp_5867_;
}
else
{
lean_object* v_reuseFailAlloc_5873_; 
v_reuseFailAlloc_5873_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5873_, 0, v___x_5866_);
lean_ctor_set(v_reuseFailAlloc_5873_, 1, v_snd_5858_);
v___x_5868_ = v_reuseFailAlloc_5873_;
goto v_reusejp_5867_;
}
v_reusejp_5867_:
{
size_t v___x_5869_; size_t v___x_5870_; lean_object* v___x_5871_; 
v___x_5869_ = ((size_t)1ULL);
v___x_5870_ = lean_usize_add(v_i_5847_, v___x_5869_);
v___x_5871_ = lean_array_uset(v_bs_x27_5863_, v_i_5847_, v___x_5868_);
v_i_5847_ = v___x_5870_;
v_bs_5848_ = v___x_5871_;
goto _start;
}
}
else
{
lean_object* v_a_5874_; lean_object* v___x_5876_; uint8_t v_isShared_5877_; uint8_t v_isSharedCheck_5881_; 
lean_dec_ref(v_bs_x27_5863_);
lean_del_object(v___x_5860_);
lean_dec(v_snd_5858_);
v_a_5874_ = lean_ctor_get(v___x_5864_, 0);
v_isSharedCheck_5881_ = !lean_is_exclusive(v___x_5864_);
if (v_isSharedCheck_5881_ == 0)
{
v___x_5876_ = v___x_5864_;
v_isShared_5877_ = v_isSharedCheck_5881_;
goto v_resetjp_5875_;
}
else
{
lean_inc(v_a_5874_);
lean_dec(v___x_5864_);
v___x_5876_ = lean_box(0);
v_isShared_5877_ = v_isSharedCheck_5881_;
goto v_resetjp_5875_;
}
v_resetjp_5875_:
{
lean_object* v___x_5879_; 
if (v_isShared_5877_ == 0)
{
v___x_5879_ = v___x_5876_;
goto v_reusejp_5878_;
}
else
{
lean_object* v_reuseFailAlloc_5880_; 
v_reuseFailAlloc_5880_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5880_, 0, v_a_5874_);
v___x_5879_ = v_reuseFailAlloc_5880_;
goto v_reusejp_5878_;
}
v_reusejp_5878_:
{
return v___x_5879_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__1___boxed(lean_object* v_a_5883_, lean_object* v_sz_5884_, lean_object* v_i_5885_, lean_object* v_bs_5886_, lean_object* v___y_5887_, lean_object* v___y_5888_, lean_object* v___y_5889_, lean_object* v___y_5890_, lean_object* v___y_5891_){
_start:
{
uint8_t v_a_1920__boxed_5892_; size_t v_sz_boxed_5893_; size_t v_i_boxed_5894_; lean_object* v_res_5895_; 
v_a_1920__boxed_5892_ = lean_unbox(v_a_5883_);
v_sz_boxed_5893_ = lean_unbox_usize(v_sz_5884_);
lean_dec(v_sz_5884_);
v_i_boxed_5894_ = lean_unbox_usize(v_i_5885_);
lean_dec(v_i_5885_);
v_res_5895_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__1(v_a_1920__boxed_5892_, v_sz_boxed_5893_, v_i_boxed_5894_, v_bs_5886_, v___y_5887_, v___y_5888_, v___y_5889_, v___y_5890_);
lean_dec(v___y_5890_);
lean_dec_ref(v___y_5889_);
lean_dec(v___y_5888_);
lean_dec_ref(v___y_5887_);
return v_res_5895_;
}
}
LEAN_EXPORT lean_object* l_Prod_repr___at___00Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2_spec__2___redArg(lean_object* v_x_5896_){
_start:
{
lean_object* v_fst_5897_; lean_object* v_snd_5898_; lean_object* v___x_5900_; uint8_t v_isShared_5901_; uint8_t v_isSharedCheck_5921_; 
v_fst_5897_ = lean_ctor_get(v_x_5896_, 0);
v_snd_5898_ = lean_ctor_get(v_x_5896_, 1);
v_isSharedCheck_5921_ = !lean_is_exclusive(v_x_5896_);
if (v_isSharedCheck_5921_ == 0)
{
v___x_5900_ = v_x_5896_;
v_isShared_5901_ = v_isSharedCheck_5921_;
goto v_resetjp_5899_;
}
else
{
lean_inc(v_snd_5898_);
lean_inc(v_fst_5897_);
lean_dec(v_x_5896_);
v___x_5900_ = lean_box(0);
v_isShared_5901_ = v_isSharedCheck_5921_;
goto v_resetjp_5899_;
}
v_resetjp_5899_:
{
lean_object* v___x_5902_; lean_object* v___x_5903_; lean_object* v___x_5904_; lean_object* v___x_5906_; 
v___x_5902_ = l_String_quote(v_fst_5897_);
v___x_5903_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_5903_, 0, v___x_5902_);
v___x_5904_ = lean_box(0);
if (v_isShared_5901_ == 0)
{
lean_ctor_set_tag(v___x_5900_, 1);
lean_ctor_set(v___x_5900_, 1, v___x_5904_);
lean_ctor_set(v___x_5900_, 0, v___x_5903_);
v___x_5906_ = v___x_5900_;
goto v_reusejp_5905_;
}
else
{
lean_object* v_reuseFailAlloc_5920_; 
v_reuseFailAlloc_5920_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5920_, 0, v___x_5903_);
lean_ctor_set(v_reuseFailAlloc_5920_, 1, v___x_5904_);
v___x_5906_ = v_reuseFailAlloc_5920_;
goto v_reusejp_5905_;
}
v_reusejp_5905_:
{
lean_object* v___x_5907_; lean_object* v___x_5908_; lean_object* v___x_5909_; lean_object* v___x_5910_; lean_object* v___x_5911_; lean_object* v___x_5912_; lean_object* v___x_5913_; lean_object* v___x_5914_; lean_object* v___x_5915_; lean_object* v___x_5916_; lean_object* v___x_5917_; uint8_t v___x_5918_; lean_object* v___x_5919_; 
v___x_5907_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat(v_snd_5898_);
v___x_5908_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5908_, 0, v___x_5907_);
lean_ctor_set(v___x_5908_, 1, v___x_5906_);
v___x_5909_ = l_List_reverse___redArg(v___x_5908_);
v___x_5910_ = ((lean_object*)(l_List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0___redArg___closed__5));
v___x_5911_ = l_Std_Format_joinSep___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat_spec__3(v___x_5909_, v___x_5910_);
v___x_5912_ = lean_obj_once(&l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__7, &l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__7_once, _init_l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__7);
v___x_5913_ = ((lean_object*)(l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__8));
v___x_5914_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5914_, 0, v___x_5913_);
lean_ctor_set(v___x_5914_, 1, v___x_5911_);
v___x_5915_ = ((lean_object*)(l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__9));
v___x_5916_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5916_, 0, v___x_5914_);
lean_ctor_set(v___x_5916_, 1, v___x_5915_);
v___x_5917_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5917_, 0, v___x_5912_);
lean_ctor_set(v___x_5917_, 1, v___x_5916_);
v___x_5918_ = 0;
v___x_5919_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5919_, 0, v___x_5917_);
lean_ctor_set_uint8(v___x_5919_, sizeof(void*)*1, v___x_5918_);
return v___x_5919_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2_spec__3_spec__4_spec__7(lean_object* v_x_5922_, lean_object* v_x_5923_, lean_object* v_x_5924_){
_start:
{
if (!lean_is_scalar(v_x_5924_))
{
lean_object* v_head_5925_; lean_object* v_tail_5926_; lean_object* v___x_5928_; uint8_t v_isShared_5929_; uint8_t v_isSharedCheck_5936_; 
v_head_5925_ = lean_ctor_get(v_x_5924_, 0);
v_tail_5926_ = lean_ctor_get(v_x_5924_, 1);
v_isSharedCheck_5936_ = !lean_is_exclusive(v_x_5924_);
if (v_isSharedCheck_5936_ == 0)
{
v___x_5928_ = v_x_5924_;
v_isShared_5929_ = v_isSharedCheck_5936_;
goto v_resetjp_5927_;
}
else
{
lean_inc(v_tail_5926_);
lean_inc(v_head_5925_);
lean_dec(v_x_5924_);
v___x_5928_ = lean_box(0);
v_isShared_5929_ = v_isSharedCheck_5936_;
goto v_resetjp_5927_;
}
v_resetjp_5927_:
{
lean_object* v___x_5931_; 
lean_inc(v_x_5922_);
if (v_isShared_5929_ == 0)
{
lean_ctor_set_tag(v___x_5928_, 5);
lean_ctor_set(v___x_5928_, 1, v_x_5922_);
lean_ctor_set(v___x_5928_, 0, v_x_5923_);
v___x_5931_ = v___x_5928_;
goto v_reusejp_5930_;
}
else
{
lean_object* v_reuseFailAlloc_5935_; 
v_reuseFailAlloc_5935_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5935_, 0, v_x_5923_);
lean_ctor_set(v_reuseFailAlloc_5935_, 1, v_x_5922_);
v___x_5931_ = v_reuseFailAlloc_5935_;
goto v_reusejp_5930_;
}
v_reusejp_5930_:
{
lean_object* v___x_5932_; lean_object* v___x_5933_; 
v___x_5932_ = l_Prod_repr___at___00Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2_spec__2___redArg(v_head_5925_);
v___x_5933_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5933_, 0, v___x_5931_);
lean_ctor_set(v___x_5933_, 1, v___x_5932_);
v_x_5923_ = v___x_5933_;
v_x_5924_ = v_tail_5926_;
goto _start;
}
}
}
else
{
lean_dec(v_x_5922_);
return v_x_5923_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2_spec__3_spec__4(lean_object* v_x_5937_, lean_object* v_x_5938_, lean_object* v_x_5939_){
_start:
{
if (!lean_is_scalar(v_x_5939_))
{
lean_object* v_head_5940_; lean_object* v_tail_5941_; lean_object* v___x_5943_; uint8_t v_isShared_5944_; uint8_t v_isSharedCheck_5951_; 
v_head_5940_ = lean_ctor_get(v_x_5939_, 0);
v_tail_5941_ = lean_ctor_get(v_x_5939_, 1);
v_isSharedCheck_5951_ = !lean_is_exclusive(v_x_5939_);
if (v_isSharedCheck_5951_ == 0)
{
v___x_5943_ = v_x_5939_;
v_isShared_5944_ = v_isSharedCheck_5951_;
goto v_resetjp_5942_;
}
else
{
lean_inc(v_tail_5941_);
lean_inc(v_head_5940_);
lean_dec(v_x_5939_);
v___x_5943_ = lean_box(0);
v_isShared_5944_ = v_isSharedCheck_5951_;
goto v_resetjp_5942_;
}
v_resetjp_5942_:
{
lean_object* v___x_5946_; 
lean_inc(v_x_5937_);
if (v_isShared_5944_ == 0)
{
lean_ctor_set_tag(v___x_5943_, 5);
lean_ctor_set(v___x_5943_, 1, v_x_5937_);
lean_ctor_set(v___x_5943_, 0, v_x_5938_);
v___x_5946_ = v___x_5943_;
goto v_reusejp_5945_;
}
else
{
lean_object* v_reuseFailAlloc_5950_; 
v_reuseFailAlloc_5950_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5950_, 0, v_x_5938_);
lean_ctor_set(v_reuseFailAlloc_5950_, 1, v_x_5937_);
v___x_5946_ = v_reuseFailAlloc_5950_;
goto v_reusejp_5945_;
}
v_reusejp_5945_:
{
lean_object* v___x_5947_; lean_object* v___x_5948_; lean_object* v___x_5949_; 
v___x_5947_ = l_Prod_repr___at___00Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2_spec__2___redArg(v_head_5940_);
v___x_5948_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5948_, 0, v___x_5946_);
lean_ctor_set(v___x_5948_, 1, v___x_5947_);
v___x_5949_ = l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2_spec__3_spec__4_spec__7(v_x_5937_, v___x_5948_, v_tail_5941_);
return v___x_5949_;
}
}
}
else
{
lean_dec(v_x_5937_);
return v_x_5938_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2_spec__3(lean_object* v_x_5952_, lean_object* v_x_5953_){
_start:
{
if (!lean_is_scalar(v_x_5952_))
{
lean_object* v_tail_5955_; 
v_tail_5955_ = lean_ctor_get(v_x_5952_, 1);
if (!lean_is_scalar(v_tail_5955_))
{
lean_object* v_head_5958_; lean_object* v___x_5959_; lean_object* v___x_5960_; 
lean_inc_ref(v_tail_5955_);
v_head_5958_ = lean_ctor_get(v_x_5952_, 0);
lean_inc(v_head_5958_);
lean_dec_ref_known(v_x_5952_, 2);
v___x_5959_ = l_Prod_repr___at___00Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2_spec__2___redArg(v_head_5958_);
v___x_5960_ = l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2_spec__3_spec__4(v_x_5953_, v___x_5959_, v_tail_5955_);
return v___x_5960_;
}
else
{
lean_object* v_head_5956_; lean_object* v___x_5957_; 
lean_dec(v_x_5953_);
v_head_5956_ = lean_ctor_get(v_x_5952_, 0);
lean_inc(v_head_5956_);
lean_dec_ref_known(v_x_5952_, 2);
v___x_5957_ = l_Prod_repr___at___00Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2_spec__2___redArg(v_head_5956_);
return v___x_5957_;
}
}
else
{
lean_object* v___x_5954_; 
lean_dec(v_x_5953_);
v___x_5954_ = lean_box(0);
return v___x_5954_;
}
}
}
static lean_object* _init_l_Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2___closed__1(void){
_start:
{
lean_object* v___x_5962_; lean_object* v___x_5963_; 
v___x_5962_ = ((lean_object*)(l_Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2___closed__0));
v___x_5963_ = lean_string_length(v___x_5962_);
return v___x_5963_;
}
}
static lean_object* _init_l_Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2___closed__2(void){
_start:
{
lean_object* v___x_5964_; lean_object* v___x_5965_; 
v___x_5964_ = lean_obj_once(&l_Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2___closed__1, &l_Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2___closed__1_once, _init_l_Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2___closed__1);
v___x_5965_ = lean_nat_to_int(v___x_5964_);
return v___x_5965_;
}
}
LEAN_EXPORT lean_object* l_Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2(lean_object* v_xs_5971_){
_start:
{
lean_object* v___x_5972_; lean_object* v___x_5973_; uint8_t v___x_5974_; 
v___x_5972_ = lean_array_get_size(v_xs_5971_);
v___x_5973_ = lean_unsigned_to_nat(0u);
v___x_5974_ = lean_nat_dec_eq(v___x_5972_, v___x_5973_);
if (v___x_5974_ == 0)
{
lean_object* v___x_5975_; lean_object* v___x_5976_; lean_object* v___x_5977_; lean_object* v___x_5978_; lean_object* v___x_5979_; lean_object* v___x_5980_; lean_object* v___x_5981_; lean_object* v___x_5982_; lean_object* v___x_5983_; lean_object* v___x_5984_; 
v___x_5975_ = lean_array_to_list(v_xs_5971_);
v___x_5976_ = ((lean_object*)(l_List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0___redArg___closed__5));
v___x_5977_ = l_Std_Format_joinSep___at___00Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2_spec__3(v___x_5975_, v___x_5976_);
v___x_5978_ = lean_obj_once(&l_Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2___closed__2, &l_Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2___closed__2_once, _init_l_Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2___closed__2);
v___x_5979_ = ((lean_object*)(l_Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2___closed__3));
v___x_5980_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5980_, 0, v___x_5979_);
lean_ctor_set(v___x_5980_, 1, v___x_5977_);
v___x_5981_ = ((lean_object*)(l_List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0___redArg___closed__10));
v___x_5982_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5982_, 0, v___x_5980_);
lean_ctor_set(v___x_5982_, 1, v___x_5981_);
v___x_5983_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5983_, 0, v___x_5978_);
lean_ctor_set(v___x_5983_, 1, v___x_5982_);
v___x_5984_ = l_Std_Format_fill(v___x_5983_);
return v___x_5984_;
}
else
{
lean_object* v___x_5985_; 
lean_dec_ref(v_xs_5971_);
v___x_5985_ = ((lean_object*)(l_Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2___closed__5));
return v___x_5985_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_elimDead(lean_object* v_assignment_5988_, lean_object* v_decl_5989_, lean_object* v_a_5990_, lean_object* v_a_5991_, lean_object* v_a_5992_, lean_object* v_a_5993_){
_start:
{
lean_object* v___y_5996_; lean_object* v___y_5997_; lean_object* v___y_5998_; lean_object* v___y_5999_; lean_object* v_toCold_6029_; lean_object* v_options_6030_; uint8_t v_hasTrace_6031_; 
v_toCold_6029_ = lean_ctor_get(v_a_5992_, 0);
v_options_6030_ = lean_ctor_get(v_toCold_6029_, 2);
v_hasTrace_6031_ = lean_ctor_get_uint8(v_options_6030_, sizeof(void*)*1);
if (v_hasTrace_6031_ == 0)
{
v___y_5996_ = v_a_5990_;
v___y_5997_ = v_a_5991_;
v___y_5998_ = v_a_5992_;
v___y_5999_ = v_a_5993_;
goto v___jp_5995_;
}
else
{
lean_object* v_inheritedTraceOptions_6032_; lean_object* v_cls_6033_; uint8_t v___y_6035_; lean_object* v___y_6036_; lean_object* v___x_6072_; uint8_t v___x_6073_; 
v_inheritedTraceOptions_6032_ = lean_ctor_get(v_toCold_6029_, 11);
v_cls_6033_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__2));
v___x_6072_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__6, &l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__6_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__6);
v___x_6073_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_6032_, v_options_6030_, v___x_6072_);
if (v___x_6073_ == 0)
{
v___y_5996_ = v_a_5990_;
v___y_5997_ = v_a_5991_;
v___y_5998_ = v_a_5992_;
v___y_5999_ = v_a_5993_;
goto v___jp_5995_;
}
else
{
lean_object* v_size_6074_; lean_object* v_buckets_6075_; lean_object* v___x_6076_; lean_object* v___x_6077_; lean_object* v___x_6078_; uint8_t v___x_6079_; 
v_size_6074_ = lean_ctor_get(v_assignment_5988_, 0);
v_buckets_6075_ = lean_ctor_get(v_assignment_5988_, 1);
v___x_6076_ = lean_mk_empty_array_with_capacity(v_size_6074_);
v___x_6077_ = lean_unsigned_to_nat(0u);
v___x_6078_ = lean_array_get_size(v_buckets_6075_);
v___x_6079_ = lean_nat_dec_lt(v___x_6077_, v___x_6078_);
if (v___x_6079_ == 0)
{
v___y_6035_ = v___x_6073_;
v___y_6036_ = v___x_6076_;
goto v___jp_6034_;
}
else
{
size_t v___x_6080_; size_t v___x_6081_; lean_object* v___x_6082_; 
v___x_6080_ = ((size_t)0ULL);
v___x_6081_ = lean_usize_of_nat(v___x_6078_);
v___x_6082_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__4(v_buckets_6075_, v___x_6080_, v___x_6081_, v___x_6076_);
v___y_6035_ = v___x_6073_;
v___y_6036_ = v___x_6082_;
goto v___jp_6034_;
}
}
v___jp_6034_:
{
size_t v_sz_6037_; size_t v___x_6038_; lean_object* v___x_6039_; 
v_sz_6037_ = lean_array_size(v___y_6036_);
v___x_6038_ = ((size_t)0ULL);
v___x_6039_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__1(v___y_6035_, v_sz_6037_, v___x_6038_, v___y_6036_, v_a_5990_, v_a_5991_, v_a_5992_, v_a_5993_);
if (lean_ptr_tag(v___x_6039_) == 0)
{
lean_object* v_toSignature_6040_; lean_object* v_a_6041_; lean_object* v_name_6042_; lean_object* v___x_6043_; lean_object* v___x_6044_; lean_object* v___x_6045_; lean_object* v___x_6046_; lean_object* v___x_6047_; lean_object* v___x_6048_; lean_object* v___x_6049_; lean_object* v___x_6050_; lean_object* v___x_6051_; lean_object* v___x_6052_; lean_object* v___x_6053_; lean_object* v___x_6054_; lean_object* v___x_6055_; 
v_toSignature_6040_ = lean_ctor_get(v_decl_5989_, 0);
v_a_6041_ = lean_ctor_get(v___x_6039_, 0);
lean_inc(v_a_6041_);
lean_dec_ref_known(v___x_6039_, 1);
v_name_6042_ = lean_ctor_get(v_toSignature_6040_, 0);
v___x_6043_ = ((lean_object*)(l_Lean_Compiler_LCNF_UnreachableBranches_elimDead___closed__0));
lean_inc(v_name_6042_);
v___x_6044_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_6042_, v___y_6035_);
v___x_6045_ = lean_string_append(v___x_6043_, v___x_6044_);
lean_dec_ref(v___x_6044_);
v___x_6046_ = ((lean_object*)(l_Lean_Compiler_LCNF_UnreachableBranches_elimDead___closed__1));
v___x_6047_ = lean_string_append(v___x_6045_, v___x_6046_);
v___x_6048_ = l_Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2(v_a_6041_);
v___x_6049_ = l_Std_Format_defWidth;
v___x_6050_ = lean_unsigned_to_nat(0u);
v___x_6051_ = l_Std_Format_pretty(v___x_6048_, v___x_6049_, v___x_6050_, v___x_6050_);
v___x_6052_ = lean_string_append(v___x_6047_, v___x_6051_);
lean_dec_ref(v___x_6051_);
v___x_6053_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_6053_, 0, v___x_6052_);
v___x_6054_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6054_, 0, v___x_6053_);
v___x_6055_ = l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__2(v_cls_6033_, v___x_6054_, v_a_5990_, v_a_5991_, v_a_5992_, v_a_5993_);
if (lean_ptr_tag(v___x_6055_) == 0)
{
lean_dec_ref_known(v___x_6055_, 1);
v___y_5996_ = v_a_5990_;
v___y_5997_ = v_a_5991_;
v___y_5998_ = v_a_5992_;
v___y_5999_ = v_a_5993_;
goto v___jp_5995_;
}
else
{
lean_object* v_a_6056_; lean_object* v___x_6058_; uint8_t v_isShared_6059_; uint8_t v_isSharedCheck_6063_; 
lean_dec_ref(v_decl_5989_);
lean_dec_ref(v_assignment_5988_);
v_a_6056_ = lean_ctor_get(v___x_6055_, 0);
v_isSharedCheck_6063_ = !lean_is_exclusive(v___x_6055_);
if (v_isSharedCheck_6063_ == 0)
{
v___x_6058_ = v___x_6055_;
v_isShared_6059_ = v_isSharedCheck_6063_;
goto v_resetjp_6057_;
}
else
{
lean_inc(v_a_6056_);
lean_dec(v___x_6055_);
v___x_6058_ = lean_box(0);
v_isShared_6059_ = v_isSharedCheck_6063_;
goto v_resetjp_6057_;
}
v_resetjp_6057_:
{
lean_object* v___x_6061_; 
if (v_isShared_6059_ == 0)
{
v___x_6061_ = v___x_6058_;
goto v_reusejp_6060_;
}
else
{
lean_object* v_reuseFailAlloc_6062_; 
v_reuseFailAlloc_6062_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6062_, 0, v_a_6056_);
v___x_6061_ = v_reuseFailAlloc_6062_;
goto v_reusejp_6060_;
}
v_reusejp_6060_:
{
return v___x_6061_;
}
}
}
}
else
{
lean_object* v_a_6064_; lean_object* v___x_6066_; uint8_t v_isShared_6067_; uint8_t v_isSharedCheck_6071_; 
lean_dec_ref(v_decl_5989_);
lean_dec_ref(v_assignment_5988_);
v_a_6064_ = lean_ctor_get(v___x_6039_, 0);
v_isSharedCheck_6071_ = !lean_is_exclusive(v___x_6039_);
if (v_isSharedCheck_6071_ == 0)
{
v___x_6066_ = v___x_6039_;
v_isShared_6067_ = v_isSharedCheck_6071_;
goto v_resetjp_6065_;
}
else
{
lean_inc(v_a_6064_);
lean_dec(v___x_6039_);
v___x_6066_ = lean_box(0);
v_isShared_6067_ = v_isSharedCheck_6071_;
goto v_resetjp_6065_;
}
v_resetjp_6065_:
{
lean_object* v___x_6069_; 
if (v_isShared_6067_ == 0)
{
v___x_6069_ = v___x_6066_;
goto v_reusejp_6068_;
}
else
{
lean_object* v_reuseFailAlloc_6070_; 
v_reuseFailAlloc_6070_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6070_, 0, v_a_6064_);
v___x_6069_ = v_reuseFailAlloc_6070_;
goto v_reusejp_6068_;
}
v_reusejp_6068_:
{
return v___x_6069_;
}
}
}
}
}
v___jp_5995_:
{
lean_object* v_toSignature_6000_; lean_object* v_value_6001_; uint8_t v_recursive_6002_; lean_object* v_inlineAttr_x3f_6003_; lean_object* v___x_6005_; uint8_t v_isShared_6006_; uint8_t v_isSharedCheck_6028_; 
v_toSignature_6000_ = lean_ctor_get(v_decl_5989_, 0);
v_value_6001_ = lean_ctor_get(v_decl_5989_, 1);
v_recursive_6002_ = lean_ctor_get_uint8(v_decl_5989_, sizeof(void*)*3);
v_inlineAttr_x3f_6003_ = lean_ctor_get(v_decl_5989_, 2);
v_isSharedCheck_6028_ = !lean_is_exclusive(v_decl_5989_);
if (v_isSharedCheck_6028_ == 0)
{
v___x_6005_ = v_decl_5989_;
v_isShared_6006_ = v_isSharedCheck_6028_;
goto v_resetjp_6004_;
}
else
{
lean_inc(v_inlineAttr_x3f_6003_);
lean_inc(v_value_6001_);
lean_inc(v_toSignature_6000_);
lean_dec(v_decl_5989_);
v___x_6005_ = lean_box(0);
v_isShared_6006_ = v_isSharedCheck_6028_;
goto v_resetjp_6004_;
}
v_resetjp_6004_:
{
lean_object* v___x_6007_; lean_object* v___x_6008_; 
v___x_6007_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go___boxed), 7, 1);
lean_closure_set(v___x_6007_, 0, v_assignment_5988_);
v___x_6008_ = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__0___redArg(v___x_6007_, v_value_6001_, v___y_5996_, v___y_5997_, v___y_5998_, v___y_5999_);
if (lean_ptr_tag(v___x_6008_) == 0)
{
lean_object* v_a_6009_; lean_object* v___x_6011_; uint8_t v_isShared_6012_; uint8_t v_isSharedCheck_6019_; 
v_a_6009_ = lean_ctor_get(v___x_6008_, 0);
v_isSharedCheck_6019_ = !lean_is_exclusive(v___x_6008_);
if (v_isSharedCheck_6019_ == 0)
{
v___x_6011_ = v___x_6008_;
v_isShared_6012_ = v_isSharedCheck_6019_;
goto v_resetjp_6010_;
}
else
{
lean_inc(v_a_6009_);
lean_dec(v___x_6008_);
v___x_6011_ = lean_box(0);
v_isShared_6012_ = v_isSharedCheck_6019_;
goto v_resetjp_6010_;
}
v_resetjp_6010_:
{
lean_object* v___x_6014_; 
if (v_isShared_6006_ == 0)
{
lean_ctor_set(v___x_6005_, 1, v_a_6009_);
v___x_6014_ = v___x_6005_;
goto v_reusejp_6013_;
}
else
{
lean_object* v_reuseFailAlloc_6018_; 
v_reuseFailAlloc_6018_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_6018_, 0, v_toSignature_6000_);
lean_ctor_set(v_reuseFailAlloc_6018_, 1, v_a_6009_);
lean_ctor_set(v_reuseFailAlloc_6018_, 2, v_inlineAttr_x3f_6003_);
lean_ctor_set_uint8(v_reuseFailAlloc_6018_, sizeof(void*)*3, v_recursive_6002_);
v___x_6014_ = v_reuseFailAlloc_6018_;
goto v_reusejp_6013_;
}
v_reusejp_6013_:
{
lean_object* v___x_6016_; 
if (v_isShared_6012_ == 0)
{
lean_ctor_set(v___x_6011_, 0, v___x_6014_);
v___x_6016_ = v___x_6011_;
goto v_reusejp_6015_;
}
else
{
lean_object* v_reuseFailAlloc_6017_; 
v_reuseFailAlloc_6017_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6017_, 0, v___x_6014_);
v___x_6016_ = v_reuseFailAlloc_6017_;
goto v_reusejp_6015_;
}
v_reusejp_6015_:
{
return v___x_6016_;
}
}
}
}
else
{
lean_object* v_a_6020_; lean_object* v___x_6022_; uint8_t v_isShared_6023_; uint8_t v_isSharedCheck_6027_; 
lean_del_object(v___x_6005_);
lean_dec(v_inlineAttr_x3f_6003_);
lean_dec_ref(v_toSignature_6000_);
v_a_6020_ = lean_ctor_get(v___x_6008_, 0);
v_isSharedCheck_6027_ = !lean_is_exclusive(v___x_6008_);
if (v_isSharedCheck_6027_ == 0)
{
v___x_6022_ = v___x_6008_;
v_isShared_6023_ = v_isSharedCheck_6027_;
goto v_resetjp_6021_;
}
else
{
lean_inc(v_a_6020_);
lean_dec(v___x_6008_);
v___x_6022_ = lean_box(0);
v_isShared_6023_ = v_isSharedCheck_6027_;
goto v_resetjp_6021_;
}
v_resetjp_6021_:
{
lean_object* v___x_6025_; 
if (v_isShared_6023_ == 0)
{
v___x_6025_ = v___x_6022_;
goto v_reusejp_6024_;
}
else
{
lean_object* v_reuseFailAlloc_6026_; 
v_reuseFailAlloc_6026_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6026_, 0, v_a_6020_);
v___x_6025_ = v_reuseFailAlloc_6026_;
goto v_reusejp_6024_;
}
v_reusejp_6024_:
{
return v___x_6025_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_elimDead___boxed(lean_object* v_assignment_6083_, lean_object* v_decl_6084_, lean_object* v_a_6085_, lean_object* v_a_6086_, lean_object* v_a_6087_, lean_object* v_a_6088_, lean_object* v_a_6089_){
_start:
{
lean_object* v_res_6090_; 
v_res_6090_ = l_Lean_Compiler_LCNF_UnreachableBranches_elimDead(v_assignment_6083_, v_decl_6084_, v_a_6085_, v_a_6086_, v_a_6087_, v_a_6088_);
lean_dec(v_a_6088_);
lean_dec_ref(v_a_6087_);
lean_dec(v_a_6086_);
lean_dec_ref(v_a_6085_);
return v_res_6090_;
}
}
LEAN_EXPORT lean_object* l_Prod_repr___at___00Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2_spec__2(lean_object* v_x_6091_, lean_object* v_x_6092_){
_start:
{
lean_object* v___x_6093_; 
v___x_6093_ = l_Prod_repr___at___00Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2_spec__2___redArg(v_x_6091_);
return v___x_6093_;
}
}
LEAN_EXPORT lean_object* l_Prod_repr___at___00Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2_spec__2___boxed(lean_object* v_x_6094_, lean_object* v_x_6095_){
_start:
{
lean_object* v_res_6096_; 
v_res_6096_ = l_Prod_repr___at___00Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2_spec__2(v_x_6094_, v_x_6095_);
lean_dec(v_x_6095_);
return v_res_6096_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__0(size_t v_sz_6097_, size_t v_i_6098_, lean_object* v_bs_6099_){
_start:
{
uint8_t v___x_6100_; 
v___x_6100_ = lean_usize_dec_lt(v_i_6098_, v_sz_6097_);
if (v___x_6100_ == 0)
{
return v_bs_6099_;
}
else
{
lean_object* v_v_6101_; lean_object* v_toSignature_6102_; lean_object* v_name_6103_; lean_object* v___x_6104_; lean_object* v_bs_x27_6105_; size_t v___x_6106_; size_t v___x_6107_; lean_object* v___x_6108_; 
v_v_6101_ = lean_array_uget_borrowed(v_bs_6099_, v_i_6098_);
v_toSignature_6102_ = lean_ctor_get(v_v_6101_, 0);
v_name_6103_ = lean_ctor_get(v_toSignature_6102_, 0);
lean_inc(v_name_6103_);
v___x_6104_ = lean_unsigned_to_nat(0u);
v_bs_x27_6105_ = lean_array_uset(v_bs_6099_, v_i_6098_, v___x_6104_);
v___x_6106_ = ((size_t)1ULL);
v___x_6107_ = lean_usize_add(v_i_6098_, v___x_6106_);
v___x_6108_ = lean_array_uset(v_bs_x27_6105_, v_i_6098_, v_name_6103_);
v_i_6098_ = v___x_6107_;
v_bs_6099_ = v___x_6108_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__0___boxed(lean_object* v_sz_6110_, lean_object* v_i_6111_, lean_object* v_bs_6112_){
_start:
{
size_t v_sz_boxed_6113_; size_t v_i_boxed_6114_; lean_object* v_res_6115_; 
v_sz_boxed_6113_ = lean_unbox_usize(v_sz_6110_);
lean_dec(v_sz_6110_);
v_i_boxed_6114_ = lean_unbox_usize(v_i_6111_);
lean_dec(v_i_6111_);
v_res_6115_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__0(v_sz_boxed_6113_, v_i_boxed_6114_, v_bs_6112_);
return v_res_6115_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__1(lean_object* v_a_6116_, lean_object* v_a_6117_){
_start:
{
if (!lean_is_scalar(v_a_6116_))
{
lean_object* v_head_6119_; lean_object* v_tail_6120_; lean_object* v___x_6122_; uint8_t v_isShared_6123_; uint8_t v_isSharedCheck_6129_; 
v_head_6119_ = lean_ctor_get(v_a_6116_, 0);
v_tail_6120_ = lean_ctor_get(v_a_6116_, 1);
v_isSharedCheck_6129_ = !lean_is_exclusive(v_a_6116_);
if (v_isSharedCheck_6129_ == 0)
{
v___x_6122_ = v_a_6116_;
v_isShared_6123_ = v_isSharedCheck_6129_;
goto v_resetjp_6121_;
}
else
{
lean_inc(v_tail_6120_);
lean_inc(v_head_6119_);
lean_dec(v_a_6116_);
v___x_6122_ = lean_box(0);
v_isShared_6123_ = v_isSharedCheck_6129_;
goto v_resetjp_6121_;
}
v_resetjp_6121_:
{
lean_object* v___x_6124_; lean_object* v___x_6126_; 
v___x_6124_ = l_Lean_MessageData_ofName(v_head_6119_);
if (v_isShared_6123_ == 0)
{
lean_ctor_set(v___x_6122_, 1, v_a_6117_);
lean_ctor_set(v___x_6122_, 0, v___x_6124_);
v___x_6126_ = v___x_6122_;
goto v_reusejp_6125_;
}
else
{
lean_object* v_reuseFailAlloc_6128_; 
v_reuseFailAlloc_6128_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6128_, 0, v___x_6124_);
lean_ctor_set(v_reuseFailAlloc_6128_, 1, v_a_6117_);
v___x_6126_ = v_reuseFailAlloc_6128_;
goto v_reusejp_6125_;
}
v_reusejp_6125_:
{
v_a_6116_ = v_tail_6120_;
v_a_6117_ = v___x_6126_;
goto _start;
}
}
}
else
{
lean_object* v___x_6118_; 
v___x_6118_ = l_List_reverse___redArg(v_a_6117_);
return v___x_6118_;
}
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Decl_elimDeadBranches___lam__0___closed__1(void){
_start:
{
lean_object* v___x_6131_; lean_object* v___x_6132_; 
v___x_6131_ = ((lean_object*)(l_Lean_Compiler_LCNF_Decl_elimDeadBranches___lam__0___closed__0));
v___x_6132_ = l_Lean_stringToMessageData(v___x_6131_);
return v___x_6132_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Decl_elimDeadBranches___lam__0(lean_object* v___y_6133_, lean_object* v_x_6134_, lean_object* v___y_6135_, lean_object* v___y_6136_, lean_object* v___y_6137_, lean_object* v___y_6138_, lean_object* v___y_6139_, lean_object* v___y_6140_){
_start:
{
lean_object* v___x_6142_; size_t v_sz_6143_; size_t v___x_6144_; lean_object* v___x_6145_; lean_object* v___x_6146_; lean_object* v___x_6147_; lean_object* v___x_6148_; lean_object* v___x_6149_; lean_object* v___x_6150_; lean_object* v___x_6151_; 
v___x_6142_ = lean_obj_once(&l_Lean_Compiler_LCNF_Decl_elimDeadBranches___lam__0___closed__1, &l_Lean_Compiler_LCNF_Decl_elimDeadBranches___lam__0___closed__1_once, _init_l_Lean_Compiler_LCNF_Decl_elimDeadBranches___lam__0___closed__1);
v_sz_6143_ = lean_array_size(v___y_6133_);
v___x_6144_ = ((size_t)0ULL);
v___x_6145_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__0(v_sz_6143_, v___x_6144_, v___y_6133_);
v___x_6146_ = lean_array_to_list(v___x_6145_);
v___x_6147_ = lean_box(0);
v___x_6148_ = l_List_mapTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__1(v___x_6146_, v___x_6147_);
v___x_6149_ = l_Lean_MessageData_ofList(v___x_6148_);
v___x_6150_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_6150_, 0, v___x_6142_);
lean_ctor_set(v___x_6150_, 1, v___x_6149_);
v___x_6151_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6151_, 0, v___x_6150_);
return v___x_6151_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Decl_elimDeadBranches___lam__0___boxed(lean_object* v___y_6152_, lean_object* v_x_6153_, lean_object* v___y_6154_, lean_object* v___y_6155_, lean_object* v___y_6156_, lean_object* v___y_6157_, lean_object* v___y_6158_, lean_object* v___y_6159_, lean_object* v___y_6160_){
_start:
{
lean_object* v_res_6161_; 
v_res_6161_ = l_Lean_Compiler_LCNF_Decl_elimDeadBranches___lam__0(v___y_6152_, v_x_6153_, v___y_6154_, v___y_6155_, v___y_6156_, v___y_6157_, v___y_6158_, v___y_6159_);
lean_dec(v___y_6159_);
lean_dec_ref(v___y_6158_);
lean_dec(v___y_6157_);
lean_dec_ref(v___y_6156_);
lean_dec(v___y_6155_);
lean_dec_ref(v___y_6154_);
lean_dec_ref(v_x_6153_);
return v_res_6161_;
}
}
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_Decl_elimDeadBranches___lam__1(lean_object* v_l_6164_, lean_object* v_r_6165_){
_start:
{
lean_object* v_toSignature_6166_; lean_object* v_toSignature_6167_; lean_object* v_name_6168_; lean_object* v_name_6169_; uint8_t v___x_6170_; lean_object* v___x_6171_; lean_object* v___x_6172_; lean_object* v___x_6173_; lean_object* v___x_6174_; uint8_t v___x_6175_; lean_object* v___x_6176_; lean_object* v___x_6177_; lean_object* v___x_6178_; lean_object* v___x_6179_; lean_object* v___x_6180_; uint8_t v___x_6181_; 
v_toSignature_6166_ = lean_ctor_get(v_l_6164_, 0);
v_toSignature_6167_ = lean_ctor_get(v_r_6165_, 0);
v_name_6168_ = lean_ctor_get(v_toSignature_6166_, 0);
lean_inc(v_name_6168_);
v_name_6169_ = lean_ctor_get(v_toSignature_6167_, 0);
lean_inc(v_name_6169_);
v___x_6170_ = 0;
v___x_6171_ = l_Lean_Compiler_LCNF_Decl_size(v___x_6170_, v_l_6164_);
lean_dec_ref(v_l_6164_);
v___x_6172_ = lean_alloc_closure((void*)(l_instDecidableEqNat___boxed), 2, 0);
v___x_6173_ = ((lean_object*)(l_Lean_Compiler_LCNF_Decl_elimDeadBranches___lam__1___closed__0));
v___x_6174_ = ((lean_object*)(l_Lean_Compiler_LCNF_Decl_elimDeadBranches___lam__1___closed__1));
v___x_6175_ = 1;
v___x_6176_ = l_Lean_Name_toString(v_name_6168_, v___x_6175_);
v___x_6177_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6177_, 0, v___x_6171_);
lean_ctor_set(v___x_6177_, 1, v___x_6176_);
v___x_6178_ = l_Lean_Compiler_LCNF_Decl_size(v___x_6170_, v_r_6165_);
lean_dec_ref(v_r_6165_);
v___x_6179_ = l_Lean_Name_toString(v_name_6169_, v___x_6175_);
v___x_6180_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6180_, 0, v___x_6178_);
lean_ctor_set(v___x_6180_, 1, v___x_6179_);
v___x_6181_ = l_Prod_Lex_instDecidableRelOfDecidableEq___redArg(v___x_6172_, v___x_6173_, v___x_6174_, v___x_6177_, v___x_6180_);
return v___x_6181_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Decl_elimDeadBranches___lam__1___boxed(lean_object* v_l_6182_, lean_object* v_r_6183_){
_start:
{
uint8_t v_res_6184_; lean_object* v_r_6185_; 
v_res_6184_ = l_Lean_Compiler_LCNF_Decl_elimDeadBranches___lam__1(v_l_6182_, v_r_6183_);
v_r_6185_ = lean_box(v_res_6184_);
return v_r_6185_;
}
}
static lean_object* _init_l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_6186_; 
v___x_6186_ = l_Lean_Compiler_LCNF_instInhabitedDecl_default___redArg();
return v___x_6186_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__2___redArg(lean_object* v___y_6187_, lean_object* v_n_6188_, lean_object* v_j_6189_, lean_object* v_a_6190_){
_start:
{
lean_object* v_zero_6191_; uint8_t v_isZero_6192_; 
v_zero_6191_ = lean_unsigned_to_nat(0u);
v_isZero_6192_ = lean_nat_dec_eq(v_j_6189_, v_zero_6191_);
if (v_isZero_6192_ == 1)
{
lean_dec(v_j_6189_);
return v_a_6190_;
}
else
{
lean_object* v___x_6193_; lean_object* v___x_6194_; lean_object* v___x_6195_; lean_object* v_toSignature_6196_; uint8_t v_safe_6197_; lean_object* v_one_6198_; lean_object* v_n_6199_; 
v___x_6193_ = lean_nat_sub(v_n_6188_, v_j_6189_);
v___x_6194_ = lean_obj_once(&l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__2___redArg___closed__0, &l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__2___redArg___closed__0_once, _init_l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__2___redArg___closed__0);
v___x_6195_ = lean_array_get_borrowed(v___x_6194_, v___y_6187_, v___x_6193_);
lean_dec(v___x_6193_);
v_toSignature_6196_ = lean_ctor_get(v___x_6195_, 0);
v_safe_6197_ = lean_ctor_get_uint8(v_toSignature_6196_, sizeof(void*)*4);
v_one_6198_ = lean_unsigned_to_nat(1u);
v_n_6199_ = lean_nat_sub(v_j_6189_, v_one_6198_);
lean_dec(v_j_6189_);
if (v_safe_6197_ == 0)
{
lean_object* v___x_6200_; lean_object* v___x_6201_; 
v___x_6200_ = lean_box(1);
v___x_6201_ = lean_array_push(v_a_6190_, v___x_6200_);
v_j_6189_ = v_n_6199_;
v_a_6190_ = v___x_6201_;
goto _start;
}
else
{
lean_object* v___x_6203_; lean_object* v___x_6204_; 
v___x_6203_ = lean_box(0);
v___x_6204_ = lean_array_push(v_a_6190_, v___x_6203_);
v_j_6189_ = v_n_6199_;
v_a_6190_ = v___x_6204_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__2___redArg___boxed(lean_object* v___y_6206_, lean_object* v_n_6207_, lean_object* v_j_6208_, lean_object* v_a_6209_){
_start:
{
lean_object* v_res_6210_; 
v_res_6210_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__2___redArg(v___y_6206_, v_n_6207_, v_j_6208_, v_a_6209_);
lean_dec(v_n_6207_);
lean_dec_ref(v___y_6206_);
return v_res_6210_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__4___redArg(lean_object* v___x_6211_, size_t v_sz_6212_, size_t v_i_6213_, lean_object* v_bs_6214_, lean_object* v___y_6215_, lean_object* v___y_6216_, lean_object* v___y_6217_, lean_object* v___y_6218_){
_start:
{
uint8_t v___x_6220_; 
v___x_6220_ = lean_usize_dec_lt(v_i_6213_, v_sz_6212_);
if (v___x_6220_ == 0)
{
lean_object* v___x_6221_; 
v___x_6221_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6221_, 0, v_bs_6214_);
return v___x_6221_;
}
else
{
lean_object* v_v_6222_; lean_object* v_toSignature_6223_; uint8_t v_safe_6224_; lean_object* v___x_6225_; lean_object* v_bs_x27_6226_; lean_object* v_a_6228_; 
v_v_6222_ = lean_array_uget(v_bs_6214_, v_i_6213_);
v_toSignature_6223_ = lean_ctor_get(v_v_6222_, 0);
v_safe_6224_ = lean_ctor_get_uint8(v_toSignature_6223_, sizeof(void*)*4);
v___x_6225_ = lean_unsigned_to_nat(0u);
v_bs_x27_6226_ = lean_array_uset(v_bs_6214_, v_i_6213_, v___x_6225_);
if (v_safe_6224_ == 0)
{
v_a_6228_ = v_v_6222_;
goto v___jp_6227_;
}
else
{
lean_object* v___x_6233_; lean_object* v___x_6234_; lean_object* v___x_6235_; lean_object* v___x_6236_; 
v___x_6233_ = lean_obj_once(&l_Lean_Compiler_LCNF_UnreachableBranches_getAssignment___redArg___closed__0, &l_Lean_Compiler_LCNF_UnreachableBranches_getAssignment___redArg___closed__0_once, _init_l_Lean_Compiler_LCNF_UnreachableBranches_getAssignment___redArg___closed__0);
v___x_6234_ = lean_usize_to_nat(v_i_6213_);
v___x_6235_ = lean_array_get_borrowed(v___x_6233_, v___x_6211_, v___x_6234_);
lean_dec(v___x_6234_);
lean_inc(v___x_6235_);
v___x_6236_ = l_Lean_Compiler_LCNF_UnreachableBranches_elimDead(v___x_6235_, v_v_6222_, v___y_6215_, v___y_6216_, v___y_6217_, v___y_6218_);
if (lean_ptr_tag(v___x_6236_) == 0)
{
lean_object* v_a_6237_; 
v_a_6237_ = lean_ctor_get(v___x_6236_, 0);
lean_inc(v_a_6237_);
lean_dec_ref_known(v___x_6236_, 1);
v_a_6228_ = v_a_6237_;
goto v___jp_6227_;
}
else
{
lean_object* v_a_6238_; lean_object* v___x_6240_; uint8_t v_isShared_6241_; uint8_t v_isSharedCheck_6245_; 
lean_dec_ref(v_bs_x27_6226_);
v_a_6238_ = lean_ctor_get(v___x_6236_, 0);
v_isSharedCheck_6245_ = !lean_is_exclusive(v___x_6236_);
if (v_isSharedCheck_6245_ == 0)
{
v___x_6240_ = v___x_6236_;
v_isShared_6241_ = v_isSharedCheck_6245_;
goto v_resetjp_6239_;
}
else
{
lean_inc(v_a_6238_);
lean_dec(v___x_6236_);
v___x_6240_ = lean_box(0);
v_isShared_6241_ = v_isSharedCheck_6245_;
goto v_resetjp_6239_;
}
v_resetjp_6239_:
{
lean_object* v___x_6243_; 
if (v_isShared_6241_ == 0)
{
v___x_6243_ = v___x_6240_;
goto v_reusejp_6242_;
}
else
{
lean_object* v_reuseFailAlloc_6244_; 
v_reuseFailAlloc_6244_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6244_, 0, v_a_6238_);
v___x_6243_ = v_reuseFailAlloc_6244_;
goto v_reusejp_6242_;
}
v_reusejp_6242_:
{
return v___x_6243_;
}
}
}
}
v___jp_6227_:
{
size_t v___x_6229_; size_t v___x_6230_; lean_object* v___x_6231_; 
v___x_6229_ = ((size_t)1ULL);
v___x_6230_ = lean_usize_add(v_i_6213_, v___x_6229_);
v___x_6231_ = lean_array_uset(v_bs_x27_6226_, v_i_6213_, v_a_6228_);
v_i_6213_ = v___x_6230_;
v_bs_6214_ = v___x_6231_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__4___redArg___boxed(lean_object* v___x_6246_, lean_object* v_sz_6247_, lean_object* v_i_6248_, lean_object* v_bs_6249_, lean_object* v___y_6250_, lean_object* v___y_6251_, lean_object* v___y_6252_, lean_object* v___y_6253_, lean_object* v___y_6254_){
_start:
{
size_t v_sz_boxed_6255_; size_t v_i_boxed_6256_; lean_object* v_res_6257_; 
v_sz_boxed_6255_ = lean_unbox_usize(v_sz_6247_);
lean_dec(v_sz_6247_);
v_i_boxed_6256_ = lean_unbox_usize(v_i_6248_);
lean_dec(v_i_6248_);
v_res_6257_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__4___redArg(v___x_6246_, v_sz_boxed_6255_, v_i_boxed_6256_, v_bs_6249_, v___y_6250_, v___y_6251_, v___y_6252_, v___y_6253_);
lean_dec(v___y_6253_);
lean_dec_ref(v___y_6252_);
lean_dec(v___y_6251_);
lean_dec_ref(v___y_6250_);
lean_dec_ref(v___x_6246_);
return v_res_6257_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5___redArg___lam__0(uint8_t v___x_6258_, lean_object* v_l_6259_, lean_object* v_r_6260_){
_start:
{
lean_object* v_toSignature_6261_; lean_object* v_toSignature_6262_; lean_object* v_name_6263_; lean_object* v_name_6264_; uint8_t v___x_6265_; lean_object* v___x_6266_; lean_object* v___x_6267_; lean_object* v___x_6268_; lean_object* v___x_6269_; lean_object* v___x_6270_; lean_object* v___x_6271_; lean_object* v___x_6272_; lean_object* v___x_6273_; lean_object* v___x_6274_; uint8_t v___x_6275_; 
v_toSignature_6261_ = lean_ctor_get(v_l_6259_, 0);
v_toSignature_6262_ = lean_ctor_get(v_r_6260_, 0);
v_name_6263_ = lean_ctor_get(v_toSignature_6261_, 0);
lean_inc(v_name_6263_);
v_name_6264_ = lean_ctor_get(v_toSignature_6262_, 0);
lean_inc(v_name_6264_);
v___x_6265_ = 0;
v___x_6266_ = l_Lean_Compiler_LCNF_Decl_size(v___x_6265_, v_l_6259_);
lean_dec_ref(v_l_6259_);
v___x_6267_ = lean_alloc_closure((void*)(l_instDecidableEqNat___boxed), 2, 0);
v___x_6268_ = ((lean_object*)(l_Lean_Compiler_LCNF_Decl_elimDeadBranches___lam__1___closed__0));
v___x_6269_ = ((lean_object*)(l_Lean_Compiler_LCNF_Decl_elimDeadBranches___lam__1___closed__1));
v___x_6270_ = l_Lean_Name_toString(v_name_6263_, v___x_6258_);
v___x_6271_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6271_, 0, v___x_6266_);
lean_ctor_set(v___x_6271_, 1, v___x_6270_);
v___x_6272_ = l_Lean_Compiler_LCNF_Decl_size(v___x_6265_, v_r_6260_);
lean_dec_ref(v_r_6260_);
v___x_6273_ = l_Lean_Name_toString(v_name_6264_, v___x_6258_);
v___x_6274_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6274_, 0, v___x_6272_);
lean_ctor_set(v___x_6274_, 1, v___x_6273_);
v___x_6275_ = l_Prod_Lex_instDecidableRelOfDecidableEq___redArg(v___x_6267_, v___x_6268_, v___x_6269_, v___x_6271_, v___x_6274_);
return v___x_6275_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5___redArg___lam__0___boxed(lean_object* v___x_6276_, lean_object* v_l_6277_, lean_object* v_r_6278_){
_start:
{
uint8_t v___x_11745__boxed_6279_; uint8_t v_res_6280_; lean_object* v_r_6281_; 
v___x_11745__boxed_6279_ = lean_unbox(v___x_6276_);
v_res_6280_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5___redArg___lam__0(v___x_11745__boxed_6279_, v_l_6277_, v_r_6278_);
v_r_6281_ = lean_box(v_res_6280_);
return v_r_6281_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5___redArg(lean_object* v_as_6282_, size_t v_lo_6283_, size_t v_hi_6284_, size_t v_i_6285_, size_t v_k_6286_){
_start:
{
uint8_t v___x_6287_; 
v___x_6287_ = lean_usize_dec_lt(v_k_6286_, v_hi_6284_);
if (v___x_6287_ == 0)
{
uint8_t v___x_6288_; 
v___x_6288_ = lean_usize_dec_eq(v_lo_6283_, v_hi_6284_);
if (v___x_6288_ == 0)
{
lean_object* v_as_6289_; uint8_t v___x_6290_; 
v_as_6289_ = lean_array_uswap(v_as_6282_, v_i_6285_, v_hi_6284_);
v___x_6290_ = lean_usize_dec_le(v_hi_6284_, v_i_6285_);
if (v___x_6290_ == 0)
{
lean_object* v___x_6291_; size_t v___x_6292_; size_t v___x_6293_; 
v___x_6291_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5___redArg(v_as_6289_, v_lo_6283_, v_i_6285_, v_lo_6283_, v_lo_6283_);
v___x_6292_ = ((size_t)1ULL);
v___x_6293_ = lean_usize_add(v_i_6285_, v___x_6292_);
v_as_6282_ = v___x_6291_;
v_lo_6283_ = v___x_6293_;
v_i_6285_ = v___x_6293_;
v_k_6286_ = v___x_6293_;
goto _start;
}
else
{
return v_as_6289_;
}
}
else
{
return v_as_6282_;
}
}
else
{
lean_object* v___y_6296_; uint8_t v___x_6308_; 
v___x_6308_ = lean_usize_dec_eq(v_k_6286_, v_lo_6283_);
if (v___x_6308_ == 0)
{
v___y_6296_ = v_as_6282_;
goto v___jp_6295_;
}
else
{
size_t v___x_6309_; size_t v___x_6310_; size_t v___x_6311_; size_t v_mid_6312_; lean_object* v___y_6314_; lean_object* v___y_6320_; lean_object* v___x_6325_; lean_object* v___x_6326_; uint8_t v___x_6327_; 
v___x_6309_ = lean_usize_sub(v_hi_6284_, v_lo_6283_);
v___x_6310_ = ((size_t)1ULL);
v___x_6311_ = lean_usize_shift_right(v___x_6309_, v___x_6310_);
v_mid_6312_ = lean_usize_add(v_lo_6283_, v___x_6311_);
v___x_6325_ = lean_array_uget_borrowed(v_as_6282_, v_mid_6312_);
v___x_6326_ = lean_array_uget_borrowed(v_as_6282_, v_lo_6283_);
lean_inc(v___x_6326_);
lean_inc(v___x_6325_);
v___x_6327_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5___redArg___lam__0(v___x_6287_, v___x_6325_, v___x_6326_);
if (v___x_6327_ == 0)
{
v___y_6320_ = v_as_6282_;
goto v___jp_6319_;
}
else
{
lean_object* v___x_6328_; 
v___x_6328_ = lean_array_uswap(v_as_6282_, v_lo_6283_, v_mid_6312_);
v___y_6320_ = v___x_6328_;
goto v___jp_6319_;
}
v___jp_6313_:
{
lean_object* v___x_6315_; lean_object* v___x_6316_; uint8_t v___x_6317_; 
v___x_6315_ = lean_array_uget_borrowed(v___y_6314_, v_mid_6312_);
v___x_6316_ = lean_array_uget_borrowed(v___y_6314_, v_hi_6284_);
lean_inc(v___x_6316_);
lean_inc(v___x_6315_);
v___x_6317_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5___redArg___lam__0(v___x_6287_, v___x_6315_, v___x_6316_);
if (v___x_6317_ == 0)
{
v___y_6296_ = v___y_6314_;
goto v___jp_6295_;
}
else
{
lean_object* v___x_6318_; 
v___x_6318_ = lean_array_uswap(v___y_6314_, v_mid_6312_, v_hi_6284_);
v___y_6296_ = v___x_6318_;
goto v___jp_6295_;
}
}
v___jp_6319_:
{
lean_object* v___x_6321_; lean_object* v___x_6322_; uint8_t v___x_6323_; 
v___x_6321_ = lean_array_uget_borrowed(v___y_6320_, v_hi_6284_);
v___x_6322_ = lean_array_uget_borrowed(v___y_6320_, v_lo_6283_);
lean_inc(v___x_6322_);
lean_inc(v___x_6321_);
v___x_6323_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5___redArg___lam__0(v___x_6287_, v___x_6321_, v___x_6322_);
if (v___x_6323_ == 0)
{
v___y_6314_ = v___y_6320_;
goto v___jp_6313_;
}
else
{
lean_object* v___x_6324_; 
v___x_6324_ = lean_array_uswap(v___y_6320_, v_lo_6283_, v_hi_6284_);
v___y_6314_ = v___x_6324_;
goto v___jp_6313_;
}
}
}
v___jp_6295_:
{
lean_object* v___x_6297_; lean_object* v___x_6298_; uint8_t v___x_6299_; 
v___x_6297_ = lean_array_uget_borrowed(v___y_6296_, v_k_6286_);
v___x_6298_ = lean_array_uget_borrowed(v___y_6296_, v_hi_6284_);
lean_inc(v___x_6298_);
lean_inc(v___x_6297_);
v___x_6299_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5___redArg___lam__0(v___x_6287_, v___x_6297_, v___x_6298_);
if (v___x_6299_ == 0)
{
size_t v___x_6300_; size_t v___x_6301_; 
v___x_6300_ = ((size_t)1ULL);
v___x_6301_ = lean_usize_add(v_k_6286_, v___x_6300_);
v_as_6282_ = v___y_6296_;
v_k_6286_ = v___x_6301_;
goto _start;
}
else
{
lean_object* v___x_6303_; size_t v___x_6304_; size_t v___x_6305_; size_t v___x_6306_; 
v___x_6303_ = lean_array_uswap(v___y_6296_, v_i_6285_, v_k_6286_);
v___x_6304_ = ((size_t)1ULL);
v___x_6305_ = lean_usize_add(v_i_6285_, v___x_6304_);
v___x_6306_ = lean_usize_add(v_k_6286_, v___x_6304_);
v_as_6282_ = v___x_6303_;
v_i_6285_ = v___x_6305_;
v_k_6286_ = v___x_6306_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5___redArg___boxed(lean_object* v_as_6329_, lean_object* v_lo_6330_, lean_object* v_hi_6331_, lean_object* v_i_6332_, lean_object* v_k_6333_){
_start:
{
size_t v_lo_boxed_6334_; size_t v_hi_boxed_6335_; size_t v_i_boxed_6336_; size_t v_k_boxed_6337_; lean_object* v_res_6338_; 
v_lo_boxed_6334_ = lean_unbox_usize(v_lo_6330_);
lean_dec(v_lo_6330_);
v_hi_boxed_6335_ = lean_unbox_usize(v_hi_6331_);
lean_dec(v_hi_6331_);
v_i_boxed_6336_ = lean_unbox_usize(v_i_6332_);
lean_dec(v_i_6332_);
v_k_boxed_6337_ = lean_unbox_usize(v_k_6333_);
lean_dec(v_k_6333_);
v_res_6338_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5___redArg(v_as_6329_, v_lo_boxed_6334_, v_hi_boxed_6335_, v_i_boxed_6336_, v_k_boxed_6337_);
return v_res_6338_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__3___redArg(lean_object* v___y_6339_, lean_object* v___x_6340_, lean_object* v_n_6341_, lean_object* v_j_6342_, lean_object* v_a_6343_){
_start:
{
lean_object* v_zero_6344_; uint8_t v_isZero_6345_; 
v_zero_6344_ = lean_unsigned_to_nat(0u);
v_isZero_6345_ = lean_nat_dec_eq(v_j_6342_, v_zero_6344_);
if (v_isZero_6345_ == 1)
{
lean_dec(v_j_6342_);
return v_a_6343_;
}
else
{
lean_object* v___x_6346_; lean_object* v___x_6347_; lean_object* v_toSignature_6348_; lean_object* v_name_6349_; lean_object* v___x_6350_; lean_object* v_one_6351_; lean_object* v_n_6352_; lean_object* v___x_6353_; lean_object* v___x_6354_; 
v___x_6346_ = lean_nat_sub(v_n_6341_, v_j_6342_);
v___x_6347_ = lean_array_fget_borrowed(v___y_6339_, v___x_6346_);
v_toSignature_6348_ = lean_ctor_get(v___x_6347_, 0);
v_name_6349_ = lean_ctor_get(v_toSignature_6348_, 0);
v___x_6350_ = lean_box(0);
v_one_6351_ = lean_unsigned_to_nat(1u);
v_n_6352_ = lean_nat_sub(v_j_6342_, v_one_6351_);
lean_dec(v_j_6342_);
v___x_6353_ = lean_array_get_borrowed(v___x_6350_, v___x_6340_, v___x_6346_);
lean_dec(v___x_6346_);
lean_inc(v___x_6353_);
lean_inc(v_name_6349_);
v___x_6354_ = l_Lean_Compiler_LCNF_UnreachableBranches_addFunctionSummary(v_a_6343_, v_name_6349_, v___x_6353_);
v_j_6342_ = v_n_6352_;
v_a_6343_ = v___x_6354_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__3___redArg___boxed(lean_object* v___y_6356_, lean_object* v___x_6357_, lean_object* v_n_6358_, lean_object* v_j_6359_, lean_object* v_a_6360_){
_start:
{
lean_object* v_res_6361_; 
v_res_6361_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__3___redArg(v___y_6356_, v___x_6357_, v_n_6358_, v_j_6359_, v_a_6360_);
lean_dec(v_n_6358_);
lean_dec_ref(v___x_6357_);
lean_dec_ref(v___y_6356_);
return v_res_6361_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Decl_elimDeadBranches___closed__0(void){
_start:
{
lean_object* v___x_6362_; lean_object* v___x_6363_; 
v___x_6362_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__4___closed__0_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__4___closed__0_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__4___closed__0_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_);
v___x_6363_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6363_, 0, v___x_6362_);
return v___x_6363_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Decl_elimDeadBranches___closed__1(void){
_start:
{
lean_object* v___x_6364_; lean_object* v___x_6365_; 
v___x_6364_ = lean_obj_once(&l_Lean_Compiler_LCNF_Decl_elimDeadBranches___closed__0, &l_Lean_Compiler_LCNF_Decl_elimDeadBranches___closed__0_once, _init_l_Lean_Compiler_LCNF_Decl_elimDeadBranches___closed__0);
v___x_6365_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6365_, 0, v___x_6364_);
lean_ctor_set(v___x_6365_, 1, v___x_6364_);
return v___x_6365_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Decl_elimDeadBranches(lean_object* v_decls_6369_, lean_object* v_a_6370_, lean_object* v_a_6371_, lean_object* v_a_6372_, lean_object* v_a_6373_){
_start:
{
lean_object* v___y_6376_; size_t v___y_6377_; lean_object* v___y_6378_; size_t v___y_6379_; lean_object* v___y_6380_; lean_object* v___y_6381_; lean_object* v___y_6416_; size_t v___y_6417_; lean_object* v___y_6418_; lean_object* v___y_6419_; lean_object* v___y_6420_; lean_object* v___y_6421_; lean_object* v___y_6422_; uint8_t v___y_6423_; lean_object* v___y_6424_; lean_object* v___y_6425_; uint8_t v___y_6426_; size_t v___y_6427_; lean_object* v___y_6428_; lean_object* v___y_6429_; lean_object* v_a_6430_; lean_object* v___y_6440_; size_t v___y_6441_; lean_object* v___y_6442_; lean_object* v___y_6443_; lean_object* v___y_6444_; lean_object* v___y_6445_; lean_object* v___y_6446_; uint8_t v___y_6447_; lean_object* v___y_6448_; lean_object* v___y_6449_; uint8_t v___y_6450_; size_t v___y_6451_; lean_object* v___y_6452_; lean_object* v___y_6453_; lean_object* v_a_6454_; lean_object* v___x_6466_; lean_object* v___y_6468_; size_t v___y_6469_; lean_object* v___y_6470_; lean_object* v___y_6471_; lean_object* v___y_6472_; lean_object* v___y_6473_; lean_object* v___y_6474_; uint8_t v___y_6475_; lean_object* v___y_6476_; uint8_t v___y_6477_; size_t v___y_6478_; lean_object* v___y_6479_; lean_object* v___y_6521_; lean_object* v___x_6545_; uint8_t v___x_6546_; 
v___x_6466_ = lean_unsigned_to_nat(0u);
v___x_6545_ = lean_array_get_size(v_decls_6369_);
v___x_6546_ = lean_nat_dec_eq(v___x_6545_, v___x_6466_);
if (v___x_6546_ == 0)
{
lean_object* v___f_6547_; lean_object* v___y_6549_; lean_object* v___y_6550_; lean_object* v___x_6558_; lean_object* v___x_6559_; lean_object* v___y_6561_; uint8_t v___x_6563_; 
v___f_6547_ = ((lean_object*)(l_Lean_Compiler_LCNF_Decl_elimDeadBranches___closed__3));
v___x_6558_ = lean_unsigned_to_nat(1u);
v___x_6559_ = lean_nat_sub(v___x_6545_, v___x_6558_);
v___x_6563_ = lean_nat_dec_le(v___x_6466_, v___x_6559_);
if (v___x_6563_ == 0)
{
lean_inc(v___x_6559_);
v___y_6561_ = v___x_6559_;
goto v___jp_6560_;
}
else
{
v___y_6561_ = v___x_6466_;
goto v___jp_6560_;
}
v___jp_6548_:
{
size_t v___x_6551_; lean_object* v___x_6552_; uint8_t v___x_6553_; 
v___x_6551_ = lean_usize_of_nat(v___x_6545_);
v___x_6552_ = lean_usize_to_nat(v___x_6551_);
v___x_6553_ = lean_nat_dec_eq(v___x_6552_, v___x_6545_);
lean_dec(v___x_6552_);
if (v___x_6553_ == 0)
{
lean_object* v___x_6554_; 
v___x_6554_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_6547_, v___x_6545_, v_decls_6369_, v___y_6549_, v___y_6550_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_6550_);
v___y_6521_ = v___x_6554_;
goto v___jp_6520_;
}
else
{
size_t v_lo_6555_; size_t v_hi_6556_; lean_object* v___x_6557_; 
v_lo_6555_ = lean_usize_of_nat(v___y_6549_);
lean_dec(v___y_6549_);
v_hi_6556_ = lean_usize_of_nat(v___y_6550_);
lean_dec(v___y_6550_);
v___x_6557_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5___redArg(v_decls_6369_, v_lo_6555_, v_hi_6556_, v_lo_6555_, v_lo_6555_);
v___y_6521_ = v___x_6557_;
goto v___jp_6520_;
}
}
v___jp_6560_:
{
uint8_t v___x_6562_; 
v___x_6562_ = lean_nat_dec_le(v___y_6561_, v___x_6559_);
if (v___x_6562_ == 0)
{
lean_dec(v___x_6559_);
lean_inc(v___y_6561_);
v___y_6549_ = v___y_6561_;
v___y_6550_ = v___y_6561_;
goto v___jp_6548_;
}
else
{
v___y_6549_ = v___y_6561_;
v___y_6550_ = v___x_6559_;
goto v___jp_6548_;
}
}
}
else
{
v___y_6521_ = v_decls_6369_;
goto v___jp_6520_;
}
v___jp_6375_:
{
if (lean_ptr_tag(v___y_6381_) == 0)
{
lean_object* v___x_6382_; lean_object* v_assignments_6383_; lean_object* v_funVals_6384_; lean_object* v___x_6385_; lean_object* v_env_6386_; lean_object* v_nextMacroScope_6387_; lean_object* v_ngen_6388_; lean_object* v_auxDeclNGen_6389_; lean_object* v_traceState_6390_; lean_object* v_recordedDeps_6391_; lean_object* v_messages_6392_; lean_object* v_infoState_6393_; lean_object* v_snapshotTasks_6394_; lean_object* v___x_6396_; uint8_t v_isShared_6397_; uint8_t v_isSharedCheck_6405_; 
lean_dec_ref_known(v___y_6381_, 1);
v___x_6382_ = lean_st_ref_get(v___y_6376_);
lean_dec(v___y_6376_);
v_assignments_6383_ = lean_ctor_get(v___x_6382_, 0);
lean_inc_ref(v_assignments_6383_);
v_funVals_6384_ = lean_ctor_get(v___x_6382_, 1);
lean_inc_ref(v_funVals_6384_);
lean_dec(v___x_6382_);
v___x_6385_ = lean_st_ref_take(v_a_6373_);
v_env_6386_ = lean_ctor_get(v___x_6385_, 0);
v_nextMacroScope_6387_ = lean_ctor_get(v___x_6385_, 1);
v_ngen_6388_ = lean_ctor_get(v___x_6385_, 2);
v_auxDeclNGen_6389_ = lean_ctor_get(v___x_6385_, 3);
v_traceState_6390_ = lean_ctor_get(v___x_6385_, 4);
v_recordedDeps_6391_ = lean_ctor_get(v___x_6385_, 6);
v_messages_6392_ = lean_ctor_get(v___x_6385_, 7);
v_infoState_6393_ = lean_ctor_get(v___x_6385_, 8);
v_snapshotTasks_6394_ = lean_ctor_get(v___x_6385_, 9);
v_isSharedCheck_6405_ = !lean_is_exclusive(v___x_6385_);
if (v_isSharedCheck_6405_ == 0)
{
lean_object* v_unused_6406_; 
v_unused_6406_ = lean_ctor_get(v___x_6385_, 5);
lean_dec(v_unused_6406_);
v___x_6396_ = v___x_6385_;
v_isShared_6397_ = v_isSharedCheck_6405_;
goto v_resetjp_6395_;
}
else
{
lean_inc(v_snapshotTasks_6394_);
lean_inc(v_infoState_6393_);
lean_inc(v_messages_6392_);
lean_inc(v_recordedDeps_6391_);
lean_inc(v_traceState_6390_);
lean_inc(v_auxDeclNGen_6389_);
lean_inc(v_ngen_6388_);
lean_inc(v_nextMacroScope_6387_);
lean_inc(v_env_6386_);
lean_dec(v___x_6385_);
v___x_6396_ = lean_box(0);
v_isShared_6397_ = v_isSharedCheck_6405_;
goto v_resetjp_6395_;
}
v_resetjp_6395_:
{
lean_object* v___x_6398_; lean_object* v___x_6399_; lean_object* v___x_6401_; 
lean_inc(v___y_6378_);
v___x_6398_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__3___redArg(v___y_6380_, v_funVals_6384_, v___y_6378_, v___y_6378_, v_env_6386_);
lean_dec(v___y_6378_);
lean_dec_ref(v_funVals_6384_);
v___x_6399_ = lean_obj_once(&l_Lean_Compiler_LCNF_Decl_elimDeadBranches___closed__1, &l_Lean_Compiler_LCNF_Decl_elimDeadBranches___closed__1_once, _init_l_Lean_Compiler_LCNF_Decl_elimDeadBranches___closed__1);
if (v_isShared_6397_ == 0)
{
lean_ctor_set(v___x_6396_, 5, v___x_6399_);
lean_ctor_set(v___x_6396_, 0, v___x_6398_);
v___x_6401_ = v___x_6396_;
goto v_reusejp_6400_;
}
else
{
lean_object* v_reuseFailAlloc_6404_; 
v_reuseFailAlloc_6404_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_6404_, 0, v___x_6398_);
lean_ctor_set(v_reuseFailAlloc_6404_, 1, v_nextMacroScope_6387_);
lean_ctor_set(v_reuseFailAlloc_6404_, 2, v_ngen_6388_);
lean_ctor_set(v_reuseFailAlloc_6404_, 3, v_auxDeclNGen_6389_);
lean_ctor_set(v_reuseFailAlloc_6404_, 4, v_traceState_6390_);
lean_ctor_set(v_reuseFailAlloc_6404_, 5, v___x_6399_);
lean_ctor_set(v_reuseFailAlloc_6404_, 6, v_recordedDeps_6391_);
lean_ctor_set(v_reuseFailAlloc_6404_, 7, v_messages_6392_);
lean_ctor_set(v_reuseFailAlloc_6404_, 8, v_infoState_6393_);
lean_ctor_set(v_reuseFailAlloc_6404_, 9, v_snapshotTasks_6394_);
v___x_6401_ = v_reuseFailAlloc_6404_;
goto v_reusejp_6400_;
}
v_reusejp_6400_:
{
lean_object* v___x_6402_; lean_object* v___x_6403_; 
v___x_6402_ = lean_st_ref_put(v_a_6373_, v___x_6401_);
v___x_6403_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__4___redArg(v_assignments_6383_, v___y_6377_, v___y_6379_, v___y_6380_, v_a_6370_, v_a_6371_, v_a_6372_, v_a_6373_);
lean_dec_ref(v_assignments_6383_);
return v___x_6403_;
}
}
}
else
{
lean_object* v_a_6407_; lean_object* v___x_6409_; uint8_t v_isShared_6410_; uint8_t v_isSharedCheck_6414_; 
lean_dec_ref(v___y_6380_);
lean_dec(v___y_6378_);
lean_dec(v___y_6376_);
v_a_6407_ = lean_ctor_get(v___y_6381_, 0);
v_isSharedCheck_6414_ = !lean_is_exclusive(v___y_6381_);
if (v_isSharedCheck_6414_ == 0)
{
v___x_6409_ = v___y_6381_;
v_isShared_6410_ = v_isSharedCheck_6414_;
goto v_resetjp_6408_;
}
else
{
lean_inc(v_a_6407_);
lean_dec(v___y_6381_);
v___x_6409_ = lean_box(0);
v_isShared_6410_ = v_isSharedCheck_6414_;
goto v_resetjp_6408_;
}
v_resetjp_6408_:
{
lean_object* v___x_6412_; 
if (v_isShared_6410_ == 0)
{
v___x_6412_ = v___x_6409_;
goto v_reusejp_6411_;
}
else
{
lean_object* v_reuseFailAlloc_6413_; 
v_reuseFailAlloc_6413_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6413_, 0, v_a_6407_);
v___x_6412_ = v_reuseFailAlloc_6413_;
goto v_reusejp_6411_;
}
v_reusejp_6411_:
{
return v___x_6412_;
}
}
}
}
v___jp_6415_:
{
lean_object* v___x_6431_; double v___x_6432_; double v___x_6433_; lean_object* v___x_6434_; lean_object* v___x_6435_; lean_object* v___x_6436_; lean_object* v___x_6437_; lean_object* v___x_6438_; 
v___x_6431_ = lean_io_get_num_heartbeats();
v___x_6432_ = lean_float_of_nat(v___y_6429_);
lean_dec(v___y_6429_);
v___x_6433_ = lean_float_of_nat(v___x_6431_);
lean_dec(v___x_6431_);
v___x_6434_ = lean_box_float(v___x_6432_);
v___x_6435_ = lean_box_float(v___x_6433_);
v___x_6436_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6436_, 0, v___x_6434_);
lean_ctor_set(v___x_6436_, 1, v___x_6435_);
v___x_6437_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6437_, 0, v_a_6430_);
lean_ctor_set(v___x_6437_, 1, v___x_6436_);
lean_inc_ref(v___y_6418_);
lean_inc(v___y_6422_);
v___x_6438_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2(v___y_6422_, v___y_6426_, v___y_6418_, v___y_6419_, v___y_6423_, v___y_6424_, v___y_6420_, v___x_6437_, v___y_6421_, v___y_6416_, v_a_6370_, v_a_6371_, v_a_6372_, v_a_6373_);
lean_dec_ref(v___y_6421_);
v___y_6376_ = v___y_6416_;
v___y_6377_ = v___y_6417_;
v___y_6378_ = v___y_6425_;
v___y_6379_ = v___y_6427_;
v___y_6380_ = v___y_6428_;
v___y_6381_ = v___x_6438_;
goto v___jp_6375_;
}
v___jp_6439_:
{
lean_object* v___x_6455_; double v___x_6456_; double v___x_6457_; double v___x_6458_; double v___x_6459_; double v___x_6460_; lean_object* v___x_6461_; lean_object* v___x_6462_; lean_object* v___x_6463_; lean_object* v___x_6464_; lean_object* v___x_6465_; 
v___x_6455_ = lean_io_mono_nanos_now();
v___x_6456_ = lean_float_of_nat(v___y_6453_);
lean_dec(v___y_6453_);
v___x_6457_ = lean_float_of_bits(4741671816366391296ULL);
v___x_6458_ = lean_float_div(v___x_6456_, v___x_6457_);
v___x_6459_ = lean_float_of_nat(v___x_6455_);
lean_dec(v___x_6455_);
v___x_6460_ = lean_float_div(v___x_6459_, v___x_6457_);
v___x_6461_ = lean_box_float(v___x_6458_);
v___x_6462_ = lean_box_float(v___x_6460_);
v___x_6463_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6463_, 0, v___x_6461_);
lean_ctor_set(v___x_6463_, 1, v___x_6462_);
v___x_6464_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6464_, 0, v_a_6454_);
lean_ctor_set(v___x_6464_, 1, v___x_6463_);
lean_inc_ref(v___y_6442_);
lean_inc(v___y_6446_);
v___x_6465_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2(v___y_6446_, v___y_6450_, v___y_6442_, v___y_6443_, v___y_6447_, v___y_6448_, v___y_6444_, v___x_6464_, v___y_6445_, v___y_6440_, v_a_6370_, v_a_6371_, v_a_6372_, v_a_6373_);
lean_dec_ref(v___y_6445_);
v___y_6376_ = v___y_6440_;
v___y_6377_ = v___y_6441_;
v___y_6378_ = v___y_6449_;
v___y_6379_ = v___y_6451_;
v___y_6380_ = v___y_6452_;
v___y_6381_ = v___x_6465_;
goto v___jp_6375_;
}
v___jp_6467_:
{
lean_object* v___x_6480_; lean_object* v_a_6481_; lean_object* v___x_6482_; uint8_t v___x_6483_; 
v___x_6480_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0___redArg(v_a_6373_);
v_a_6481_ = lean_ctor_get(v___x_6480_, 0);
lean_inc(v_a_6481_);
lean_dec_ref(v___x_6480_);
v___x_6482_ = l_Lean_trace_profiler_useHeartbeats;
v___x_6483_ = l_Lean_Option_get___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__1(v___y_6471_, v___x_6482_);
if (v___x_6483_ == 0)
{
lean_object* v___x_6484_; lean_object* v___x_6485_; 
v___x_6484_ = lean_io_mono_nanos_now();
v___x_6485_ = l_Lean_Compiler_LCNF_UnreachableBranches_inferMain(v___x_6466_, v___y_6473_, v___y_6468_, v_a_6370_, v_a_6371_, v_a_6372_, v_a_6373_);
if (lean_ptr_tag(v___x_6485_) == 0)
{
lean_object* v_a_6486_; lean_object* v___x_6488_; uint8_t v_isShared_6489_; uint8_t v_isSharedCheck_6493_; 
v_a_6486_ = lean_ctor_get(v___x_6485_, 0);
v_isSharedCheck_6493_ = !lean_is_exclusive(v___x_6485_);
if (v_isSharedCheck_6493_ == 0)
{
v___x_6488_ = v___x_6485_;
v_isShared_6489_ = v_isSharedCheck_6493_;
goto v_resetjp_6487_;
}
else
{
lean_inc(v_a_6486_);
lean_dec(v___x_6485_);
v___x_6488_ = lean_box(0);
v_isShared_6489_ = v_isSharedCheck_6493_;
goto v_resetjp_6487_;
}
v_resetjp_6487_:
{
lean_object* v___x_6491_; 
if (v_isShared_6489_ == 0)
{
lean_ctor_set_tag(v___x_6488_, 1);
v___x_6491_ = v___x_6488_;
goto v_reusejp_6490_;
}
else
{
lean_object* v_reuseFailAlloc_6492_; 
v_reuseFailAlloc_6492_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6492_, 0, v_a_6486_);
v___x_6491_ = v_reuseFailAlloc_6492_;
goto v_reusejp_6490_;
}
v_reusejp_6490_:
{
v___y_6440_ = v___y_6468_;
v___y_6441_ = v___y_6469_;
v___y_6442_ = v___y_6470_;
v___y_6443_ = v___y_6471_;
v___y_6444_ = v___y_6472_;
v___y_6445_ = v___y_6473_;
v___y_6446_ = v___y_6474_;
v___y_6447_ = v___y_6475_;
v___y_6448_ = v_a_6481_;
v___y_6449_ = v___y_6476_;
v___y_6450_ = v___y_6477_;
v___y_6451_ = v___y_6478_;
v___y_6452_ = v___y_6479_;
v___y_6453_ = v___x_6484_;
v_a_6454_ = v___x_6491_;
goto v___jp_6439_;
}
}
}
else
{
lean_object* v_a_6494_; lean_object* v___x_6496_; uint8_t v_isShared_6497_; uint8_t v_isSharedCheck_6501_; 
v_a_6494_ = lean_ctor_get(v___x_6485_, 0);
v_isSharedCheck_6501_ = !lean_is_exclusive(v___x_6485_);
if (v_isSharedCheck_6501_ == 0)
{
v___x_6496_ = v___x_6485_;
v_isShared_6497_ = v_isSharedCheck_6501_;
goto v_resetjp_6495_;
}
else
{
lean_inc(v_a_6494_);
lean_dec(v___x_6485_);
v___x_6496_ = lean_box(0);
v_isShared_6497_ = v_isSharedCheck_6501_;
goto v_resetjp_6495_;
}
v_resetjp_6495_:
{
lean_object* v___x_6499_; 
if (v_isShared_6497_ == 0)
{
lean_ctor_set_tag(v___x_6496_, 0);
v___x_6499_ = v___x_6496_;
goto v_reusejp_6498_;
}
else
{
lean_object* v_reuseFailAlloc_6500_; 
v_reuseFailAlloc_6500_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6500_, 0, v_a_6494_);
v___x_6499_ = v_reuseFailAlloc_6500_;
goto v_reusejp_6498_;
}
v_reusejp_6498_:
{
v___y_6440_ = v___y_6468_;
v___y_6441_ = v___y_6469_;
v___y_6442_ = v___y_6470_;
v___y_6443_ = v___y_6471_;
v___y_6444_ = v___y_6472_;
v___y_6445_ = v___y_6473_;
v___y_6446_ = v___y_6474_;
v___y_6447_ = v___y_6475_;
v___y_6448_ = v_a_6481_;
v___y_6449_ = v___y_6476_;
v___y_6450_ = v___y_6477_;
v___y_6451_ = v___y_6478_;
v___y_6452_ = v___y_6479_;
v___y_6453_ = v___x_6484_;
v_a_6454_ = v___x_6499_;
goto v___jp_6439_;
}
}
}
}
else
{
lean_object* v___x_6502_; lean_object* v___x_6503_; 
v___x_6502_ = lean_io_get_num_heartbeats();
v___x_6503_ = l_Lean_Compiler_LCNF_UnreachableBranches_inferMain(v___x_6466_, v___y_6473_, v___y_6468_, v_a_6370_, v_a_6371_, v_a_6372_, v_a_6373_);
if (lean_ptr_tag(v___x_6503_) == 0)
{
lean_object* v_a_6504_; lean_object* v___x_6506_; uint8_t v_isShared_6507_; uint8_t v_isSharedCheck_6511_; 
v_a_6504_ = lean_ctor_get(v___x_6503_, 0);
v_isSharedCheck_6511_ = !lean_is_exclusive(v___x_6503_);
if (v_isSharedCheck_6511_ == 0)
{
v___x_6506_ = v___x_6503_;
v_isShared_6507_ = v_isSharedCheck_6511_;
goto v_resetjp_6505_;
}
else
{
lean_inc(v_a_6504_);
lean_dec(v___x_6503_);
v___x_6506_ = lean_box(0);
v_isShared_6507_ = v_isSharedCheck_6511_;
goto v_resetjp_6505_;
}
v_resetjp_6505_:
{
lean_object* v___x_6509_; 
if (v_isShared_6507_ == 0)
{
lean_ctor_set_tag(v___x_6506_, 1);
v___x_6509_ = v___x_6506_;
goto v_reusejp_6508_;
}
else
{
lean_object* v_reuseFailAlloc_6510_; 
v_reuseFailAlloc_6510_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6510_, 0, v_a_6504_);
v___x_6509_ = v_reuseFailAlloc_6510_;
goto v_reusejp_6508_;
}
v_reusejp_6508_:
{
v___y_6416_ = v___y_6468_;
v___y_6417_ = v___y_6469_;
v___y_6418_ = v___y_6470_;
v___y_6419_ = v___y_6471_;
v___y_6420_ = v___y_6472_;
v___y_6421_ = v___y_6473_;
v___y_6422_ = v___y_6474_;
v___y_6423_ = v___y_6475_;
v___y_6424_ = v_a_6481_;
v___y_6425_ = v___y_6476_;
v___y_6426_ = v___y_6477_;
v___y_6427_ = v___y_6478_;
v___y_6428_ = v___y_6479_;
v___y_6429_ = v___x_6502_;
v_a_6430_ = v___x_6509_;
goto v___jp_6415_;
}
}
}
else
{
lean_object* v_a_6512_; lean_object* v___x_6514_; uint8_t v_isShared_6515_; uint8_t v_isSharedCheck_6519_; 
v_a_6512_ = lean_ctor_get(v___x_6503_, 0);
v_isSharedCheck_6519_ = !lean_is_exclusive(v___x_6503_);
if (v_isSharedCheck_6519_ == 0)
{
v___x_6514_ = v___x_6503_;
v_isShared_6515_ = v_isSharedCheck_6519_;
goto v_resetjp_6513_;
}
else
{
lean_inc(v_a_6512_);
lean_dec(v___x_6503_);
v___x_6514_ = lean_box(0);
v_isShared_6515_ = v_isSharedCheck_6519_;
goto v_resetjp_6513_;
}
v_resetjp_6513_:
{
lean_object* v___x_6517_; 
if (v_isShared_6515_ == 0)
{
lean_ctor_set_tag(v___x_6514_, 0);
v___x_6517_ = v___x_6514_;
goto v_reusejp_6516_;
}
else
{
lean_object* v_reuseFailAlloc_6518_; 
v_reuseFailAlloc_6518_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6518_, 0, v_a_6512_);
v___x_6517_ = v_reuseFailAlloc_6518_;
goto v_reusejp_6516_;
}
v_reusejp_6516_:
{
v___y_6416_ = v___y_6468_;
v___y_6417_ = v___y_6469_;
v___y_6418_ = v___y_6470_;
v___y_6419_ = v___y_6471_;
v___y_6420_ = v___y_6472_;
v___y_6421_ = v___y_6473_;
v___y_6422_ = v___y_6474_;
v___y_6423_ = v___y_6475_;
v___y_6424_ = v_a_6481_;
v___y_6425_ = v___y_6476_;
v___y_6426_ = v___y_6477_;
v___y_6427_ = v___y_6478_;
v___y_6428_ = v___y_6479_;
v___y_6429_ = v___x_6502_;
v_a_6430_ = v___x_6517_;
goto v___jp_6415_;
}
}
}
}
}
v___jp_6520_:
{
lean_object* v___f_6522_; size_t v_sz_6523_; size_t v___x_6524_; lean_object* v_assignments_6525_; lean_object* v___x_6526_; lean_object* v___x_6527_; lean_object* v_funVals_6528_; lean_object* v_ctx_6529_; lean_object* v_state_6530_; lean_object* v___x_6531_; uint8_t v___x_6532_; lean_object* v___x_6533_; lean_object* v___x_6534_; lean_object* v_toCold_6535_; lean_object* v_options_6536_; uint8_t v_hasTrace_6537_; 
lean_inc_ref_n(v___y_6521_, 3);
v___f_6522_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Decl_elimDeadBranches___lam__0___boxed), 9, 1);
lean_closure_set(v___f_6522_, 0, v___y_6521_);
v_sz_6523_ = lean_array_size(v___y_6521_);
v___x_6524_ = ((size_t)0ULL);
v_assignments_6525_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__0(v_sz_6523_, v___x_6524_, v___y_6521_);
v___x_6526_ = lean_array_get_size(v___y_6521_);
v___x_6527_ = ((lean_object*)(l_Lean_Compiler_LCNF_Decl_elimDeadBranches___closed__2));
v_funVals_6528_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__2___redArg(v___y_6521_, v___x_6526_, v___x_6526_, v___x_6527_);
v_ctx_6529_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_ctx_6529_, 0, v___y_6521_);
lean_ctor_set(v_ctx_6529_, 1, v___x_6466_);
v_state_6530_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_state_6530_, 0, v_assignments_6525_);
lean_ctor_set(v_state_6530_, 1, v_funVals_6528_);
v___x_6531_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__2));
v___x_6532_ = 1;
v___x_6533_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__3));
v___x_6534_ = lean_st_mk_ref(v_state_6530_);
v_toCold_6535_ = lean_ctor_get(v_a_6372_, 0);
v_options_6536_ = lean_ctor_get(v_toCold_6535_, 2);
v_hasTrace_6537_ = lean_ctor_get_uint8(v_options_6536_, sizeof(void*)*1);
if (v_hasTrace_6537_ == 0)
{
lean_object* v___x_6538_; 
lean_dec_ref(v___f_6522_);
v___x_6538_ = l_Lean_Compiler_LCNF_UnreachableBranches_inferMain(v___x_6466_, v_ctx_6529_, v___x_6534_, v_a_6370_, v_a_6371_, v_a_6372_, v_a_6373_);
lean_dec_ref_known(v_ctx_6529_, 2);
v___y_6376_ = v___x_6534_;
v___y_6377_ = v_sz_6523_;
v___y_6378_ = v___x_6526_;
v___y_6379_ = v___x_6524_;
v___y_6380_ = v___y_6521_;
v___y_6381_ = v___x_6538_;
goto v___jp_6375_;
}
else
{
lean_object* v_inheritedTraceOptions_6539_; lean_object* v___x_6540_; uint8_t v___x_6541_; 
v_inheritedTraceOptions_6539_ = lean_ctor_get(v_toCold_6535_, 11);
v___x_6540_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__6, &l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__6_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__6);
v___x_6541_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_6539_, v_options_6536_, v___x_6540_);
if (v___x_6541_ == 0)
{
lean_object* v___x_6542_; uint8_t v___x_6543_; 
v___x_6542_ = l_Lean_trace_profiler;
v___x_6543_ = l_Lean_Option_get___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__1(v_options_6536_, v___x_6542_);
if (v___x_6543_ == 0)
{
lean_object* v___x_6544_; 
lean_dec_ref(v___f_6522_);
v___x_6544_ = l_Lean_Compiler_LCNF_UnreachableBranches_inferMain(v___x_6466_, v_ctx_6529_, v___x_6534_, v_a_6370_, v_a_6371_, v_a_6372_, v_a_6373_);
lean_dec_ref_known(v_ctx_6529_, 2);
v___y_6376_ = v___x_6534_;
v___y_6377_ = v_sz_6523_;
v___y_6378_ = v___x_6526_;
v___y_6379_ = v___x_6524_;
v___y_6380_ = v___y_6521_;
v___y_6381_ = v___x_6544_;
goto v___jp_6375_;
}
else
{
v___y_6468_ = v___x_6534_;
v___y_6469_ = v_sz_6523_;
v___y_6470_ = v___x_6533_;
v___y_6471_ = v_options_6536_;
v___y_6472_ = v___f_6522_;
v___y_6473_ = v_ctx_6529_;
v___y_6474_ = v___x_6531_;
v___y_6475_ = v___x_6541_;
v___y_6476_ = v___x_6526_;
v___y_6477_ = v___x_6532_;
v___y_6478_ = v___x_6524_;
v___y_6479_ = v___y_6521_;
goto v___jp_6467_;
}
}
else
{
v___y_6468_ = v___x_6534_;
v___y_6469_ = v_sz_6523_;
v___y_6470_ = v___x_6533_;
v___y_6471_ = v_options_6536_;
v___y_6472_ = v___f_6522_;
v___y_6473_ = v_ctx_6529_;
v___y_6474_ = v___x_6531_;
v___y_6475_ = v___x_6541_;
v___y_6476_ = v___x_6526_;
v___y_6477_ = v___x_6532_;
v___y_6478_ = v___x_6524_;
v___y_6479_ = v___y_6521_;
goto v___jp_6467_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Decl_elimDeadBranches___boxed(lean_object* v_decls_6564_, lean_object* v_a_6565_, lean_object* v_a_6566_, lean_object* v_a_6567_, lean_object* v_a_6568_, lean_object* v_a_6569_){
_start:
{
lean_object* v_res_6570_; 
v_res_6570_ = l_Lean_Compiler_LCNF_Decl_elimDeadBranches(v_decls_6564_, v_a_6565_, v_a_6566_, v_a_6567_, v_a_6568_);
lean_dec(v_a_6568_);
lean_dec_ref(v_a_6567_);
lean_dec(v_a_6566_);
lean_dec_ref(v_a_6565_);
return v_res_6570_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__2(lean_object* v___y_6571_, lean_object* v_n_6572_, lean_object* v_j_6573_, lean_object* v_a_6574_, lean_object* v_a_6575_){
_start:
{
lean_object* v___x_6576_; 
v___x_6576_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__2___redArg(v___y_6571_, v_n_6572_, v_j_6573_, v_a_6575_);
return v___x_6576_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__2___boxed(lean_object* v___y_6577_, lean_object* v_n_6578_, lean_object* v_j_6579_, lean_object* v_a_6580_, lean_object* v_a_6581_){
_start:
{
lean_object* v_res_6582_; 
v_res_6582_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__2(v___y_6577_, v_n_6578_, v_j_6579_, v_a_6580_, v_a_6581_);
lean_dec(v_n_6578_);
lean_dec_ref(v___y_6577_);
return v_res_6582_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__3(lean_object* v___y_6583_, lean_object* v___x_6584_, lean_object* v_n_6585_, lean_object* v_j_6586_, lean_object* v_a_6587_, lean_object* v_a_6588_){
_start:
{
lean_object* v___x_6589_; 
v___x_6589_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__3___redArg(v___y_6583_, v___x_6584_, v_n_6585_, v_j_6586_, v_a_6588_);
return v___x_6589_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__3___boxed(lean_object* v___y_6590_, lean_object* v___x_6591_, lean_object* v_n_6592_, lean_object* v_j_6593_, lean_object* v_a_6594_, lean_object* v_a_6595_){
_start:
{
lean_object* v_res_6596_; 
v_res_6596_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__3(v___y_6590_, v___x_6591_, v_n_6592_, v_j_6593_, v_a_6594_, v_a_6595_);
lean_dec(v_n_6592_);
lean_dec_ref(v___x_6591_);
lean_dec_ref(v___y_6590_);
return v_res_6596_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__4(lean_object* v___x_6597_, lean_object* v_as_6598_, size_t v_sz_6599_, size_t v_i_6600_, lean_object* v_bs_6601_, lean_object* v___y_6602_, lean_object* v___y_6603_, lean_object* v___y_6604_, lean_object* v___y_6605_){
_start:
{
lean_object* v___x_6607_; 
v___x_6607_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__4___redArg(v___x_6597_, v_sz_6599_, v_i_6600_, v_bs_6601_, v___y_6602_, v___y_6603_, v___y_6604_, v___y_6605_);
return v___x_6607_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__4___boxed(lean_object* v___x_6608_, lean_object* v_as_6609_, lean_object* v_sz_6610_, lean_object* v_i_6611_, lean_object* v_bs_6612_, lean_object* v___y_6613_, lean_object* v___y_6614_, lean_object* v___y_6615_, lean_object* v___y_6616_, lean_object* v___y_6617_){
_start:
{
size_t v_sz_boxed_6618_; size_t v_i_boxed_6619_; lean_object* v_res_6620_; 
v_sz_boxed_6618_ = lean_unbox_usize(v_sz_6610_);
lean_dec(v_sz_6610_);
v_i_boxed_6619_ = lean_unbox_usize(v_i_6611_);
lean_dec(v_i_6611_);
v_res_6620_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__4(v___x_6608_, v_as_6609_, v_sz_boxed_6618_, v_i_boxed_6619_, v_bs_6612_, v___y_6613_, v___y_6614_, v___y_6615_, v___y_6616_);
lean_dec(v___y_6616_);
lean_dec_ref(v___y_6615_);
lean_dec(v___y_6614_);
lean_dec_ref(v___y_6613_);
lean_dec_ref(v_as_6609_);
lean_dec_ref(v___x_6608_);
return v_res_6620_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5(lean_object* v_n_6621_, lean_object* v_as_6622_, size_t v_lo_6623_, size_t v_hi_6624_, size_t v_i_6625_, size_t v_k_6626_, lean_object* v_hli_6627_, lean_object* v_hik_6628_, lean_object* v_hkh_6629_, lean_object* v_hhn_6630_){
_start:
{
lean_object* v___x_6631_; 
v___x_6631_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5___redArg(v_as_6622_, v_lo_6623_, v_hi_6624_, v_i_6625_, v_k_6626_);
return v___x_6631_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5___boxed(lean_object* v_n_6632_, lean_object* v_as_6633_, lean_object* v_lo_6634_, lean_object* v_hi_6635_, lean_object* v_i_6636_, lean_object* v_k_6637_, lean_object* v_hli_6638_, lean_object* v_hik_6639_, lean_object* v_hkh_6640_, lean_object* v_hhn_6641_){
_start:
{
size_t v_lo_boxed_6642_; size_t v_hi_boxed_6643_; size_t v_i_boxed_6644_; size_t v_k_boxed_6645_; lean_object* v_res_6646_; 
v_lo_boxed_6642_ = lean_unbox_usize(v_lo_6634_);
lean_dec(v_lo_6634_);
v_hi_boxed_6643_ = lean_unbox_usize(v_hi_6635_);
lean_dec(v_hi_6635_);
v_i_boxed_6644_ = lean_unbox_usize(v_i_6636_);
lean_dec(v_i_6636_);
v_k_boxed_6645_ = lean_unbox_usize(v_k_6637_);
lean_dec(v_k_6637_);
v_res_6646_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5(v_n_6632_, v_as_6633_, v_lo_boxed_6642_, v_hi_boxed_6643_, v_i_boxed_6644_, v_k_boxed_6645_, v_hli_6638_, v_hik_6639_, v_hkh_6640_, v_hhn_6641_);
lean_dec(v_n_6632_);
return v_res_6646_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_6706_; lean_object* v___x_6707_; lean_object* v___x_6708_; 
v___x_6706_ = lean_unsigned_to_nat(3955956072u);
v___x_6707_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__18_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_));
v___x_6708_ = l_Lean_Name_num___override(v___x_6707_, v___x_6706_);
return v___x_6708_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_6710_; lean_object* v___x_6711_; lean_object* v___x_6712_; 
v___x_6710_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__20_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_));
v___x_6711_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_);
v___x_6712_ = l_Lean_Name_str___override(v___x_6711_, v___x_6710_);
return v___x_6712_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_6714_; lean_object* v___x_6715_; lean_object* v___x_6716_; 
v___x_6714_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_));
v___x_6715_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_);
v___x_6716_ = l_Lean_Name_str___override(v___x_6715_, v___x_6714_);
return v___x_6716_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_6717_; lean_object* v___x_6718_; lean_object* v___x_6719_; 
v___x_6717_ = lean_unsigned_to_nat(2u);
v___x_6718_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_);
v___x_6719_ = l_Lean_Name_num___override(v___x_6718_, v___x_6717_);
return v___x_6719_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_6721_; uint8_t v___x_6722_; lean_object* v___x_6723_; lean_object* v___x_6724_; 
v___x_6721_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__2));
v___x_6722_ = 1;
v___x_6723_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_);
v___x_6724_ = l_Lean_registerTraceClass(v___x_6721_, v___x_6722_, v___x_6723_);
return v___x_6724_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2____boxed(lean_object* v_a_6725_){
_start:
{
lean_object* v_res_6726_; 
v_res_6726_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_();
return v_res_6726_;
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
