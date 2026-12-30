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
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_registerSimplePersistentEnvExtension___redArg(lean_object*);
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
struct lean_results_1 l_Lean_Compiler_LCNF_getPhase___redArg(lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_getDeclAt_x3f(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_Decl_getArity___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_instInhabited___redArg();
lean_object* lean_thunk_pure(lean_object*);
lean_object* l_Lean_instInhabitedPersistentEnvExtensionState___redArg(lean_object*);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* lean_thunk_get_own(lean_object*);
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* l_Lean_PersistentEnvExtension_getModuleEntries___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_PersistentEnvExtension_getModuleIREntries___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_findFunDecl_x3f___redArg(uint8_t, lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_getFunDecl(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_zip___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_attachCodeDecls___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_instInhabitedDecl_default___redArg();
lean_object* l_Lean_Name_mkStr1(lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_mkAuxLetDecl(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
struct lean_results_1 l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
lean_object* l_Lean_Compiler_LCNF_instInhabitedCode_default__1___redArg();
struct lean_results_1 l_Lean_Compiler_LCNF_eraseCode___redArg(uint8_t, lean_object*, lean_object*);
lean_object* l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_getBinderName(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
struct lean_results_1 l_Lean_Compiler_LCNF_getPurity___redArg(lean_object*);
lean_object* l_Lean_Compiler_LCNF_LCtx_toLocalContext(lean_object*, uint8_t);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_replaceFVars(uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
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
struct lean_results_1 l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go_spec__1(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_();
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
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_UnreachableBranches_getAssignment___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_getAssignment___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_UnreachableBranches_getAssignment(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_getAssignment___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_UnreachableBranches_getFunVal___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_getFunVal___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_UnreachableBranches_getFunVal(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_getFunVal___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_findFunVal_x3f_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_findFunVal_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_UnreachableBranches_findFunVal_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_findFunVal_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_UnreachableBranches_findFunVal_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_findFunVal_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_UnreachableBranches_modifyAssignment___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_modifyAssignment___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_UnreachableBranches_modifyAssignment(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_modifyAssignment___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_UnreachableBranches_findVarValue___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_findVarValue___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_UnreachableBranches_findVarValue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_findVarValue___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_UnreachableBranches_findArgValue___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_findArgValue___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_UnreachableBranches_findArgValue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_findArgValue___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__1_spec__2_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__1___redArg(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__1_spec__2_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_resetVarAssignment___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_UnreachableBranches_resetVarAssignment___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_resetVarAssignment___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_UnreachableBranches_resetVarAssignment(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_resetVarAssignment___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_UnreachableBranches_updateCurrFnSummary___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_updateCurrFnSummary___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_UnreachableBranches_updateCurrFnSummary(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_updateCurrFnSummary___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__1___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__0___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__1(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsTop_spec__0___redArg(lean_object*, size_t, size_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsTop_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsTop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsTop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsTop_spec__0(lean_object*, size_t, size_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsTop_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams_spec__0___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__1___redArg(size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__7___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__6___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__2(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpFunCall(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__8(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_UnreachableBranches_interpCode(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_handleFunVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_handleFunArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_handleFunArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpFunCall___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_handleFunVar___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_interpCode___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__1(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__6(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__7(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__1___boxed(lean_object*, lean_object*);
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "Analyzing "};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___lam__0___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___lam__0___closed__0_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___lam__0___closed__1;
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__5___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__4(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__4___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__3___redArg(lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2_spec__3(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "<exception thrown while producing trace node message>"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2___closed__0 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2___closed__0_value;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_UnreachableBranches_inferStep(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_inferStep___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_addTrace___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__1___redArg___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__1___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_UnreachableBranches_inferMain(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_inferMain___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__0___closed__0;
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__0(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__4___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__3_spec__4(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__3___closed__0 = (const lean_object*)&l_Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__3___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__4(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__3___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__4(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__1(uint8_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_UnreachableBranches_elimDead(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Decl_elimDeadBranches___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__4___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Decl_elimDeadBranches(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Decl_elimDeadBranches___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__4(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_();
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
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go_spec__0(lean_object* v_msg_1008_, lean_object* v___y_1009_, lean_object* v___y_1010_, lean_object* v___y_1011_, lean_object* v___y_1012_){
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
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1046_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1046_);
lean_dec_ref(v___x_1046_);
return _res;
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
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go_spec__0(v_msg_1053_, v___y_1054_, v___y_1055_, v___y_1056_, v___y_1057_);
v_res_1059_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1059_, 0, _res.v0);
}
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go(lean_object* v_a_1112_, lean_object* v_a_1113_, lean_object* v_a_1114_, lean_object* v_a_1115_, lean_object* v_a_1116_){
_start:
{
lean_object* v___y_1119_; lean_object* v___y_1120_; lean_object* v___y_1121_; lean_object* v___y_1122_; lean_object* v___y_1123_; lean_object* v_fst_1124_; lean_object* v_snd_1125_; lean_object* v___y_1139_; lean_object* v___y_1140_; lean_object* v___y_1141_; lean_object* v___y_1142_; 
if (lean_obj_tag(v_a_1112_) == 2)
{
lean_object* v_i_1146_; lean_object* v_vs_1147_; lean_object* v___x_1149_; uint8_t v_isShared_1150_; uint8_t v_isSharedCheck_1234_; 
v_i_1146_ = lean_ctor_get(v_a_1112_, 0);
v_vs_1147_ = lean_ctor_get(v_a_1112_, 1);
v_isSharedCheck_1234_ = !lean_is_exclusive(v_a_1112_);
if (v_isSharedCheck_1234_ == 0)
{
v___x_1149_ = v_a_1112_;
v_isShared_1150_ = v_isSharedCheck_1234_;
goto v_resetjp_1148_;
}
else
{
lean_inc(v_vs_1147_);
lean_inc(v_i_1146_);
lean_dec(v_a_1112_);
v___x_1149_ = lean_box(0);
v_isShared_1150_ = v_isSharedCheck_1234_;
goto v_resetjp_1148_;
}
v_resetjp_1148_:
{
lean_object* v_ctorName_1152_; lean_object* v___y_1153_; lean_object* v___y_1154_; lean_object* v___y_1155_; lean_object* v___y_1156_; 
if (lean_obj_tag(v_i_1146_) == 1)
{
lean_object* v_pre_1182_; 
v_pre_1182_ = lean_ctor_get(v_i_1146_, 0);
if (lean_obj_tag(v_pre_1182_) == 1)
{
lean_object* v_pre_1183_; 
v_pre_1183_ = lean_ctor_get(v_pre_1182_, 0);
if (lean_obj_tag(v_pre_1183_) == 0)
{
lean_object* v_str_1184_; lean_object* v_str_1185_; lean_object* v___x_1186_; uint8_t v___x_1187_; 
v_str_1184_ = lean_ctor_get(v_i_1146_, 1);
v_str_1185_ = lean_ctor_get(v_pre_1182_, 1);
v___x_1186_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_ofNat_goSmall___closed__0));
v___x_1187_ = lean_string_dec_eq(v_str_1185_, v___x_1186_);
if (v___x_1187_ == 0)
{
v_ctorName_1152_ = v_i_1146_;
v___y_1153_ = v_a_1113_;
v___y_1154_ = v_a_1114_;
v___y_1155_ = v_a_1115_;
v___y_1156_ = v_a_1116_;
goto v___jp_1151_;
}
else
{
lean_object* v___x_1188_; uint8_t v___x_1189_; 
lean_inc(v_pre_1183_);
lean_inc_ref(v_str_1184_);
lean_dec_ref_known(v_i_1146_, 2);
v___x_1188_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_ofNat_goSmall___closed__1));
v___x_1189_ = lean_string_dec_eq(v_str_1184_, v___x_1188_);
if (v___x_1189_ == 0)
{
lean_object* v___x_1190_; uint8_t v___x_1191_; 
v___x_1190_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_ofNat_goSmall___closed__4));
v___x_1191_ = lean_string_dec_eq(v_str_1184_, v___x_1190_);
if (v___x_1191_ == 0)
{
lean_object* v___x_1192_; lean_object* v___x_1193_; 
v___x_1192_ = l_Lean_Name_str___override(v_pre_1183_, v___x_1186_);
v___x_1193_ = l_Lean_Name_str___override(v___x_1192_, v_str_1184_);
v_ctorName_1152_ = v___x_1193_;
v___y_1153_ = v_a_1113_;
v___y_1154_ = v_a_1114_;
v___y_1155_ = v_a_1115_;
v___y_1156_ = v_a_1116_;
goto v___jp_1151_;
}
else
{
lean_object* v___x_1194_; lean_object* v___x_1195_; uint8_t v___x_1196_; 
lean_dec_ref(v_str_1184_);
v___x_1194_ = lean_array_get_size(v_vs_1147_);
v___x_1195_ = lean_unsigned_to_nat(1u);
v___x_1196_ = lean_nat_dec_eq(v___x_1194_, v___x_1195_);
if (v___x_1196_ == 0)
{
lean_object* v___x_1197_; lean_object* v___x_1198_; 
v___x_1197_ = l_Lean_Name_str___override(v_pre_1183_, v___x_1186_);
v___x_1198_ = l_Lean_Name_str___override(v___x_1197_, v___x_1190_);
v_ctorName_1152_ = v___x_1198_;
v___y_1153_ = v_a_1113_;
v___y_1154_ = v_a_1114_;
v___y_1155_ = v_a_1115_;
v___y_1156_ = v_a_1116_;
goto v___jp_1151_;
}
else
{
lean_object* v___x_1199_; lean_object* v___x_1200_; lean_object* v___x_1201_; lean_object* v_val_1202_; uint8_t v___x_1203_; lean_object* v___x_1204_; lean_object* v___x_1205_; lean_object* v___x_1206_; lean_object* v___y_1207_; uint8_t v___y_1208_; 
lean_del_object(v___x_1149_);
v___x_1199_ = lean_unsigned_to_nat(0u);
v___x_1200_ = lean_array_fget(v_vs_1147_, v___x_1199_);
lean_dec_ref(v_vs_1147_);
v___x_1201_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_getNatConstant(v___x_1200_);
lean_dec(v___x_1200_);
v_val_1202_ = lean_nat_add(v___x_1201_, v___x_1195_);
lean_dec(v___x_1201_);
v___x_1203_ = 0;
v___x_1204_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1204_, 0, v_val_1202_);
v___x_1205_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1205_, 0, v___x_1204_);
v___x_1206_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go___closed__1));
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkAuxLetDecl(v___x_1203_, v___x_1205_, v___x_1206_, v_a_1113_, v_a_1114_, v_a_1115_, v_a_1116_);
v___y_1207_ = _res.v0;
v___y_1208_ = _res.v1;
}
if (v___y_1208_ == 0)
{
lean_object* v_fvarId_1209_; lean_object* v___x_1210_; lean_object* v___x_1211_; lean_object* v___x_1212_; lean_object* v___x_1213_; uint8_t v_tag_1214_; 
v_fvarId_1209_ = lean_ctor_get(v___y_1207_, 0);
lean_inc(v_fvarId_1209_);
v___x_1210_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1210_, 0, v___y_1207_);
v___x_1211_ = lean_mk_empty_array_with_capacity(v___x_1195_);
v___x_1212_ = lean_array_push(v___x_1211_, v___x_1210_);
v___x_1213_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1213_, 0, v___x_1212_);
lean_ctor_set(v___x_1213_, 1, v_fvarId_1209_);
v_tag_1214_ = 0;
struct lean_results_1 _res = {v___x_1213_, v_tag_1214_};
return _res;
}
else
{
uint8_t v_tag_1215_; 
v_tag_1215_ = 1;
struct lean_results_1 _res = {v___y_1207_, v_tag_1215_};
return _res;
}
}
}
}
else
{
lean_object* v___x_1216_; lean_object* v___x_1217_; uint8_t v___x_1218_; 
lean_dec_ref(v_str_1184_);
v___x_1216_ = lean_array_get_size(v_vs_1147_);
v___x_1217_ = lean_unsigned_to_nat(0u);
v___x_1218_ = lean_nat_dec_eq(v___x_1216_, v___x_1217_);
if (v___x_1218_ == 0)
{
lean_object* v___x_1219_; lean_object* v___x_1220_; 
v___x_1219_ = l_Lean_Name_str___override(v_pre_1183_, v___x_1186_);
v___x_1220_ = l_Lean_Name_str___override(v___x_1219_, v___x_1188_);
v_ctorName_1152_ = v___x_1220_;
v___y_1153_ = v_a_1113_;
v___y_1154_ = v_a_1114_;
v___y_1155_ = v_a_1115_;
v___y_1156_ = v_a_1116_;
goto v___jp_1151_;
}
else
{
uint8_t v___x_1221_; lean_object* v___x_1222_; lean_object* v___x_1223_; lean_object* v___y_1224_; uint8_t v___y_1225_; 
lean_del_object(v___x_1149_);
lean_dec_ref(v_vs_1147_);
v___x_1221_ = 0;
v___x_1222_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go___closed__6));
v___x_1223_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go___closed__1));
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkAuxLetDecl(v___x_1221_, v___x_1222_, v___x_1223_, v_a_1113_, v_a_1114_, v_a_1115_, v_a_1116_);
v___y_1224_ = _res.v0;
v___y_1225_ = _res.v1;
}
if (v___y_1225_ == 0)
{
lean_object* v_fvarId_1226_; lean_object* v___x_1227_; lean_object* v___x_1228_; lean_object* v___x_1229_; lean_object* v___x_1230_; lean_object* v___x_1231_; uint8_t v_tag_1232_; 
v_fvarId_1226_ = lean_ctor_get(v___y_1224_, 0);
lean_inc(v_fvarId_1226_);
v___x_1227_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1227_, 0, v___y_1224_);
v___x_1228_ = lean_unsigned_to_nat(1u);
v___x_1229_ = lean_mk_empty_array_with_capacity(v___x_1228_);
v___x_1230_ = lean_array_push(v___x_1229_, v___x_1227_);
v___x_1231_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1231_, 0, v___x_1230_);
lean_ctor_set(v___x_1231_, 1, v_fvarId_1226_);
v_tag_1232_ = 0;
struct lean_results_1 _res = {v___x_1231_, v_tag_1232_};
return _res;
}
else
{
uint8_t v_tag_1233_; 
v_tag_1233_ = 1;
struct lean_results_1 _res = {v___y_1224_, v_tag_1233_};
return _res;
}
}
}
}
}
else
{
v_ctorName_1152_ = v_i_1146_;
v___y_1153_ = v_a_1113_;
v___y_1154_ = v_a_1114_;
v___y_1155_ = v_a_1115_;
v___y_1156_ = v_a_1116_;
goto v___jp_1151_;
}
}
else
{
v_ctorName_1152_ = v_i_1146_;
v___y_1153_ = v_a_1113_;
v___y_1154_ = v_a_1114_;
v___y_1155_ = v_a_1115_;
v___y_1156_ = v_a_1116_;
goto v___jp_1151_;
}
}
else
{
v_ctorName_1152_ = v_i_1146_;
v___y_1153_ = v_a_1113_;
v___y_1154_ = v_a_1114_;
v___y_1155_ = v_a_1115_;
v___y_1156_ = v_a_1116_;
goto v___jp_1151_;
}
v___jp_1151_:
{
lean_object* v___x_1157_; lean_object* v_env_1158_; uint8_t v___x_1159_; lean_object* v___x_1160_; 
v___x_1157_ = lean_st_ref_get(v___y_1156_);
v_env_1158_ = lean_ctor_get(v___x_1157_, 0);
lean_inc_ref(v_env_1158_);
lean_dec(v___x_1157_);
v___x_1159_ = 0;
v___x_1160_ = l_Lean_Environment_find_x3f(v_env_1158_, v_ctorName_1152_, v___x_1159_);
lean_dec_ref(v_env_1158_);
if (lean_obj_tag(v___x_1160_) == 1)
{
lean_object* v_val_1161_; 
v_val_1161_ = lean_ctor_get(v___x_1160_, 0);
lean_inc(v_val_1161_);
lean_dec_ref_known(v___x_1160_, 1);
if (lean_obj_tag(v_val_1161_) == 6)
{
lean_object* v_val_1162_; size_t v_sz_1163_; size_t v___x_1164_; lean_object* v___y_1165_; uint8_t v___y_1166_; 
v_val_1162_ = lean_ctor_get(v_val_1161_, 0);
lean_inc_ref(v_val_1162_);
lean_dec_ref_known(v_val_1161_, 1);
v_sz_1163_ = lean_array_size(v_vs_1147_);
v___x_1164_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go_spec__1(v_sz_1163_, v___x_1164_, v_vs_1147_, v___y_1153_, v___y_1154_, v___y_1155_, v___y_1156_);
v___y_1165_ = _res.v0;
v___y_1166_ = _res.v1;
}
if (v___y_1166_ == 0)
{
lean_object* v_numParams_1167_; lean_object* v___x_1168_; lean_object* v___x_1169_; lean_object* v___x_1170_; lean_object* v___x_1171_; lean_object* v___x_1172_; uint8_t v___x_1173_; 
v_numParams_1167_ = lean_ctor_get(v_val_1162_, 3);
lean_inc(v_numParams_1167_);
lean_dec_ref(v_val_1162_);
v___x_1168_ = lean_unsigned_to_nat(0u);
v___x_1169_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go___closed__4));
v___x_1170_ = lean_box(0);
v___x_1171_ = lean_mk_array(v_numParams_1167_, v___x_1170_);
v___x_1172_ = lean_array_get_size(v___y_1165_);
v___x_1173_ = lean_nat_dec_lt(v___x_1168_, v___x_1172_);
if (v___x_1173_ == 0)
{
lean_dec(v___y_1165_);
lean_del_object(v___x_1149_);
v___y_1119_ = v___y_1153_;
v___y_1120_ = v___y_1156_;
v___y_1121_ = v___y_1155_;
v___y_1122_ = v_ctorName_1152_;
v___y_1123_ = v___y_1154_;
v_fst_1124_ = v___x_1169_;
v_snd_1125_ = v___x_1171_;
goto v___jp_1118_;
}
else
{
lean_object* v___x_1175_; 
if (v_isShared_1150_ == 0)
{
lean_ctor_set_tag(v___x_1149_, 0);
lean_ctor_set(v___x_1149_, 1, v___x_1171_);
lean_ctor_set(v___x_1149_, 0, v___x_1169_);
v___x_1175_ = v___x_1149_;
goto v_reusejp_1174_;
}
else
{
lean_object* v_reuseFailAlloc_1180_; 
v_reuseFailAlloc_1180_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1180_, 0, v___x_1169_);
lean_ctor_set(v_reuseFailAlloc_1180_, 1, v___x_1171_);
v___x_1175_ = v_reuseFailAlloc_1180_;
goto v_reusejp_1174_;
}
v_reusejp_1174_:
{
size_t v___x_1176_; lean_object* v___x_1177_; lean_object* v_fst_1178_; lean_object* v_snd_1179_; 
v___x_1176_ = lean_usize_of_nat(v___x_1172_);
v___x_1177_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go_spec__2(v___y_1165_, v___x_1164_, v___x_1176_, v___x_1175_);
lean_dec(v___y_1165_);
v_fst_1178_ = lean_ctor_get(v___x_1177_, 0);
lean_inc(v_fst_1178_);
v_snd_1179_ = lean_ctor_get(v___x_1177_, 1);
lean_inc(v_snd_1179_);
lean_dec_ref(v___x_1177_);
v___y_1119_ = v___y_1153_;
v___y_1120_ = v___y_1156_;
v___y_1121_ = v___y_1155_;
v___y_1122_ = v_ctorName_1152_;
v___y_1123_ = v___y_1154_;
v_fst_1124_ = v_fst_1178_;
v_snd_1125_ = v_snd_1179_;
goto v___jp_1118_;
}
}
}
else
{
uint8_t v_tag_1181_; 
lean_dec_ref(v_val_1162_);
lean_dec(v_ctorName_1152_);
lean_del_object(v___x_1149_);
v_tag_1181_ = 1;
struct lean_results_1 _res = {v___y_1165_, v_tag_1181_};
return _res;
}
}
else
{
lean_dec(v_val_1161_);
lean_dec(v_ctorName_1152_);
lean_del_object(v___x_1149_);
lean_dec_ref(v_vs_1147_);
v___y_1139_ = v___y_1153_;
v___y_1140_ = v___y_1154_;
v___y_1141_ = v___y_1155_;
v___y_1142_ = v___y_1156_;
goto v___jp_1138_;
}
}
else
{
lean_dec(v___x_1160_);
lean_dec(v_ctorName_1152_);
lean_del_object(v___x_1149_);
lean_dec_ref(v_vs_1147_);
v___y_1139_ = v___y_1153_;
v___y_1140_ = v___y_1154_;
v___y_1141_ = v___y_1155_;
v___y_1142_ = v___y_1156_;
goto v___jp_1138_;
}
}
}
}
else
{
lean_object* v___x_1235_; 
lean_dec(v_a_1112_);
v___x_1235_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go___closed__7, &l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go___closed__7_once, _init_l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go___closed__7);
return l_panic___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go_spec__0(v___x_1235_, v_a_1113_, v_a_1114_, v_a_1115_, v_a_1116_);
}
v___jp_1118_:
{
uint8_t v___x_1126_; lean_object* v___x_1127_; lean_object* v___x_1128_; lean_object* v___x_1129_; lean_object* v___y_1130_; uint8_t v___y_1131_; 
v___x_1126_ = 0;
v___x_1127_ = lean_box(0);
v___x_1128_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v___x_1128_, 0, v___y_1122_);
lean_ctor_set(v___x_1128_, 1, v___x_1127_);
lean_ctor_set(v___x_1128_, 2, v_snd_1125_);
v___x_1129_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go___closed__1));
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkAuxLetDecl(v___x_1126_, v___x_1128_, v___x_1129_, v___y_1119_, v___y_1123_, v___y_1121_, v___y_1120_);
v___y_1130_ = _res.v0;
v___y_1131_ = _res.v1;
}
if (v___y_1131_ == 0)
{
lean_object* v_fvarId_1132_; lean_object* v___x_1133_; lean_object* v___x_1134_; lean_object* v___x_1135_; uint8_t v_tag_1136_; 
v_fvarId_1132_ = lean_ctor_get(v___y_1130_, 0);
lean_inc(v_fvarId_1132_);
v___x_1133_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1133_, 0, v___y_1130_);
v___x_1134_ = lean_array_push(v_fst_1124_, v___x_1133_);
v___x_1135_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1135_, 0, v___x_1134_);
lean_ctor_set(v___x_1135_, 1, v_fvarId_1132_);
v_tag_1136_ = 0;
struct lean_results_1 _res = {v___x_1135_, v_tag_1136_};
return _res;
}
else
{
uint8_t v_tag_1137_; 
lean_dec_ref(v_fst_1124_);
v_tag_1137_ = 1;
struct lean_results_1 _res = {v___y_1130_, v_tag_1137_};
return _res;
}
}
v___jp_1138_:
{
lean_object* v___x_1143_; 
v___x_1143_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go___closed__3, &l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go___closed__3_once, _init_l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go___closed__3);
return l_panic___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go_spec__0(v___x_1143_, v___y_1139_, v___y_1140_, v___y_1141_, v___y_1142_);
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go_spec__1(size_t v_sz_1238_, size_t v_i_1239_, lean_object* v_bs_1240_, lean_object* v___y_1241_, lean_object* v___y_1242_, lean_object* v___y_1243_, lean_object* v___y_1244_){
_start:
{
uint8_t v___x_1246_; 
v___x_1246_ = lean_usize_dec_lt(v_i_1239_, v_sz_1238_);
if (v___x_1246_ == 0)
{
uint8_t v_tag_1247_; 
v_tag_1247_ = 0;
struct lean_results_1 _res = {v_bs_1240_, v_tag_1247_};
return _res;
}
else
{
lean_object* v_v_1248_; lean_object* v___x_1249_; lean_object* v_bs_x27_1250_; lean_object* v___y_1251_; uint8_t v___y_1252_; 
v_v_1248_ = lean_array_uget(v_bs_1240_, v_i_1239_);
v___x_1249_ = lean_unsigned_to_nat(0u);
v_bs_x27_1250_ = lean_array_uset(v_bs_1240_, v_i_1239_, v___x_1249_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go(v_v_1248_, v___y_1241_, v___y_1242_, v___y_1243_, v___y_1244_);
v___y_1251_ = _res.v0;
v___y_1252_ = _res.v1;
}
if (v___y_1252_ == 0)
{
size_t v___x_1253_; size_t v___x_1254_; lean_object* v___x_1255_; 
v___x_1253_ = ((size_t)1ULL);
v___x_1254_ = lean_usize_add(v_i_1239_, v___x_1253_);
v___x_1255_ = lean_array_uset(v_bs_x27_1250_, v_i_1239_, v___y_1251_);
v_i_1239_ = v___x_1254_;
v_bs_1240_ = v___x_1255_;
goto _start;
}
else
{
uint8_t v_tag_1258_; 
lean_dec_ref(v_bs_x27_1250_);
v_tag_1258_ = 1;
struct lean_results_1 _res = {v___y_1251_, v_tag_1258_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go_spec__1___boxed(lean_object* v_sz_1259_, lean_object* v_i_1260_, lean_object* v_bs_1261_, lean_object* v___y_1262_, lean_object* v___y_1263_, lean_object* v___y_1264_, lean_object* v___y_1265_, lean_object* v___y_1266_){
_start:
{
size_t v_sz_boxed_1267_; size_t v_i_boxed_1268_; lean_object* v_res_1269_; 
v_sz_boxed_1267_ = lean_unbox_usize(v_sz_1259_);
lean_dec(v_sz_1259_);
v_i_boxed_1268_ = lean_unbox_usize(v_i_1260_);
lean_dec(v_i_1260_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go_spec__1(v_sz_boxed_1267_, v_i_boxed_1268_, v_bs_1261_, v___y_1262_, v___y_1263_, v___y_1264_, v___y_1265_);
v_res_1269_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1269_, 0, _res.v0);
}
lean_dec(v___y_1265_);
lean_dec_ref(v___y_1264_);
lean_dec(v___y_1263_);
lean_dec_ref(v___y_1262_);
return v_res_1269_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go___boxed(lean_object* v_a_1270_, lean_object* v_a_1271_, lean_object* v_a_1272_, lean_object* v_a_1273_, lean_object* v_a_1274_, lean_object* v_a_1275_){
_start:
{
lean_object* v_res_1276_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go(v_a_1270_, v_a_1271_, v_a_1272_, v_a_1273_, v_a_1274_);
v_res_1276_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1276_, 0, _res.v0);
}
lean_dec(v_a_1274_);
lean_dec_ref(v_a_1273_);
lean_dec(v_a_1272_);
lean_dec_ref(v_a_1271_);
return v_res_1276_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral(lean_object* v_v_1277_, lean_object* v_a_1278_, lean_object* v_a_1279_, lean_object* v_a_1280_, lean_object* v_a_1281_){
_start:
{
uint8_t v___x_1283_; 
v___x_1283_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_isLiteral(v_v_1277_);
if (v___x_1283_ == 0)
{
lean_object* v___x_1284_; uint8_t v_tag_1285_; 
lean_dec(v_v_1277_);
v___x_1284_ = lean_box(0);
v_tag_1285_ = 0;
struct lean_results_1 _res = {v___x_1284_, v_tag_1285_};
return _res;
}
else
{
lean_object* v___y_1286_; uint8_t v___y_1287_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral_go(v_v_1277_, v_a_1278_, v_a_1279_, v_a_1280_, v_a_1281_);
v___y_1286_ = _res.v0;
v___y_1287_ = _res.v1;
}
if (v___y_1287_ == 0)
{
lean_object* v___x_1288_; uint8_t v_tag_1289_; 
v___x_1288_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1288_, 0, v___y_1286_);
v_tag_1289_ = 0;
struct lean_results_1 _res = {v___x_1288_, v_tag_1289_};
return _res;
}
else
{
uint8_t v_tag_1290_; 
v_tag_1290_ = 1;
struct lean_results_1 _res = {v___y_1286_, v_tag_1290_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral___boxed(lean_object* v_v_1291_, lean_object* v_a_1292_, lean_object* v_a_1293_, lean_object* v_a_1294_, lean_object* v_a_1295_, lean_object* v_a_1296_){
_start:
{
lean_object* v_res_1297_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral(v_v_1291_, v_a_1292_, v_a_1293_, v_a_1294_, v_a_1295_);
v_res_1297_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1297_, 0, _res.v0);
}
lean_dec(v_a_1295_);
lean_dec_ref(v_a_1294_);
lean_dec(v_a_1293_);
lean_dec_ref(v_a_1292_);
return v_res_1297_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_decLt(lean_object* v_a_1298_, lean_object* v_b_1299_){
_start:
{
lean_object* v_fst_1300_; lean_object* v_fst_1301_; uint8_t v___x_1302_; 
v_fst_1300_ = lean_ctor_get(v_a_1298_, 0);
v_fst_1301_ = lean_ctor_get(v_b_1299_, 0);
v___x_1302_ = l_Lean_Name_quickLt(v_fst_1300_, v_fst_1301_);
return v___x_1302_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_decLt___boxed(lean_object* v_a_1303_, lean_object* v_b_1304_){
_start:
{
uint8_t v_res_1305_; lean_object* v_r_1306_; 
v_res_1305_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_decLt(v_a_1303_, v_b_1304_);
lean_dec_ref(v_b_1304_);
lean_dec_ref(v_a_1303_);
v_r_1306_ = lean_box(v_res_1305_);
return v_r_1306_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_findAtSorted_x3f(lean_object* v_entries_1309_, lean_object* v_fid_1310_){
_start:
{
lean_object* v___x_1311_; lean_object* v___x_1312_; uint8_t v___x_1313_; 
v___x_1311_ = lean_unsigned_to_nat(0u);
v___x_1312_ = lean_array_get_size(v_entries_1309_);
v___x_1313_ = lean_nat_dec_lt(v___x_1311_, v___x_1312_);
if (v___x_1313_ == 0)
{
lean_object* v___x_1314_; 
lean_dec(v_fid_1310_);
v___x_1314_ = lean_box(0);
return v___x_1314_;
}
else
{
lean_object* v___x_1315_; lean_object* v___x_1316_; uint8_t v___x_1317_; 
v___x_1315_ = lean_unsigned_to_nat(1u);
v___x_1316_ = lean_nat_sub(v___x_1312_, v___x_1315_);
v___x_1317_ = lean_nat_dec_le(v___x_1311_, v___x_1316_);
if (v___x_1317_ == 0)
{
lean_object* v___x_1318_; 
lean_dec(v___x_1316_);
lean_dec(v_fid_1310_);
v___x_1318_ = lean_box(0);
return v___x_1318_;
}
else
{
lean_object* v___x_1319_; lean_object* v___x_1320_; lean_object* v___x_1321_; lean_object* v___x_1322_; lean_object* v___x_1323_; 
v___x_1319_ = lean_box(0);
v___x_1320_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1320_, 0, v_fid_1310_);
lean_ctor_set(v___x_1320_, 1, v___x_1319_);
v___x_1321_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_findAtSorted_x3f___closed__0));
v___x_1322_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_findAtSorted_x3f___closed__1));
v___x_1323_ = l_Array_binSearchAux___redArg(v___x_1321_, v___x_1322_, v_entries_1309_, v___x_1320_, v___x_1311_, v___x_1316_);
if (!lean_is_scalar(v___x_1323_))
{
lean_object* v_val_1325_; lean_object* v___x_1327_; uint8_t v_isShared_1328_; uint8_t v_isSharedCheck_1333_; 
v_val_1325_ = lean_ctor_get(v___x_1323_, 0);
v_isSharedCheck_1333_ = !lean_is_exclusive(v___x_1323_);
if (v_isSharedCheck_1333_ == 0)
{
v___x_1327_ = v___x_1323_;
v_isShared_1328_ = v_isSharedCheck_1333_;
goto v_resetjp_1326_;
}
else
{
lean_inc(v_val_1325_);
lean_dec(v___x_1323_);
v___x_1327_ = lean_box(0);
v_isShared_1328_ = v_isSharedCheck_1333_;
goto v_resetjp_1326_;
}
v_resetjp_1326_:
{
lean_object* v_snd_1329_; lean_object* v___x_1331_; 
v_snd_1329_ = lean_ctor_get(v_val_1325_, 1);
lean_inc(v_snd_1329_);
lean_dec(v_val_1325_);
if (v_isShared_1328_ == 0)
{
lean_ctor_set(v___x_1327_, 0, v_snd_1329_);
v___x_1331_ = v___x_1327_;
goto v_reusejp_1330_;
}
else
{
lean_object* v_reuseFailAlloc_1332_; 
v_reuseFailAlloc_1332_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1332_, 0, v_snd_1329_);
v___x_1331_ = v_reuseFailAlloc_1332_;
goto v_reusejp_1330_;
}
v_reusejp_1330_:
{
return v___x_1331_;
}
}
}
else
{
lean_object* v___x_1324_; 
v___x_1324_ = lean_box(0);
return v___x_1324_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_findAtSorted_x3f___boxed(lean_object* v_entries_1334_, lean_object* v_fid_1335_){
_start:
{
lean_object* v_res_1336_; 
v_res_1336_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_findAtSorted_x3f(v_entries_1334_, v_fid_1335_);
lean_dec_ref(v_entries_1334_);
return v_res_1336_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__0_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_(lean_object* v_es_1337_){
_start:
{
lean_object* v___x_1338_; 
v___x_1338_ = lean_array_mk(v_es_1337_);
return v___x_1338_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0_spec__0_spec__1___redArg(lean_object* v_keys_1339_, lean_object* v_k_1340_, uint8_t v_miss_1341_, size_t v_i_1342_){
_start:
{
size_t v___x_1343_; uint8_t v___x_1344_; 
v___x_1343_ = lean_array_size(v_keys_1339_);
v___x_1344_ = lean_usize_dec_lt(v_i_1342_, v___x_1343_);
if (v___x_1344_ == 0)
{
return v_miss_1341_;
}
else
{
lean_object* v_key_1345_; uint8_t v___x_1346_; 
v_key_1345_ = lean_array_uget_borrowed(v_keys_1339_, v_i_1342_);
v___x_1346_ = lean_name_eq(v_k_1340_, v_key_1345_);
if (v___x_1346_ == 0)
{
size_t v___x_1347_; size_t v___x_1348_; 
v___x_1347_ = ((size_t)1ULL);
v___x_1348_ = lean_usize_add(v_i_1342_, v___x_1347_);
v_i_1342_ = v___x_1348_;
goto _start;
}
else
{
return v___x_1346_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_1350_, lean_object* v_k_1351_, lean_object* v_miss_1352_, lean_object* v_i_1353_){
_start:
{
uint8_t v_miss_boxed_1354_; size_t v_i_boxed_1355_; uint8_t v_res_1356_; lean_object* v_r_1357_; 
v_miss_boxed_1354_ = lean_unbox(v_miss_1352_);
v_i_boxed_1355_ = lean_unbox_usize(v_i_1353_);
lean_dec(v_i_1353_);
v_res_1356_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0_spec__0_spec__1___redArg(v_keys_1350_, v_k_1351_, v_miss_boxed_1354_, v_i_boxed_1355_);
lean_dec(v_k_1351_);
lean_dec_ref(v_keys_1350_);
v_r_1357_ = lean_box(v_res_1356_);
return v_r_1357_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0_spec__0___redArg(lean_object* v_x_1358_, size_t v_x_1359_, lean_object* v_x_1360_){
_start:
{
if (lean_ptr_tag(v_x_1358_) == 0)
{
lean_object* v_es_1361_; lean_object* v___x_1362_; size_t v___x_1363_; size_t v___x_1364_; lean_object* v_j_1365_; lean_object* v___x_1366_; 
v_es_1361_ = lean_ctor_get(v_x_1358_, 0);
v___x_1362_ = lean_box(2);
v___x_1363_ = ((size_t)31ULL);
v___x_1364_ = lean_usize_land(v_x_1359_, v___x_1363_);
v_j_1365_ = lean_usize_to_nat(v___x_1364_);
v___x_1366_ = lean_array_get_borrowed(v___x_1362_, v_es_1361_, v_j_1365_);
lean_dec(v_j_1365_);
switch(lean_obj_tag(v___x_1366_))
{
case 0:
{
lean_object* v_key_1367_; uint8_t v___x_1368_; 
v_key_1367_ = lean_ctor_get(v___x_1366_, 0);
v___x_1368_ = lean_name_eq(v_x_1360_, v_key_1367_);
return v___x_1368_;
}
case 1:
{
lean_object* v_node_1369_; size_t v___x_1370_; size_t v___x_1371_; 
v_node_1369_ = lean_ctor_get(v___x_1366_, 0);
v___x_1370_ = ((size_t)5ULL);
v___x_1371_ = lean_usize_shift_right(v_x_1359_, v___x_1370_);
v_x_1358_ = v_node_1369_;
v_x_1359_ = v___x_1371_;
goto _start;
}
case 2:
{
uint8_t v___x_1373_; 
v___x_1373_ = 0;
return v___x_1373_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_1374_; uint8_t v___x_1375_; size_t v_i_1376_; uint8_t v___x_1377_; 
v_ks_1374_ = lean_ctor_get(v_x_1358_, 0);
v___x_1375_ = 0;
v_i_1376_ = ((size_t)0ULL);
v___x_1377_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0_spec__0_spec__1___redArg(v_ks_1374_, v_x_1360_, v___x_1375_, v_i_1376_);
return v___x_1377_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0_spec__0___redArg___boxed(lean_object* v_x_1378_, lean_object* v_x_1379_, lean_object* v_x_1380_){
_start:
{
size_t v_x_997__boxed_1381_; uint8_t v_res_1382_; lean_object* v_r_1383_; 
v_x_997__boxed_1381_ = lean_unbox_usize(v_x_1379_);
lean_dec(v_x_1379_);
v_res_1382_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0_spec__0___redArg(v_x_1378_, v_x_997__boxed_1381_, v_x_1380_);
lean_dec(v_x_1380_);
lean_dec_ref(v_x_1378_);
v_r_1383_ = lean_box(v_res_1382_);
return v_r_1383_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0___redArg(lean_object* v_x_1384_, lean_object* v_x_1385_){
_start:
{
uint64_t v___y_1387_; 
if (lean_obj_tag(v_x_1385_) == 0)
{
uint64_t v___x_1390_; 
v___x_1390_ = 1723ULL;
v___y_1387_ = v___x_1390_;
goto v___jp_1386_;
}
else
{
uint64_t v_hash_1391_; 
v_hash_1391_ = lean_ctor_get_uint64(v_x_1385_, sizeof(void*)*2);
v___y_1387_ = v_hash_1391_;
goto v___jp_1386_;
}
v___jp_1386_:
{
size_t v___x_1388_; uint8_t v___x_1389_; 
v___x_1388_ = lean_uint64_to_usize(v___y_1387_);
v___x_1389_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0_spec__0___redArg(v_x_1384_, v___x_1388_, v_x_1385_);
return v___x_1389_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0___redArg___boxed(lean_object* v_x_1392_, lean_object* v_x_1393_){
_start:
{
uint8_t v_res_1394_; lean_object* v_r_1395_; 
v_res_1394_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0___redArg(v_x_1392_, v_x_1393_);
lean_dec(v_x_1393_);
lean_dec_ref(v_x_1392_);
v_r_1395_ = lean_box(v_res_1394_);
return v_r_1395_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__1_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_(lean_object* v_x1_1396_, lean_object* v_x2_1397_){
_start:
{
lean_object* v_fst_1398_; uint8_t v___x_1399_; 
v_fst_1398_ = lean_ctor_get(v_x2_1397_, 0);
v___x_1399_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0___redArg(v_x1_1396_, v_fst_1398_);
if (v___x_1399_ == 0)
{
uint8_t v___x_1400_; 
v___x_1400_ = 1;
return v___x_1400_;
}
else
{
uint8_t v___x_1401_; 
v___x_1401_ = 0;
return v___x_1401_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__1_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2____boxed(lean_object* v_x1_1402_, lean_object* v_x2_1403_){
_start:
{
uint8_t v_res_1404_; lean_object* v_r_1405_; 
v_res_1404_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__1_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_(v_x1_1402_, v_x2_1403_);
lean_dec_ref(v_x2_1403_);
lean_dec_ref(v_x1_1402_);
v_r_1405_ = lean_box(v_res_1404_);
return v_r_1405_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__2_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_(lean_object* v___y_1406_, lean_object* v___y_1407_){
_start:
{
lean_object* v_fst_1408_; lean_object* v_fst_1409_; uint8_t v___x_1410_; 
v_fst_1408_ = lean_ctor_get(v___y_1406_, 0);
v_fst_1409_ = lean_ctor_get(v___y_1407_, 0);
v___x_1410_ = l_Lean_Name_quickLt(v_fst_1408_, v_fst_1409_);
return v___x_1410_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__2_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2____boxed(lean_object* v___y_1411_, lean_object* v___y_1412_){
_start:
{
uint8_t v_res_1413_; lean_object* v_r_1414_; 
v_res_1413_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__2_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_(v___y_1411_, v___y_1412_);
lean_dec_ref(v___y_1412_);
lean_dec_ref(v___y_1411_);
v_r_1414_ = lean_box(v_res_1413_);
return v_r_1414_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7_spec__10___redArg(lean_object* v_f_1415_, lean_object* v_keys_1416_, lean_object* v_vals_1417_, lean_object* v_i_1418_, lean_object* v_acc_1419_){
_start:
{
lean_object* v___x_1420_; uint8_t v___x_1421_; 
v___x_1420_ = lean_array_get_size(v_keys_1416_);
v___x_1421_ = lean_nat_dec_lt(v_i_1418_, v___x_1420_);
if (v___x_1421_ == 0)
{
lean_dec(v_i_1418_);
lean_dec(v_f_1415_);
return v_acc_1419_;
}
else
{
lean_object* v_k_1422_; lean_object* v_v_1423_; lean_object* v___x_1424_; lean_object* v___x_1425_; lean_object* v___x_1426_; 
v_k_1422_ = lean_array_fget_borrowed(v_keys_1416_, v_i_1418_);
v_v_1423_ = lean_array_fget_borrowed(v_vals_1417_, v_i_1418_);
lean_inc(v_f_1415_);
lean_inc(v_v_1423_);
lean_inc(v_k_1422_);
v___x_1424_ = lean_apply_3(v_f_1415_, v_acc_1419_, v_k_1422_, v_v_1423_);
v___x_1425_ = lean_unsigned_to_nat(1u);
v___x_1426_ = lean_nat_add(v_i_1418_, v___x_1425_);
lean_dec(v_i_1418_);
v_i_1418_ = v___x_1426_;
v_acc_1419_ = v___x_1424_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7_spec__10___redArg___boxed(lean_object* v_f_1428_, lean_object* v_keys_1429_, lean_object* v_vals_1430_, lean_object* v_i_1431_, lean_object* v_acc_1432_){
_start:
{
lean_object* v_res_1433_; 
v_res_1433_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7_spec__10___redArg(v_f_1428_, v_keys_1429_, v_vals_1430_, v_i_1431_, v_acc_1432_);
lean_dec_ref(v_vals_1430_);
lean_dec_ref(v_keys_1429_);
return v_res_1433_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7_spec__9___redArg(lean_object* v_f_1434_, lean_object* v_as_1435_, size_t v_i_1436_, size_t v_stop_1437_, lean_object* v_b_1438_){
_start:
{
lean_object* v___y_1440_; uint8_t v___x_1444_; 
v___x_1444_ = lean_usize_dec_eq(v_i_1436_, v_stop_1437_);
if (v___x_1444_ == 0)
{
lean_object* v___x_1445_; 
v___x_1445_ = lean_array_uget_borrowed(v_as_1435_, v_i_1436_);
switch(lean_obj_tag(v___x_1445_))
{
case 0:
{
lean_object* v_key_1446_; lean_object* v_val_1447_; lean_object* v___x_1448_; 
v_key_1446_ = lean_ctor_get(v___x_1445_, 0);
v_val_1447_ = lean_ctor_get(v___x_1445_, 1);
lean_inc(v_f_1434_);
lean_inc(v_val_1447_);
lean_inc(v_key_1446_);
v___x_1448_ = lean_apply_3(v_f_1434_, v_b_1438_, v_key_1446_, v_val_1447_);
v___y_1440_ = v___x_1448_;
goto v___jp_1439_;
}
case 1:
{
lean_object* v_node_1449_; lean_object* v___x_1450_; 
v_node_1449_ = lean_ctor_get(v___x_1445_, 0);
lean_inc(v_f_1434_);
v___x_1450_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7___redArg(v_f_1434_, v_node_1449_, v_b_1438_);
v___y_1440_ = v___x_1450_;
goto v___jp_1439_;
}
case 2:
{
v___y_1440_ = v_b_1438_;
goto v___jp_1439_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_dec(v_f_1434_);
return v_b_1438_;
}
v___jp_1439_:
{
size_t v___x_1441_; size_t v___x_1442_; 
v___x_1441_ = ((size_t)1ULL);
v___x_1442_ = lean_usize_add(v_i_1436_, v___x_1441_);
v_i_1436_ = v___x_1442_;
v_b_1438_ = v___y_1440_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7___redArg(lean_object* v_f_1451_, lean_object* v_x_1452_, lean_object* v_x_1453_){
_start:
{
if (lean_ptr_tag(v_x_1452_) == 0)
{
lean_object* v_es_1454_; lean_object* v___x_1455_; lean_object* v___x_1456_; uint8_t v___x_1457_; 
v_es_1454_ = lean_ctor_get(v_x_1452_, 0);
v___x_1455_ = lean_unsigned_to_nat(0u);
v___x_1456_ = lean_array_get_size(v_es_1454_);
v___x_1457_ = lean_nat_dec_lt(v___x_1455_, v___x_1456_);
if (v___x_1457_ == 0)
{
lean_dec(v_f_1451_);
return v_x_1453_;
}
else
{
size_t v___x_1458_; size_t v___x_1459_; lean_object* v___x_1460_; 
v___x_1458_ = ((size_t)0ULL);
v___x_1459_ = lean_usize_of_nat(v___x_1456_);
v___x_1460_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7_spec__9___redArg(v_f_1451_, v_es_1454_, v___x_1458_, v___x_1459_, v_x_1453_);
return v___x_1460_;
}
}
else
{
lean_object* v_ks_1461_; lean_object* v_vs_1462_; lean_object* v___x_1463_; lean_object* v___x_1464_; 
v_ks_1461_ = lean_ctor_get(v_x_1452_, 0);
v_vs_1462_ = lean_ctor_get(v_x_1452_, 1);
v___x_1463_ = lean_unsigned_to_nat(0u);
v___x_1464_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7_spec__10___redArg(v_f_1451_, v_ks_1461_, v_vs_1462_, v___x_1463_, v_x_1453_);
return v___x_1464_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7___redArg___boxed(lean_object* v_f_1465_, lean_object* v_x_1466_, lean_object* v_x_1467_){
_start:
{
lean_object* v_res_1468_; 
v_res_1468_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7___redArg(v_f_1465_, v_x_1466_, v_x_1467_);
lean_dec_ref(v_x_1466_);
return v_res_1468_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7_spec__9___redArg___boxed(lean_object* v_f_1469_, lean_object* v_as_1470_, lean_object* v_i_1471_, lean_object* v_stop_1472_, lean_object* v_b_1473_){
_start:
{
size_t v_i_boxed_1474_; size_t v_stop_boxed_1475_; lean_object* v_res_1476_; 
v_i_boxed_1474_ = lean_unbox_usize(v_i_1471_);
lean_dec(v_i_1471_);
v_stop_boxed_1475_ = lean_unbox_usize(v_stop_1472_);
lean_dec(v_stop_1472_);
v_res_1476_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7_spec__9___redArg(v_f_1469_, v_as_1470_, v_i_boxed_1474_, v_stop_boxed_1475_, v_b_1473_);
lean_dec_ref(v_as_1470_);
return v_res_1476_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2___redArg___lam__0(lean_object* v_f_1477_, lean_object* v_x1_1478_, lean_object* v_x2_1479_, lean_object* v_x3_1480_){
_start:
{
lean_object* v___x_1481_; 
v___x_1481_ = lean_apply_3(v_f_1477_, v_x1_1478_, v_x2_1479_, v_x3_1480_);
return v___x_1481_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2___redArg(lean_object* v_map_1482_, lean_object* v_f_1483_, lean_object* v_init_1484_){
_start:
{
lean_object* v___f_1485_; lean_object* v___x_1486_; 
v___f_1485_ = lean_alloc_closure((void*)(l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2___redArg___lam__0), 4, 1);
lean_closure_set(v___f_1485_, 0, v_f_1483_);
v___x_1486_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7___redArg(v___f_1485_, v_map_1482_, v_init_1484_);
return v___x_1486_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2___redArg___boxed(lean_object* v_map_1487_, lean_object* v_f_1488_, lean_object* v_init_1489_){
_start:
{
lean_object* v_res_1490_; 
v_res_1490_ = l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2___redArg(v_map_1487_, v_f_1488_, v_init_1489_);
lean_dec_ref(v_map_1487_);
return v_res_1490_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1___redArg___lam__0(lean_object* v_ps_1491_, lean_object* v_k_1492_, lean_object* v_v_1493_){
_start:
{
lean_object* v___x_1494_; lean_object* v___x_1495_; 
v___x_1494_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1494_, 0, v_k_1492_);
lean_ctor_set(v___x_1494_, 1, v_v_1493_);
v___x_1495_ = lean_array_push(v_ps_1491_, v___x_1494_);
return v___x_1495_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1___redArg(lean_object* v_m_1499_){
_start:
{
lean_object* v___f_1500_; lean_object* v___x_1501_; lean_object* v___x_1502_; 
v___f_1500_ = ((lean_object*)(l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1___redArg___closed__0));
v___x_1501_ = ((lean_object*)(l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1___redArg___closed__1));
v___x_1502_ = l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2___redArg(v_m_1499_, v___f_1500_, v___x_1501_);
return v___x_1502_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1___redArg___boxed(lean_object* v_m_1503_){
_start:
{
lean_object* v_res_1504_; 
v_res_1504_ = l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1___redArg(v_m_1503_);
lean_dec_ref(v_m_1503_);
return v_res_1504_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__2___redArg(lean_object* v_as_1505_, size_t v_lo_1506_, size_t v_hi_1507_, size_t v_i_1508_, size_t v_k_1509_){
_start:
{
uint8_t v___x_1510_; 
v___x_1510_ = lean_usize_dec_lt(v_k_1509_, v_hi_1507_);
if (v___x_1510_ == 0)
{
uint8_t v___x_1511_; 
v___x_1511_ = lean_usize_dec_eq(v_lo_1506_, v_hi_1507_);
if (v___x_1511_ == 0)
{
lean_object* v_as_1512_; uint8_t v___x_1513_; 
v_as_1512_ = lean_array_uswap(v_as_1505_, v_i_1508_, v_hi_1507_);
v___x_1513_ = lean_usize_dec_le(v_hi_1507_, v_i_1508_);
if (v___x_1513_ == 0)
{
lean_object* v___x_1514_; size_t v___x_1515_; size_t v___x_1516_; 
v___x_1514_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__2___redArg(v_as_1512_, v_lo_1506_, v_i_1508_, v_lo_1506_, v_lo_1506_);
v___x_1515_ = ((size_t)1ULL);
v___x_1516_ = lean_usize_add(v_i_1508_, v___x_1515_);
v_as_1505_ = v___x_1514_;
v_lo_1506_ = v___x_1516_;
v_i_1508_ = v___x_1516_;
v_k_1509_ = v___x_1516_;
goto _start;
}
else
{
return v_as_1512_;
}
}
else
{
return v_as_1505_;
}
}
else
{
lean_object* v___y_1519_; uint8_t v___x_1531_; 
v___x_1531_ = lean_usize_dec_eq(v_k_1509_, v_lo_1506_);
if (v___x_1531_ == 0)
{
v___y_1519_ = v_as_1505_;
goto v___jp_1518_;
}
else
{
size_t v___x_1532_; size_t v___x_1533_; size_t v___x_1534_; size_t v_mid_1535_; lean_object* v___y_1537_; lean_object* v___y_1543_; lean_object* v___x_1548_; lean_object* v___x_1549_; uint8_t v___x_1550_; 
v___x_1532_ = lean_usize_sub(v_hi_1507_, v_lo_1506_);
v___x_1533_ = ((size_t)1ULL);
v___x_1534_ = lean_usize_shift_right(v___x_1532_, v___x_1533_);
v_mid_1535_ = lean_usize_add(v_lo_1506_, v___x_1534_);
v___x_1548_ = lean_array_uget_borrowed(v_as_1505_, v_mid_1535_);
v___x_1549_ = lean_array_uget_borrowed(v_as_1505_, v_lo_1506_);
v___x_1550_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__2_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_(v___x_1548_, v___x_1549_);
if (v___x_1550_ == 0)
{
v___y_1543_ = v_as_1505_;
goto v___jp_1542_;
}
else
{
lean_object* v___x_1551_; 
v___x_1551_ = lean_array_uswap(v_as_1505_, v_lo_1506_, v_mid_1535_);
v___y_1543_ = v___x_1551_;
goto v___jp_1542_;
}
v___jp_1536_:
{
lean_object* v___x_1538_; lean_object* v___x_1539_; uint8_t v___x_1540_; 
v___x_1538_ = lean_array_uget_borrowed(v___y_1537_, v_mid_1535_);
v___x_1539_ = lean_array_uget_borrowed(v___y_1537_, v_hi_1507_);
v___x_1540_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__2_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_(v___x_1538_, v___x_1539_);
if (v___x_1540_ == 0)
{
v___y_1519_ = v___y_1537_;
goto v___jp_1518_;
}
else
{
lean_object* v___x_1541_; 
v___x_1541_ = lean_array_uswap(v___y_1537_, v_mid_1535_, v_hi_1507_);
v___y_1519_ = v___x_1541_;
goto v___jp_1518_;
}
}
v___jp_1542_:
{
lean_object* v___x_1544_; lean_object* v___x_1545_; uint8_t v___x_1546_; 
v___x_1544_ = lean_array_uget_borrowed(v___y_1543_, v_hi_1507_);
v___x_1545_ = lean_array_uget_borrowed(v___y_1543_, v_lo_1506_);
v___x_1546_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__2_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_(v___x_1544_, v___x_1545_);
if (v___x_1546_ == 0)
{
v___y_1537_ = v___y_1543_;
goto v___jp_1536_;
}
else
{
lean_object* v___x_1547_; 
v___x_1547_ = lean_array_uswap(v___y_1543_, v_lo_1506_, v_hi_1507_);
v___y_1537_ = v___x_1547_;
goto v___jp_1536_;
}
}
}
v___jp_1518_:
{
lean_object* v___x_1520_; lean_object* v___x_1521_; uint8_t v___x_1522_; 
v___x_1520_ = lean_array_uget_borrowed(v___y_1519_, v_k_1509_);
v___x_1521_ = lean_array_uget_borrowed(v___y_1519_, v_hi_1507_);
v___x_1522_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__2_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_(v___x_1520_, v___x_1521_);
if (v___x_1522_ == 0)
{
size_t v___x_1523_; size_t v___x_1524_; 
v___x_1523_ = ((size_t)1ULL);
v___x_1524_ = lean_usize_add(v_k_1509_, v___x_1523_);
v_as_1505_ = v___y_1519_;
v_k_1509_ = v___x_1524_;
goto _start;
}
else
{
lean_object* v___x_1526_; size_t v___x_1527_; size_t v___x_1528_; size_t v___x_1529_; 
v___x_1526_ = lean_array_uswap(v___y_1519_, v_i_1508_, v_k_1509_);
v___x_1527_ = ((size_t)1ULL);
v___x_1528_ = lean_usize_add(v_i_1508_, v___x_1527_);
v___x_1529_ = lean_usize_add(v_k_1509_, v___x_1527_);
v_as_1505_ = v___x_1526_;
v_i_1508_ = v___x_1528_;
v_k_1509_ = v___x_1529_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__2___redArg___boxed(lean_object* v_as_1552_, lean_object* v_lo_1553_, lean_object* v_hi_1554_, lean_object* v_i_1555_, lean_object* v_k_1556_){
_start:
{
size_t v_lo_boxed_1557_; size_t v_hi_boxed_1558_; size_t v_i_boxed_1559_; size_t v_k_boxed_1560_; lean_object* v_res_1561_; 
v_lo_boxed_1557_ = lean_unbox_usize(v_lo_1553_);
lean_dec(v_lo_1553_);
v_hi_boxed_1558_ = lean_unbox_usize(v_hi_1554_);
lean_dec(v_hi_1554_);
v_i_boxed_1559_ = lean_unbox_usize(v_i_1555_);
lean_dec(v_i_1555_);
v_k_boxed_1560_ = lean_unbox_usize(v_k_1556_);
lean_dec(v_k_1556_);
v_res_1561_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__2___redArg(v_as_1552_, v_lo_boxed_1557_, v_hi_boxed_1558_, v_i_boxed_1559_, v_k_boxed_1560_);
return v_res_1561_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__3_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_(lean_object* v___f_1564_, lean_object* v_x_1565_, lean_object* v_s_1566_, lean_object* v_x_1567_){
_start:
{
lean_object* v___x_1568_; lean_object* v___x_1569_; lean_object* v___x_1570_; lean_object* v___x_1571_; lean_object* v___y_1573_; lean_object* v___y_1574_; uint8_t v___x_1584_; 
v___x_1568_ = lean_unsigned_to_nat(0u);
v___x_1569_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__3___closed__0_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_));
v___x_1570_ = l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1___redArg(v_s_1566_);
v___x_1571_ = lean_array_get_size(v___x_1570_);
v___x_1584_ = lean_nat_dec_eq(v___x_1571_, v___x_1568_);
if (v___x_1584_ == 0)
{
lean_object* v___x_1585_; lean_object* v___x_1586_; lean_object* v___y_1588_; uint8_t v___x_1590_; 
v___x_1585_ = lean_unsigned_to_nat(1u);
v___x_1586_ = lean_nat_sub(v___x_1571_, v___x_1585_);
v___x_1590_ = lean_nat_dec_le(v___x_1568_, v___x_1586_);
if (v___x_1590_ == 0)
{
lean_inc(v___x_1586_);
v___y_1588_ = v___x_1586_;
goto v___jp_1587_;
}
else
{
v___y_1588_ = v___x_1568_;
goto v___jp_1587_;
}
v___jp_1587_:
{
uint8_t v___x_1589_; 
v___x_1589_ = lean_nat_dec_le(v___y_1588_, v___x_1586_);
if (v___x_1589_ == 0)
{
lean_dec(v___x_1586_);
lean_inc(v___y_1588_);
v___y_1573_ = v___y_1588_;
v___y_1574_ = v___y_1588_;
goto v___jp_1572_;
}
else
{
v___y_1573_ = v___y_1588_;
v___y_1574_ = v___x_1586_;
goto v___jp_1572_;
}
}
}
else
{
lean_object* v___x_1591_; 
lean_dec_ref(v___f_1564_);
v___x_1591_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1591_, 0, v___x_1569_);
lean_ctor_set(v___x_1591_, 1, v___x_1569_);
lean_ctor_set(v___x_1591_, 2, v___x_1570_);
return v___x_1591_;
}
v___jp_1572_:
{
size_t v___x_1575_; lean_object* v___x_1576_; uint8_t v___x_1577_; 
v___x_1575_ = lean_usize_of_nat(v___x_1571_);
v___x_1576_ = lean_usize_to_nat(v___x_1575_);
v___x_1577_ = lean_nat_dec_eq(v___x_1576_, v___x_1571_);
lean_dec(v___x_1576_);
if (v___x_1577_ == 0)
{
lean_object* v___x_1578_; lean_object* v___x_1579_; 
v___x_1578_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_1564_, v___x_1571_, v___x_1570_, v___y_1573_, v___y_1574_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_1574_);
v___x_1579_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1579_, 0, v___x_1569_);
lean_ctor_set(v___x_1579_, 1, v___x_1569_);
lean_ctor_set(v___x_1579_, 2, v___x_1578_);
return v___x_1579_;
}
else
{
size_t v_lo_1580_; size_t v_hi_1581_; lean_object* v___x_1582_; lean_object* v___x_1583_; 
lean_dec_ref(v___f_1564_);
v_lo_1580_ = lean_usize_of_nat(v___y_1573_);
lean_dec(v___y_1573_);
v_hi_1581_ = lean_usize_of_nat(v___y_1574_);
lean_dec(v___y_1574_);
v___x_1582_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__2___redArg(v___x_1570_, v_lo_1580_, v_hi_1581_, v_lo_1580_, v_lo_1580_);
v___x_1583_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1583_, 0, v___x_1569_);
lean_ctor_set(v___x_1583_, 1, v___x_1569_);
lean_ctor_set(v___x_1583_, 2, v___x_1582_);
return v___x_1583_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__3_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2____boxed(lean_object* v___f_1592_, lean_object* v_x_1593_, lean_object* v_s_1594_, lean_object* v_x_1595_){
_start:
{
lean_object* v_res_1596_; 
v_res_1596_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__3_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_(v___f_1592_, v_x_1593_, v_s_1594_, v_x_1595_);
lean_dec(v_x_1595_);
lean_dec_ref(v_s_1594_);
lean_dec_ref(v_x_1593_);
return v_res_1596_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__4___closed__0_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_1597_; 
v___x_1597_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_1597_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__4___closed__1_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_1598_; lean_object* v___x_1599_; 
v___x_1598_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__4___closed__0_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__4___closed__0_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__4___closed__0_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_);
v___x_1599_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1599_, 0, v___x_1598_);
return v___x_1599_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__4_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_(lean_object* v_x_1600_){
_start:
{
lean_object* v___x_1601_; 
v___x_1601_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__4___closed__1_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__4___closed__1_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__4___closed__1_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_);
return v___x_1601_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__4_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2____boxed(lean_object* v_x_1602_){
_start:
{
lean_object* v_res_1603_; 
v_res_1603_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__4_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_(v_x_1602_);
lean_dec_ref(v_x_1602_);
return v_res_1603_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__5_spec__8_spec__10___redArg(lean_object* v_x_1604_, lean_object* v_x_1605_, lean_object* v_x_1606_, lean_object* v_x_1607_){
_start:
{
lean_object* v_ks_1608_; lean_object* v_vs_1609_; lean_object* v___x_1611_; uint8_t v_isShared_1612_; uint8_t v_isSharedCheck_1633_; 
v_ks_1608_ = lean_ctor_get(v_x_1604_, 0);
v_vs_1609_ = lean_ctor_get(v_x_1604_, 1);
v_isSharedCheck_1633_ = !lean_is_exclusive(v_x_1604_);
if (v_isSharedCheck_1633_ == 0)
{
v___x_1611_ = v_x_1604_;
v_isShared_1612_ = v_isSharedCheck_1633_;
goto v_resetjp_1610_;
}
else
{
lean_inc(v_vs_1609_);
lean_inc(v_ks_1608_);
lean_dec(v_x_1604_);
v___x_1611_ = lean_box(0);
v_isShared_1612_ = v_isSharedCheck_1633_;
goto v_resetjp_1610_;
}
v_resetjp_1610_:
{
lean_object* v___x_1613_; uint8_t v___x_1614_; 
v___x_1613_ = lean_array_get_size(v_ks_1608_);
v___x_1614_ = lean_nat_dec_lt(v_x_1605_, v___x_1613_);
if (v___x_1614_ == 0)
{
lean_object* v___x_1615_; lean_object* v___x_1616_; lean_object* v___x_1618_; 
lean_dec(v_x_1605_);
v___x_1615_ = lean_array_push(v_ks_1608_, v_x_1606_);
v___x_1616_ = lean_array_push(v_vs_1609_, v_x_1607_);
if (v_isShared_1612_ == 0)
{
lean_ctor_set(v___x_1611_, 1, v___x_1616_);
lean_ctor_set(v___x_1611_, 0, v___x_1615_);
v___x_1618_ = v___x_1611_;
goto v_reusejp_1617_;
}
else
{
lean_object* v_reuseFailAlloc_1619_; 
v_reuseFailAlloc_1619_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1619_, 0, v___x_1615_);
lean_ctor_set(v_reuseFailAlloc_1619_, 1, v___x_1616_);
v___x_1618_ = v_reuseFailAlloc_1619_;
goto v_reusejp_1617_;
}
v_reusejp_1617_:
{
return v___x_1618_;
}
}
else
{
lean_object* v_k_x27_1620_; uint8_t v___x_1621_; 
v_k_x27_1620_ = lean_array_fget_borrowed(v_ks_1608_, v_x_1605_);
v___x_1621_ = lean_name_eq(v_x_1606_, v_k_x27_1620_);
if (v___x_1621_ == 0)
{
lean_object* v___x_1623_; 
if (v_isShared_1612_ == 0)
{
v___x_1623_ = v___x_1611_;
goto v_reusejp_1622_;
}
else
{
lean_object* v_reuseFailAlloc_1627_; 
v_reuseFailAlloc_1627_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1627_, 0, v_ks_1608_);
lean_ctor_set(v_reuseFailAlloc_1627_, 1, v_vs_1609_);
v___x_1623_ = v_reuseFailAlloc_1627_;
goto v_reusejp_1622_;
}
v_reusejp_1622_:
{
lean_object* v___x_1624_; lean_object* v___x_1625_; 
v___x_1624_ = lean_unsigned_to_nat(1u);
v___x_1625_ = lean_nat_add(v_x_1605_, v___x_1624_);
lean_dec(v_x_1605_);
v_x_1604_ = v___x_1623_;
v_x_1605_ = v___x_1625_;
goto _start;
}
}
else
{
lean_object* v___x_1628_; lean_object* v___x_1629_; lean_object* v___x_1631_; 
v___x_1628_ = lean_array_fset(v_ks_1608_, v_x_1605_, v_x_1606_);
v___x_1629_ = lean_array_fset(v_vs_1609_, v_x_1605_, v_x_1607_);
lean_dec(v_x_1605_);
if (v_isShared_1612_ == 0)
{
lean_ctor_set(v___x_1611_, 1, v___x_1629_);
lean_ctor_set(v___x_1611_, 0, v___x_1628_);
v___x_1631_ = v___x_1611_;
goto v_reusejp_1630_;
}
else
{
lean_object* v_reuseFailAlloc_1632_; 
v_reuseFailAlloc_1632_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1632_, 0, v___x_1628_);
lean_ctor_set(v_reuseFailAlloc_1632_, 1, v___x_1629_);
v___x_1631_ = v_reuseFailAlloc_1632_;
goto v_reusejp_1630_;
}
v_reusejp_1630_:
{
return v___x_1631_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__5_spec__8___redArg(lean_object* v_n_1634_, lean_object* v_k_1635_, lean_object* v_v_1636_){
_start:
{
lean_object* v___x_1637_; lean_object* v___x_1638_; 
v___x_1637_ = lean_unsigned_to_nat(0u);
v___x_1638_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__5_spec__8_spec__10___redArg(v_n_1634_, v___x_1637_, v_k_1635_, v_v_1636_);
return v___x_1638_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__5___redArg___closed__0(void){
_start:
{
lean_object* v___x_1639_; 
v___x_1639_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_1639_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__5___redArg(lean_object* v_x_1640_, size_t v_x_1641_, size_t v_x_1642_, lean_object* v_x_1643_, lean_object* v_x_1644_){
_start:
{
if (lean_ptr_tag(v_x_1640_) == 0)
{
lean_object* v_es_1645_; size_t v___x_1646_; size_t v___x_1647_; lean_object* v_j_1648_; lean_object* v___x_1649_; uint8_t v___x_1650_; 
v_es_1645_ = lean_ctor_get(v_x_1640_, 0);
v___x_1646_ = ((size_t)31ULL);
v___x_1647_ = lean_usize_land(v_x_1641_, v___x_1646_);
v_j_1648_ = lean_usize_to_nat(v___x_1647_);
v___x_1649_ = lean_array_get_size(v_es_1645_);
v___x_1650_ = lean_nat_dec_lt(v_j_1648_, v___x_1649_);
if (v___x_1650_ == 0)
{
lean_dec(v_j_1648_);
lean_dec(v_x_1644_);
lean_dec(v_x_1643_);
return v_x_1640_;
}
else
{
lean_object* v___x_1652_; uint8_t v_isShared_1653_; uint8_t v_isSharedCheck_1690_; 
lean_inc_ref(v_es_1645_);
v_isSharedCheck_1690_ = !lean_is_exclusive(v_x_1640_);
if (v_isSharedCheck_1690_ == 0)
{
lean_object* v_unused_1691_; 
v_unused_1691_ = lean_ctor_get(v_x_1640_, 0);
lean_dec(v_unused_1691_);
v___x_1652_ = v_x_1640_;
v_isShared_1653_ = v_isSharedCheck_1690_;
goto v_resetjp_1651_;
}
else
{
lean_dec(v_x_1640_);
v___x_1652_ = lean_box(0);
v_isShared_1653_ = v_isSharedCheck_1690_;
goto v_resetjp_1651_;
}
v_resetjp_1651_:
{
lean_object* v_xs_1654_; lean_object* v_v_1655_; lean_object* v___x_1656_; lean_object* v_xs_x27_1657_; lean_object* v___y_1659_; 
v_xs_1654_ = lean_ensure_exclusive_array(v_es_1645_);
v_v_1655_ = lean_array_fget_borrowed(v_xs_1654_, v_j_1648_);
v___x_1656_ = lean_box(0);
v_xs_x27_1657_ = lean_array_fset_exclusive_no_dec(v_xs_1654_, v_j_1648_, v___x_1656_);
switch(lean_obj_tag(v_v_1655_))
{
case 0:
{
lean_object* v_key_1664_; lean_object* v_val_1665_; lean_object* v___x_1667_; uint8_t v_isShared_1668_; uint8_t v_isSharedCheck_1675_; 
v_key_1664_ = lean_ctor_get(v_v_1655_, 0);
v_val_1665_ = lean_ctor_get(v_v_1655_, 1);
v_isSharedCheck_1675_ = !lean_is_exclusive(v_v_1655_);
if (v_isSharedCheck_1675_ == 0)
{
v___x_1667_ = v_v_1655_;
v_isShared_1668_ = v_isSharedCheck_1675_;
goto v_resetjp_1666_;
}
else
{
lean_inc(v_val_1665_);
lean_inc(v_key_1664_);
lean_dec(v_v_1655_);
v___x_1667_ = lean_box(0);
v_isShared_1668_ = v_isSharedCheck_1675_;
goto v_resetjp_1666_;
}
v_resetjp_1666_:
{
uint8_t v___x_1669_; 
v___x_1669_ = lean_name_eq(v_x_1643_, v_key_1664_);
if (v___x_1669_ == 0)
{
lean_object* v___x_1670_; lean_object* v___x_1671_; 
lean_del_object(v___x_1667_);
v___x_1670_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_1664_, v_val_1665_, v_x_1643_, v_x_1644_);
v___x_1671_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1671_, 0, v___x_1670_);
v___y_1659_ = v___x_1671_;
goto v___jp_1658_;
}
else
{
lean_object* v___x_1673_; 
lean_dec(v_val_1665_);
lean_dec(v_key_1664_);
if (v_isShared_1668_ == 0)
{
lean_ctor_set(v___x_1667_, 1, v_x_1644_);
lean_ctor_set(v___x_1667_, 0, v_x_1643_);
v___x_1673_ = v___x_1667_;
goto v_reusejp_1672_;
}
else
{
lean_object* v_reuseFailAlloc_1674_; 
v_reuseFailAlloc_1674_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1674_, 0, v_x_1643_);
lean_ctor_set(v_reuseFailAlloc_1674_, 1, v_x_1644_);
v___x_1673_ = v_reuseFailAlloc_1674_;
goto v_reusejp_1672_;
}
v_reusejp_1672_:
{
v___y_1659_ = v___x_1673_;
goto v___jp_1658_;
}
}
}
}
case 1:
{
lean_object* v_node_1676_; lean_object* v___x_1678_; uint8_t v_isShared_1679_; uint8_t v_isSharedCheck_1688_; 
v_node_1676_ = lean_ctor_get(v_v_1655_, 0);
v_isSharedCheck_1688_ = !lean_is_exclusive(v_v_1655_);
if (v_isSharedCheck_1688_ == 0)
{
v___x_1678_ = v_v_1655_;
v_isShared_1679_ = v_isSharedCheck_1688_;
goto v_resetjp_1677_;
}
else
{
lean_inc(v_node_1676_);
lean_dec(v_v_1655_);
v___x_1678_ = lean_box(0);
v_isShared_1679_ = v_isSharedCheck_1688_;
goto v_resetjp_1677_;
}
v_resetjp_1677_:
{
size_t v___x_1680_; size_t v___x_1681_; size_t v___x_1682_; size_t v___x_1683_; lean_object* v___x_1684_; lean_object* v___x_1686_; 
v___x_1680_ = ((size_t)5ULL);
v___x_1681_ = lean_usize_shift_right(v_x_1641_, v___x_1680_);
v___x_1682_ = ((size_t)1ULL);
v___x_1683_ = lean_usize_add(v_x_1642_, v___x_1682_);
v___x_1684_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__5___redArg(v_node_1676_, v___x_1681_, v___x_1683_, v_x_1643_, v_x_1644_);
if (v_isShared_1679_ == 0)
{
lean_ctor_set(v___x_1678_, 0, v___x_1684_);
v___x_1686_ = v___x_1678_;
goto v_reusejp_1685_;
}
else
{
lean_object* v_reuseFailAlloc_1687_; 
v_reuseFailAlloc_1687_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1687_, 0, v___x_1684_);
v___x_1686_ = v_reuseFailAlloc_1687_;
goto v_reusejp_1685_;
}
v_reusejp_1685_:
{
v___y_1659_ = v___x_1686_;
goto v___jp_1658_;
}
}
}
case 2:
{
lean_object* v___x_1689_; 
v___x_1689_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1689_, 0, v_x_1643_);
lean_ctor_set(v___x_1689_, 1, v_x_1644_);
v___y_1659_ = v___x_1689_;
goto v___jp_1658_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1658_:
{
lean_object* v___x_1660_; lean_object* v___x_1662_; 
v___x_1660_ = lean_array_fset(v_xs_x27_1657_, v_j_1648_, v___y_1659_);
lean_dec(v_j_1648_);
if (v_isShared_1653_ == 0)
{
lean_ctor_set(v___x_1652_, 0, v___x_1660_);
v___x_1662_ = v___x_1652_;
goto v_reusejp_1661_;
}
else
{
lean_object* v_reuseFailAlloc_1663_; 
v_reuseFailAlloc_1663_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1663_, 0, v___x_1660_);
v___x_1662_ = v_reuseFailAlloc_1663_;
goto v_reusejp_1661_;
}
v_reusejp_1661_:
{
return v___x_1662_;
}
}
}
}
}
else
{
lean_object* v_ks_1692_; lean_object* v_vs_1693_; lean_object* v___x_1695_; uint8_t v_isShared_1696_; uint8_t v_isSharedCheck_1711_; 
v_ks_1692_ = lean_ctor_get(v_x_1640_, 0);
v_vs_1693_ = lean_ctor_get(v_x_1640_, 1);
v_isSharedCheck_1711_ = !lean_is_exclusive(v_x_1640_);
if (v_isSharedCheck_1711_ == 0)
{
v___x_1695_ = v_x_1640_;
v_isShared_1696_ = v_isSharedCheck_1711_;
goto v_resetjp_1694_;
}
else
{
lean_inc(v_vs_1693_);
lean_inc(v_ks_1692_);
lean_dec(v_x_1640_);
v___x_1695_ = lean_box(0);
v_isShared_1696_ = v_isSharedCheck_1711_;
goto v_resetjp_1694_;
}
v_resetjp_1694_:
{
lean_object* v___x_1698_; 
if (v_isShared_1696_ == 0)
{
v___x_1698_ = v___x_1695_;
goto v_reusejp_1697_;
}
else
{
lean_object* v_reuseFailAlloc_1710_; 
v_reuseFailAlloc_1710_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1710_, 0, v_ks_1692_);
lean_ctor_set(v_reuseFailAlloc_1710_, 1, v_vs_1693_);
v___x_1698_ = v_reuseFailAlloc_1710_;
goto v_reusejp_1697_;
}
v_reusejp_1697_:
{
lean_object* v_newNode_1699_; size_t v___x_1700_; uint8_t v___x_1701_; 
v_newNode_1699_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__5_spec__8___redArg(v___x_1698_, v_x_1643_, v_x_1644_);
v___x_1700_ = ((size_t)7ULL);
v___x_1701_ = lean_usize_dec_le(v___x_1700_, v_x_1642_);
if (v___x_1701_ == 0)
{
lean_object* v___x_1702_; lean_object* v___x_1703_; uint8_t v___x_1704_; 
v___x_1702_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_1699_);
v___x_1703_ = lean_unsigned_to_nat(4u);
v___x_1704_ = lean_nat_dec_lt(v___x_1702_, v___x_1703_);
lean_dec(v___x_1702_);
if (v___x_1704_ == 0)
{
lean_object* v_ks_1705_; lean_object* v_vs_1706_; lean_object* v___x_1707_; lean_object* v___x_1708_; lean_object* v___x_1709_; 
v_ks_1705_ = lean_ctor_get(v_newNode_1699_, 0);
lean_inc_ref(v_ks_1705_);
v_vs_1706_ = lean_ctor_get(v_newNode_1699_, 1);
lean_inc_ref(v_vs_1706_);
lean_dec_ref(v_newNode_1699_);
v___x_1707_ = lean_unsigned_to_nat(0u);
v___x_1708_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__5___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__5___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__5___redArg___closed__0);
v___x_1709_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__5_spec__9___redArg(v_x_1642_, v_ks_1705_, v_vs_1706_, v___x_1707_, v___x_1708_);
lean_dec_ref(v_vs_1706_);
lean_dec_ref(v_ks_1705_);
return v___x_1709_;
}
else
{
return v_newNode_1699_;
}
}
else
{
return v_newNode_1699_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__5_spec__9___redArg(size_t v_depth_1712_, lean_object* v_keys_1713_, lean_object* v_vals_1714_, lean_object* v_i_1715_, lean_object* v_entries_1716_){
_start:
{
lean_object* v___x_1717_; uint8_t v___x_1718_; 
v___x_1717_ = lean_array_get_size(v_keys_1713_);
v___x_1718_ = lean_nat_dec_lt(v_i_1715_, v___x_1717_);
if (v___x_1718_ == 0)
{
lean_dec(v_i_1715_);
return v_entries_1716_;
}
else
{
lean_object* v_k_1719_; lean_object* v_v_1720_; uint64_t v___y_1722_; 
v_k_1719_ = lean_array_fget_borrowed(v_keys_1713_, v_i_1715_);
v_v_1720_ = lean_array_fget_borrowed(v_vals_1714_, v_i_1715_);
if (lean_obj_tag(v_k_1719_) == 0)
{
uint64_t v___x_1733_; 
v___x_1733_ = 1723ULL;
v___y_1722_ = v___x_1733_;
goto v___jp_1721_;
}
else
{
uint64_t v_hash_1734_; 
v_hash_1734_ = lean_ctor_get_uint64(v_k_1719_, sizeof(void*)*2);
v___y_1722_ = v_hash_1734_;
goto v___jp_1721_;
}
v___jp_1721_:
{
size_t v_h_1723_; size_t v___x_1724_; lean_object* v___x_1725_; size_t v___x_1726_; size_t v___x_1727_; size_t v___x_1728_; size_t v_h_1729_; lean_object* v___x_1730_; lean_object* v___x_1731_; 
v_h_1723_ = lean_uint64_to_usize(v___y_1722_);
v___x_1724_ = ((size_t)5ULL);
v___x_1725_ = lean_unsigned_to_nat(1u);
v___x_1726_ = ((size_t)1ULL);
v___x_1727_ = lean_usize_sub(v_depth_1712_, v___x_1726_);
v___x_1728_ = lean_usize_mul(v___x_1724_, v___x_1727_);
v_h_1729_ = lean_usize_shift_right(v_h_1723_, v___x_1728_);
v___x_1730_ = lean_nat_add(v_i_1715_, v___x_1725_);
lean_dec(v_i_1715_);
lean_inc(v_v_1720_);
lean_inc(v_k_1719_);
v___x_1731_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__5___redArg(v_entries_1716_, v_h_1729_, v_depth_1712_, v_k_1719_, v_v_1720_);
v_i_1715_ = v___x_1730_;
v_entries_1716_ = v___x_1731_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__5_spec__9___redArg___boxed(lean_object* v_depth_1735_, lean_object* v_keys_1736_, lean_object* v_vals_1737_, lean_object* v_i_1738_, lean_object* v_entries_1739_){
_start:
{
size_t v_depth_boxed_1740_; lean_object* v_res_1741_; 
v_depth_boxed_1740_ = lean_unbox_usize(v_depth_1735_);
lean_dec(v_depth_1735_);
v_res_1741_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__5_spec__9___redArg(v_depth_boxed_1740_, v_keys_1736_, v_vals_1737_, v_i_1738_, v_entries_1739_);
lean_dec_ref(v_vals_1737_);
lean_dec_ref(v_keys_1736_);
return v_res_1741_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__5___redArg___boxed(lean_object* v_x_1742_, lean_object* v_x_1743_, lean_object* v_x_1744_, lean_object* v_x_1745_, lean_object* v_x_1746_){
_start:
{
size_t v_x_1400__boxed_1747_; size_t v_x_1401__boxed_1748_; lean_object* v_res_1749_; 
v_x_1400__boxed_1747_ = lean_unbox_usize(v_x_1743_);
lean_dec(v_x_1743_);
v_x_1401__boxed_1748_ = lean_unbox_usize(v_x_1744_);
lean_dec(v_x_1744_);
v_res_1749_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__5___redArg(v_x_1742_, v_x_1400__boxed_1747_, v_x_1401__boxed_1748_, v_x_1745_, v_x_1746_);
return v_res_1749_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3___redArg(lean_object* v_x_1750_, lean_object* v_x_1751_, lean_object* v_x_1752_){
_start:
{
uint64_t v___y_1754_; 
if (lean_obj_tag(v_x_1751_) == 0)
{
uint64_t v___x_1758_; 
v___x_1758_ = 1723ULL;
v___y_1754_ = v___x_1758_;
goto v___jp_1753_;
}
else
{
uint64_t v_hash_1759_; 
v_hash_1759_ = lean_ctor_get_uint64(v_x_1751_, sizeof(void*)*2);
v___y_1754_ = v_hash_1759_;
goto v___jp_1753_;
}
v___jp_1753_:
{
size_t v___x_1755_; size_t v___x_1756_; lean_object* v___x_1757_; 
v___x_1755_ = lean_uint64_to_usize(v___y_1754_);
v___x_1756_ = ((size_t)1ULL);
v___x_1757_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__5___redArg(v_x_1750_, v___x_1755_, v___x_1756_, v_x_1751_, v_x_1752_);
return v___x_1757_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__5_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_(lean_object* v_s_1760_, lean_object* v_x_1761_){
_start:
{
lean_object* v_fst_1762_; lean_object* v_snd_1763_; lean_object* v___x_1764_; 
v_fst_1762_ = lean_ctor_get(v_x_1761_, 0);
lean_inc(v_fst_1762_);
v_snd_1763_ = lean_ctor_get(v_x_1761_, 1);
lean_inc(v_snd_1763_);
lean_dec_ref(v_x_1761_);
v___x_1764_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3___redArg(v_s_1760_, v_fst_1762_, v_snd_1763_);
return v___x_1764_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_1800_; 
v___x_1800_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___closed__15_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_));
return l_Lean_registerSimplePersistentEnvExtension___redArg(v___x_1800_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2____boxed(lean_object* v_a_1803_){
_start:
{
lean_object* v_res_1804_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_();
v_res_1804_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1804_, 0, _res.v0);
}
return v_res_1804_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0(lean_object* v_00_u03b2_1805_, lean_object* v_x_1806_, lean_object* v_x_1807_){
_start:
{
uint8_t v___x_1808_; 
v___x_1808_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0___redArg(v_x_1806_, v_x_1807_);
return v___x_1808_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0___boxed(lean_object* v_00_u03b2_1809_, lean_object* v_x_1810_, lean_object* v_x_1811_){
_start:
{
uint8_t v_res_1812_; lean_object* v_r_1813_; 
v_res_1812_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0(v_00_u03b2_1809_, v_x_1810_, v_x_1811_);
lean_dec(v_x_1811_);
lean_dec_ref(v_x_1810_);
v_r_1813_ = lean_box(v_res_1812_);
return v_r_1813_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1(lean_object* v_00_u03b2_1814_, lean_object* v_m_1815_){
_start:
{
lean_object* v___x_1816_; 
v___x_1816_ = l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1___redArg(v_m_1815_);
return v___x_1816_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1___boxed(lean_object* v_00_u03b2_1817_, lean_object* v_m_1818_){
_start:
{
lean_object* v_res_1819_; 
v_res_1819_ = l_Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1(v_00_u03b2_1817_, v_m_1818_);
lean_dec_ref(v_m_1818_);
return v_res_1819_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__2(lean_object* v_n_1820_, lean_object* v_as_1821_, size_t v_lo_1822_, size_t v_hi_1823_, size_t v_i_1824_, size_t v_k_1825_, lean_object* v_hli_1826_, lean_object* v_hik_1827_, lean_object* v_hkh_1828_, lean_object* v_hhn_1829_){
_start:
{
lean_object* v___x_1830_; 
v___x_1830_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__2___redArg(v_as_1821_, v_lo_1822_, v_hi_1823_, v_i_1824_, v_k_1825_);
return v___x_1830_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__2___boxed(lean_object* v_n_1831_, lean_object* v_as_1832_, lean_object* v_lo_1833_, lean_object* v_hi_1834_, lean_object* v_i_1835_, lean_object* v_k_1836_, lean_object* v_hli_1837_, lean_object* v_hik_1838_, lean_object* v_hkh_1839_, lean_object* v_hhn_1840_){
_start:
{
size_t v_lo_boxed_1841_; size_t v_hi_boxed_1842_; size_t v_i_boxed_1843_; size_t v_k_boxed_1844_; lean_object* v_res_1845_; 
v_lo_boxed_1841_ = lean_unbox_usize(v_lo_1833_);
lean_dec(v_lo_1833_);
v_hi_boxed_1842_ = lean_unbox_usize(v_hi_1834_);
lean_dec(v_hi_1834_);
v_i_boxed_1843_ = lean_unbox_usize(v_i_1835_);
lean_dec(v_i_1835_);
v_k_boxed_1844_ = lean_unbox_usize(v_k_1836_);
lean_dec(v_k_1836_);
v_res_1845_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__2(v_n_1831_, v_as_1832_, v_lo_boxed_1841_, v_hi_boxed_1842_, v_i_boxed_1843_, v_k_boxed_1844_, v_hli_1837_, v_hik_1838_, v_hkh_1839_, v_hhn_1840_);
lean_dec(v_n_1831_);
return v_res_1845_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3(lean_object* v_00_u03b2_1846_, lean_object* v_x_1847_, lean_object* v_x_1848_, lean_object* v_x_1849_){
_start:
{
lean_object* v___x_1850_; 
v___x_1850_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3___redArg(v_x_1847_, v_x_1848_, v_x_1849_);
return v___x_1850_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0_spec__0(lean_object* v_00_u03b2_1851_, lean_object* v_x_1852_, size_t v_x_1853_, lean_object* v_x_1854_){
_start:
{
uint8_t v___x_1855_; 
v___x_1855_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0_spec__0___redArg(v_x_1852_, v_x_1853_, v_x_1854_);
return v___x_1855_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object* v_00_u03b2_1856_, lean_object* v_x_1857_, lean_object* v_x_1858_, lean_object* v_x_1859_){
_start:
{
size_t v_x_1715__boxed_1860_; uint8_t v_res_1861_; lean_object* v_r_1862_; 
v_x_1715__boxed_1860_ = lean_unbox_usize(v_x_1858_);
lean_dec(v_x_1858_);
v_res_1861_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0_spec__0(v_00_u03b2_1856_, v_x_1857_, v_x_1715__boxed_1860_, v_x_1859_);
lean_dec(v_x_1859_);
lean_dec_ref(v_x_1857_);
v_r_1862_ = lean_box(v_res_1861_);
return v_r_1862_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2(lean_object* v_00_u03c3_1863_, lean_object* v_00_u03b2_1864_, lean_object* v_map_1865_, lean_object* v_f_1866_, lean_object* v_init_1867_){
_start:
{
lean_object* v___x_1868_; 
v___x_1868_ = l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2___redArg(v_map_1865_, v_f_1866_, v_init_1867_);
return v___x_1868_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2___boxed(lean_object* v_00_u03c3_1869_, lean_object* v_00_u03b2_1870_, lean_object* v_map_1871_, lean_object* v_f_1872_, lean_object* v_init_1873_){
_start:
{
lean_object* v_res_1874_; 
v_res_1874_ = l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2(v_00_u03c3_1869_, v_00_u03b2_1870_, v_map_1871_, v_f_1872_, v_init_1873_);
lean_dec_ref(v_map_1871_);
return v_res_1874_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__5(lean_object* v_00_u03b2_1875_, lean_object* v_x_1876_, size_t v_x_1877_, size_t v_x_1878_, lean_object* v_x_1879_, lean_object* v_x_1880_){
_start:
{
lean_object* v___x_1881_; 
v___x_1881_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__5___redArg(v_x_1876_, v_x_1877_, v_x_1878_, v_x_1879_, v_x_1880_);
return v___x_1881_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__5___boxed(lean_object* v_00_u03b2_1882_, lean_object* v_x_1883_, lean_object* v_x_1884_, lean_object* v_x_1885_, lean_object* v_x_1886_, lean_object* v_x_1887_){
_start:
{
size_t v_x_1728__boxed_1888_; size_t v_x_1729__boxed_1889_; lean_object* v_res_1890_; 
v_x_1728__boxed_1888_ = lean_unbox_usize(v_x_1884_);
lean_dec(v_x_1884_);
v_x_1729__boxed_1889_ = lean_unbox_usize(v_x_1885_);
lean_dec(v_x_1885_);
v_res_1890_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__5(v_00_u03b2_1882_, v_x_1883_, v_x_1728__boxed_1888_, v_x_1729__boxed_1889_, v_x_1886_, v_x_1887_);
return v_res_1890_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1891_, lean_object* v_keys_1892_, lean_object* v_vals_1893_, lean_object* v_heq_1894_, lean_object* v_k_1895_, uint8_t v_miss_1896_, size_t v_i_1897_){
_start:
{
uint8_t v___x_1898_; 
v___x_1898_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0_spec__0_spec__1___redArg(v_keys_1892_, v_k_1895_, v_miss_1896_, v_i_1897_);
return v___x_1898_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_1899_, lean_object* v_keys_1900_, lean_object* v_vals_1901_, lean_object* v_heq_1902_, lean_object* v_k_1903_, lean_object* v_miss_1904_, lean_object* v_i_1905_){
_start:
{
uint8_t v_miss_boxed_1906_; size_t v_i_boxed_1907_; uint8_t v_res_1908_; lean_object* v_r_1909_; 
v_miss_boxed_1906_ = lean_unbox(v_miss_1904_);
v_i_boxed_1907_ = lean_unbox_usize(v_i_1905_);
lean_dec(v_i_1905_);
v_res_1908_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__0_spec__0_spec__1(v_00_u03b2_1899_, v_keys_1900_, v_vals_1901_, v_heq_1902_, v_k_1903_, v_miss_boxed_1906_, v_i_boxed_1907_);
lean_dec(v_k_1903_);
lean_dec_ref(v_vals_1901_);
lean_dec_ref(v_keys_1900_);
v_r_1909_ = lean_box(v_res_1908_);
return v_r_1909_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4___redArg(lean_object* v_map_1910_, lean_object* v_f_1911_, lean_object* v_init_1912_){
_start:
{
lean_object* v___x_1913_; 
v___x_1913_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7___redArg(v_f_1911_, v_map_1910_, v_init_1912_);
return v___x_1913_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4___redArg___boxed(lean_object* v_map_1914_, lean_object* v_f_1915_, lean_object* v_init_1916_){
_start:
{
lean_object* v_res_1917_; 
v_res_1917_ = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4___redArg(v_map_1914_, v_f_1915_, v_init_1916_);
lean_dec_ref(v_map_1914_);
return v_res_1917_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4(lean_object* v_00_u03c3_1918_, lean_object* v_00_u03b2_1919_, lean_object* v_map_1920_, lean_object* v_f_1921_, lean_object* v_init_1922_){
_start:
{
lean_object* v___x_1923_; 
v___x_1923_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7___redArg(v_f_1921_, v_map_1920_, v_init_1922_);
return v___x_1923_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4___boxed(lean_object* v_00_u03c3_1924_, lean_object* v_00_u03b2_1925_, lean_object* v_map_1926_, lean_object* v_f_1927_, lean_object* v_init_1928_){
_start:
{
lean_object* v_res_1929_; 
v_res_1929_ = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4(v_00_u03c3_1924_, v_00_u03b2_1925_, v_map_1926_, v_f_1927_, v_init_1928_);
lean_dec_ref(v_map_1926_);
return v_res_1929_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__5_spec__8(lean_object* v_00_u03b2_1930_, lean_object* v_n_1931_, lean_object* v_k_1932_, lean_object* v_v_1933_){
_start:
{
lean_object* v___x_1934_; 
v___x_1934_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__5_spec__8___redArg(v_n_1931_, v_k_1932_, v_v_1933_);
return v___x_1934_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__5_spec__9(lean_object* v_00_u03b2_1935_, size_t v_depth_1936_, lean_object* v_keys_1937_, lean_object* v_vals_1938_, lean_object* v_heq_1939_, lean_object* v_i_1940_, lean_object* v_entries_1941_){
_start:
{
lean_object* v___x_1942_; 
v___x_1942_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__5_spec__9___redArg(v_depth_1936_, v_keys_1937_, v_vals_1938_, v_i_1940_, v_entries_1941_);
return v___x_1942_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__5_spec__9___boxed(lean_object* v_00_u03b2_1943_, lean_object* v_depth_1944_, lean_object* v_keys_1945_, lean_object* v_vals_1946_, lean_object* v_heq_1947_, lean_object* v_i_1948_, lean_object* v_entries_1949_){
_start:
{
size_t v_depth_boxed_1950_; lean_object* v_res_1951_; 
v_depth_boxed_1950_ = lean_unbox_usize(v_depth_1944_);
lean_dec(v_depth_1944_);
v_res_1951_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__5_spec__9(v_00_u03b2_1943_, v_depth_boxed_1950_, v_keys_1945_, v_vals_1946_, v_heq_1947_, v_i_1948_, v_entries_1949_);
lean_dec_ref(v_vals_1946_);
lean_dec_ref(v_keys_1945_);
return v_res_1951_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7(lean_object* v_00_u03c3_1952_, lean_object* v_00_u03b1_1953_, lean_object* v_00_u03b2_1954_, lean_object* v_f_1955_, lean_object* v_x_1956_, lean_object* v_x_1957_){
_start:
{
lean_object* v___x_1958_; 
v___x_1958_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7___redArg(v_f_1955_, v_x_1956_, v_x_1957_);
return v___x_1958_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7___boxed(lean_object* v_00_u03c3_1959_, lean_object* v_00_u03b1_1960_, lean_object* v_00_u03b2_1961_, lean_object* v_f_1962_, lean_object* v_x_1963_, lean_object* v_x_1964_){
_start:
{
lean_object* v_res_1965_; 
v_res_1965_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7(v_00_u03c3_1959_, v_00_u03b1_1960_, v_00_u03b2_1961_, v_f_1962_, v_x_1963_, v_x_1964_);
lean_dec_ref(v_x_1963_);
return v_res_1965_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__5_spec__8_spec__10(lean_object* v_00_u03b2_1966_, lean_object* v_x_1967_, lean_object* v_x_1968_, lean_object* v_x_1969_, lean_object* v_x_1970_){
_start:
{
lean_object* v___x_1971_; 
v___x_1971_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__3_spec__5_spec__8_spec__10___redArg(v_x_1967_, v_x_1968_, v_x_1969_, v_x_1970_);
return v___x_1971_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7_spec__9(lean_object* v_00_u03b1_1972_, lean_object* v_00_u03b2_1973_, lean_object* v_00_u03c3_1974_, lean_object* v_f_1975_, lean_object* v_as_1976_, size_t v_i_1977_, size_t v_stop_1978_, lean_object* v_b_1979_){
_start:
{
lean_object* v___x_1980_; 
v___x_1980_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7_spec__9___redArg(v_f_1975_, v_as_1976_, v_i_1977_, v_stop_1978_, v_b_1979_);
return v___x_1980_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7_spec__9___boxed(lean_object* v_00_u03b1_1981_, lean_object* v_00_u03b2_1982_, lean_object* v_00_u03c3_1983_, lean_object* v_f_1984_, lean_object* v_as_1985_, lean_object* v_i_1986_, lean_object* v_stop_1987_, lean_object* v_b_1988_){
_start:
{
size_t v_i_boxed_1989_; size_t v_stop_boxed_1990_; lean_object* v_res_1991_; 
v_i_boxed_1989_ = lean_unbox_usize(v_i_1986_);
lean_dec(v_i_1986_);
v_stop_boxed_1990_ = lean_unbox_usize(v_stop_1987_);
lean_dec(v_stop_1987_);
v_res_1991_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7_spec__9(v_00_u03b1_1981_, v_00_u03b2_1982_, v_00_u03c3_1983_, v_f_1984_, v_as_1985_, v_i_boxed_1989_, v_stop_boxed_1990_, v_b_1988_);
lean_dec_ref(v_as_1985_);
return v_res_1991_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7_spec__10(lean_object* v_00_u03c3_1992_, lean_object* v_00_u03b1_1993_, lean_object* v_00_u03b2_1994_, lean_object* v_f_1995_, lean_object* v_keys_1996_, lean_object* v_vals_1997_, lean_object* v_heq_1998_, lean_object* v_i_1999_, lean_object* v_acc_2000_){
_start:
{
lean_object* v___x_2001_; 
v___x_2001_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7_spec__10___redArg(v_f_1995_, v_keys_1996_, v_vals_1997_, v_i_1999_, v_acc_2000_);
return v___x_2001_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7_spec__10___boxed(lean_object* v_00_u03c3_2002_, lean_object* v_00_u03b1_2003_, lean_object* v_00_u03b2_2004_, lean_object* v_f_2005_, lean_object* v_keys_2006_, lean_object* v_vals_2007_, lean_object* v_heq_2008_, lean_object* v_i_2009_, lean_object* v_acc_2010_){
_start:
{
lean_object* v_res_2011_; 
v_res_2011_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toArray___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__spec__1_spec__2_spec__4_spec__7_spec__10(v_00_u03c3_2002_, v_00_u03b1_2003_, v_00_u03b2_2004_, v_f_2005_, v_keys_2006_, v_vals_2007_, v_heq_2008_, v_i_2009_, v_acc_2010_);
lean_dec_ref(v_vals_2007_);
lean_dec_ref(v_keys_2006_);
return v_res_2011_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_addFunctionSummary___lam__0(lean_object* v_addEntryFn_2012_, lean_object* v___x_2013_, lean_object* v_s_2014_){
_start:
{
lean_object* v_importedEntries_2015_; lean_object* v_state_2016_; lean_object* v___x_2018_; uint8_t v_isShared_2019_; uint8_t v_isSharedCheck_2024_; 
v_importedEntries_2015_ = lean_ctor_get(v_s_2014_, 0);
v_state_2016_ = lean_ctor_get(v_s_2014_, 1);
v_isSharedCheck_2024_ = !lean_is_exclusive(v_s_2014_);
if (v_isSharedCheck_2024_ == 0)
{
v___x_2018_ = v_s_2014_;
v_isShared_2019_ = v_isSharedCheck_2024_;
goto v_resetjp_2017_;
}
else
{
lean_inc(v_state_2016_);
lean_inc(v_importedEntries_2015_);
lean_dec(v_s_2014_);
v___x_2018_ = lean_box(0);
v_isShared_2019_ = v_isSharedCheck_2024_;
goto v_resetjp_2017_;
}
v_resetjp_2017_:
{
lean_object* v_state_2020_; lean_object* v___x_2022_; 
v_state_2020_ = lean_apply_2(v_addEntryFn_2012_, v_state_2016_, v___x_2013_);
if (v_isShared_2019_ == 0)
{
lean_ctor_set(v___x_2018_, 1, v_state_2020_);
v___x_2022_ = v___x_2018_;
goto v_reusejp_2021_;
}
else
{
lean_object* v_reuseFailAlloc_2023_; 
v_reuseFailAlloc_2023_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2023_, 0, v_importedEntries_2015_);
lean_ctor_set(v_reuseFailAlloc_2023_, 1, v_state_2020_);
v___x_2022_ = v_reuseFailAlloc_2023_;
goto v_reusejp_2021_;
}
v_reusejp_2021_:
{
return v___x_2022_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_addFunctionSummary(lean_object* v_env_2025_, lean_object* v_fid_2026_, lean_object* v_v_2027_){
_start:
{
lean_object* v___x_2028_; lean_object* v_toEnvExtension_2029_; lean_object* v_addEntryFn_2030_; lean_object* v_asyncMode_2031_; uint8_t v_logWrites_2032_; lean_object* v___x_2033_; lean_object* v___f_2034_; lean_object* v___x_2035_; uint8_t v___x_2036_; 
v___x_2028_ = l_Lean_Compiler_LCNF_UnreachableBranches_functionSummariesExt;
v_toEnvExtension_2029_ = lean_ctor_get(v___x_2028_, 0);
v_addEntryFn_2030_ = lean_ctor_get(v___x_2028_, 3);
v_asyncMode_2031_ = lean_ctor_get(v_toEnvExtension_2029_, 2);
v_logWrites_2032_ = lean_ctor_get_uint8(v_toEnvExtension_2029_, sizeof(void*)*6);
v___x_2033_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2033_, 0, v_fid_2026_);
lean_ctor_set(v___x_2033_, 1, v_v_2027_);
lean_inc(v_addEntryFn_2030_);
v___f_2034_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_UnreachableBranches_addFunctionSummary___lam__0), 3, 2);
lean_closure_set(v___f_2034_, 0, v_addEntryFn_2030_);
lean_closure_set(v___f_2034_, 1, v___x_2033_);
v___x_2035_ = lean_box(0);
v___x_2036_ = 1;
if (v_logWrites_2032_ == 0)
{
lean_object* v___x_2037_; 
lean_inc_ref(v_toEnvExtension_2029_);
v___x_2037_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2029_, v_env_2025_, v___f_2034_, v_asyncMode_2031_, v___x_2035_, v___x_2036_);
return v___x_2037_;
}
else
{
lean_object* v___x_2038_; lean_object* v___x_2039_; 
lean_inc_ref_n(v_toEnvExtension_2029_, 2);
v___x_2038_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_2029_, v_env_2025_);
lean_dec_ref(v_env_2025_);
v___x_2039_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2029_, v___x_2038_, v___f_2034_, v_asyncMode_2031_, v___x_2035_, v___x_2036_);
return v___x_2039_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_2040_, lean_object* v_vals_2041_, lean_object* v_k_2042_, lean_object* v_miss_2043_, size_t v_i_2044_){
_start:
{
size_t v___x_2045_; uint8_t v___x_2046_; 
v___x_2045_ = lean_array_size(v_keys_2040_);
v___x_2046_ = lean_usize_dec_lt(v_i_2044_, v___x_2045_);
if (v___x_2046_ == 0)
{
lean_inc(v_miss_2043_);
return v_miss_2043_;
}
else
{
lean_object* v_key_2047_; uint8_t v___x_2048_; 
v_key_2047_ = lean_array_uget_borrowed(v_keys_2040_, v_i_2044_);
v___x_2048_ = lean_name_eq(v_k_2042_, v_key_2047_);
if (v___x_2048_ == 0)
{
size_t v___x_2049_; size_t v___x_2050_; 
v___x_2049_ = ((size_t)1ULL);
v___x_2050_ = lean_usize_add(v_i_2044_, v___x_2049_);
v_i_2044_ = v___x_2050_;
goto _start;
}
else
{
lean_object* v___x_2052_; lean_object* v___x_2053_; 
v___x_2052_ = lean_array_uget_borrowed(v_vals_2041_, v_i_2044_);
lean_inc(v___x_2052_);
v___x_2053_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2053_, 0, v___x_2052_);
return v___x_2053_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_2054_, lean_object* v_vals_2055_, lean_object* v_k_2056_, lean_object* v_miss_2057_, lean_object* v_i_2058_){
_start:
{
size_t v_i_boxed_2059_; lean_object* v_res_2060_; 
v_i_boxed_2059_ = lean_unbox_usize(v_i_2058_);
lean_dec(v_i_2058_);
v_res_2060_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0_spec__0_spec__1___redArg(v_keys_2054_, v_vals_2055_, v_k_2056_, v_miss_2057_, v_i_boxed_2059_);
lean_dec(v_miss_2057_);
lean_dec(v_k_2056_);
lean_dec_ref(v_vals_2055_);
lean_dec_ref(v_keys_2054_);
return v_res_2060_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0_spec__0___redArg(lean_object* v_x_2061_, size_t v_x_2062_, lean_object* v_x_2063_){
_start:
{
if (lean_ptr_tag(v_x_2061_) == 0)
{
lean_object* v_es_2064_; lean_object* v___x_2065_; size_t v___x_2066_; size_t v___x_2067_; lean_object* v_j_2068_; lean_object* v___x_2069_; 
v_es_2064_ = lean_ctor_get(v_x_2061_, 0);
v___x_2065_ = lean_box(2);
v___x_2066_ = ((size_t)31ULL);
v___x_2067_ = lean_usize_land(v_x_2062_, v___x_2066_);
v_j_2068_ = lean_usize_to_nat(v___x_2067_);
v___x_2069_ = lean_array_get_borrowed(v___x_2065_, v_es_2064_, v_j_2068_);
lean_dec(v_j_2068_);
switch(lean_obj_tag(v___x_2069_))
{
case 0:
{
lean_object* v_key_2070_; lean_object* v_val_2071_; uint8_t v___x_2072_; 
v_key_2070_ = lean_ctor_get(v___x_2069_, 0);
v_val_2071_ = lean_ctor_get(v___x_2069_, 1);
v___x_2072_ = lean_name_eq(v_x_2063_, v_key_2070_);
if (v___x_2072_ == 0)
{
lean_object* v___x_2073_; 
v___x_2073_ = lean_box(0);
return v___x_2073_;
}
else
{
lean_object* v___x_2074_; 
lean_inc(v_val_2071_);
v___x_2074_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2074_, 0, v_val_2071_);
return v___x_2074_;
}
}
case 1:
{
lean_object* v_node_2075_; size_t v___x_2076_; size_t v___x_2077_; 
v_node_2075_ = lean_ctor_get(v___x_2069_, 0);
v___x_2076_ = ((size_t)5ULL);
v___x_2077_ = lean_usize_shift_right(v_x_2062_, v___x_2076_);
v_x_2061_ = v_node_2075_;
v_x_2062_ = v___x_2077_;
goto _start;
}
case 2:
{
lean_object* v___x_2079_; 
v___x_2079_ = lean_box(0);
return v___x_2079_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_2080_; lean_object* v_vs_2081_; lean_object* v___x_2082_; size_t v_i_2083_; lean_object* v___x_2084_; 
v_ks_2080_ = lean_ctor_get(v_x_2061_, 0);
v_vs_2081_ = lean_ctor_get(v_x_2061_, 1);
v___x_2082_ = lean_box(0);
v_i_2083_ = ((size_t)0ULL);
v___x_2084_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0_spec__0_spec__1___redArg(v_ks_2080_, v_vs_2081_, v_x_2063_, v___x_2082_, v_i_2083_);
return v___x_2084_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0_spec__0___redArg___boxed(lean_object* v_x_2085_, lean_object* v_x_2086_, lean_object* v_x_2087_){
_start:
{
size_t v_x_428__boxed_2088_; lean_object* v_res_2089_; 
v_x_428__boxed_2088_ = lean_unbox_usize(v_x_2086_);
lean_dec(v_x_2086_);
v_res_2089_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0_spec__0___redArg(v_x_2085_, v_x_428__boxed_2088_, v_x_2087_);
lean_dec(v_x_2087_);
lean_dec_ref(v_x_2085_);
return v_res_2089_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0___redArg(lean_object* v_x_2090_, lean_object* v_x_2091_){
_start:
{
uint64_t v___y_2093_; 
if (lean_obj_tag(v_x_2091_) == 0)
{
uint64_t v___x_2096_; 
v___x_2096_ = 1723ULL;
v___y_2093_ = v___x_2096_;
goto v___jp_2092_;
}
else
{
uint64_t v_hash_2097_; 
v_hash_2097_ = lean_ctor_get_uint64(v_x_2091_, sizeof(void*)*2);
v___y_2093_ = v_hash_2097_;
goto v___jp_2092_;
}
v___jp_2092_:
{
size_t v___x_2094_; lean_object* v___x_2095_; 
v___x_2094_ = lean_uint64_to_usize(v___y_2093_);
v___x_2095_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0_spec__0___redArg(v_x_2090_, v___x_2094_, v_x_2091_);
return v___x_2095_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0___redArg___boxed(lean_object* v_x_2098_, lean_object* v_x_2099_){
_start:
{
lean_object* v_res_2100_; 
v_res_2100_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0___redArg(v_x_2098_, v_x_2099_);
lean_dec(v_x_2099_);
lean_dec_ref(v_x_2098_);
return v_res_2100_;
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__1___redArg(lean_object* v_as_2101_, lean_object* v_k_2102_, lean_object* v_x_2103_, lean_object* v_x_2104_){
_start:
{
lean_object* v___x_2105_; lean_object* v___x_2106_; lean_object* v_m_2107_; lean_object* v_a_2108_; uint8_t v___x_2109_; 
v___x_2105_ = lean_nat_add(v_x_2103_, v_x_2104_);
v___x_2106_ = lean_unsigned_to_nat(1u);
v_m_2107_ = lean_nat_shiftr(v___x_2105_, v___x_2106_);
lean_dec(v___x_2105_);
v_a_2108_ = lean_array_fget_borrowed(v_as_2101_, v_m_2107_);
v___x_2109_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__2_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_(v_a_2108_, v_k_2102_);
if (v___x_2109_ == 0)
{
uint8_t v___x_2110_; 
lean_dec(v_x_2104_);
v___x_2110_ = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__2_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_(v_k_2102_, v_a_2108_);
if (v___x_2110_ == 0)
{
lean_object* v___x_2111_; 
lean_dec(v_m_2107_);
lean_dec(v_x_2103_);
lean_inc(v_a_2108_);
v___x_2111_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2111_, 0, v_a_2108_);
return v___x_2111_;
}
else
{
lean_object* v___x_2112_; uint8_t v___x_2113_; 
v___x_2112_ = lean_unsigned_to_nat(0u);
v___x_2113_ = lean_nat_dec_eq(v_m_2107_, v___x_2112_);
if (v___x_2113_ == 0)
{
lean_object* v___x_2114_; uint8_t v___x_2115_; 
v___x_2114_ = lean_nat_sub(v_m_2107_, v___x_2106_);
lean_dec(v_m_2107_);
v___x_2115_ = lean_nat_dec_lt(v___x_2114_, v_x_2103_);
if (v___x_2115_ == 0)
{
v_x_2104_ = v___x_2114_;
goto _start;
}
else
{
lean_object* v___x_2117_; 
lean_dec(v___x_2114_);
lean_dec(v_x_2103_);
v___x_2117_ = lean_box(0);
return v___x_2117_;
}
}
else
{
lean_object* v___x_2118_; 
lean_dec(v_m_2107_);
lean_dec(v_x_2103_);
v___x_2118_ = lean_box(0);
return v___x_2118_;
}
}
}
else
{
uint8_t v___x_2119_; 
lean_dec(v_x_2103_);
v___x_2119_ = lean_nat_dec_lt(v_m_2107_, v_x_2104_);
if (v___x_2119_ == 0)
{
lean_object* v___x_2120_; 
lean_dec(v_m_2107_);
lean_dec(v_x_2104_);
v___x_2120_ = lean_box(0);
return v___x_2120_;
}
else
{
lean_object* v___x_2121_; 
v___x_2121_ = lean_nat_add(v_m_2107_, v___x_2106_);
lean_dec(v_m_2107_);
v_x_2103_ = v___x_2121_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__1___redArg___boxed(lean_object* v_as_2123_, lean_object* v_k_2124_, lean_object* v_x_2125_, lean_object* v_x_2126_){
_start:
{
lean_object* v_res_2127_; 
v_res_2127_ = l_Array_binSearchAux___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__1___redArg(v_as_2123_, v_k_2124_, v_x_2125_, v_x_2126_);
lean_dec_ref(v_k_2124_);
lean_dec_ref(v_as_2123_);
return v_res_2127_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f___closed__0(void){
_start:
{
lean_object* v___x_2128_; 
v___x_2128_ = l_Lean_PersistentHashMap_instInhabited___redArg();
return v___x_2128_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f___closed__1(void){
_start:
{
lean_object* v___x_2129_; lean_object* v___x_2130_; 
v___x_2129_ = lean_obj_once(&l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f___closed__0, &l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f___closed__0_once, _init_l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f___closed__0);
v___x_2130_ = lean_thunk_pure(v___x_2129_);
return v___x_2130_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f___closed__2(void){
_start:
{
lean_object* v___x_2131_; lean_object* v___x_2132_; lean_object* v___x_2133_; 
v___x_2131_ = lean_obj_once(&l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f___closed__1, &l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f___closed__1_once, _init_l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f___closed__1);
v___x_2132_ = lean_box(0);
v___x_2133_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2133_, 0, v___x_2132_);
lean_ctor_set(v___x_2133_, 1, v___x_2131_);
return v___x_2133_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f___closed__3(void){
_start:
{
lean_object* v___x_2134_; lean_object* v___x_2135_; 
v___x_2134_ = lean_obj_once(&l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f___closed__2, &l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f___closed__2_once, _init_l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f___closed__2);
v___x_2135_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_2134_);
return v___x_2135_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f(lean_object* v_env_2136_, lean_object* v_fid_2137_){
_start:
{
lean_object* v___x_2138_; lean_object* v___x_2139_; lean_object* v___x_2151_; 
v___x_2138_ = lean_obj_once(&l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f___closed__2, &l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f___closed__2_once, _init_l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f___closed__2);
v___x_2139_ = l_Lean_Compiler_LCNF_UnreachableBranches_functionSummariesExt;
v___x_2151_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_2136_, v_fid_2137_);
if (!lean_is_scalar(v___x_2151_))
{
lean_object* v_val_2152_; lean_object* v___x_2174_; lean_object* v___x_2175_; lean_object* v___x_2176_; uint8_t v___x_2177_; 
v_val_2152_ = lean_ctor_get(v___x_2151_, 0);
lean_inc(v_val_2152_);
lean_dec_ref_known(v___x_2151_, 1);
v___x_2174_ = l_Lean_PersistentEnvExtension_getModuleIREntries___redArg(v___x_2138_, v___x_2139_, v_env_2136_, v_val_2152_);
v___x_2175_ = lean_unsigned_to_nat(0u);
v___x_2176_ = lean_array_get_size(v___x_2174_);
v___x_2177_ = lean_nat_dec_lt(v___x_2175_, v___x_2176_);
if (v___x_2177_ == 0)
{
lean_dec_ref(v___x_2174_);
goto v___jp_2153_;
}
else
{
lean_object* v___x_2178_; lean_object* v___x_2179_; uint8_t v___x_2180_; 
v___x_2178_ = lean_unsigned_to_nat(1u);
v___x_2179_ = lean_nat_sub(v___x_2176_, v___x_2178_);
v___x_2180_ = lean_nat_dec_le(v___x_2175_, v___x_2179_);
if (v___x_2180_ == 0)
{
lean_dec(v___x_2179_);
lean_dec_ref(v___x_2174_);
goto v___jp_2153_;
}
else
{
lean_object* v___x_2181_; lean_object* v___x_2182_; lean_object* v___x_2183_; 
v___x_2181_ = lean_box(0);
lean_inc(v_fid_2137_);
v___x_2182_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2182_, 0, v_fid_2137_);
lean_ctor_set(v___x_2182_, 1, v___x_2181_);
v___x_2183_ = l_Array_binSearchAux___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__1___redArg(v___x_2174_, v___x_2182_, v___x_2175_, v___x_2179_);
lean_dec_ref_known(v___x_2182_, 2);
lean_dec_ref(v___x_2174_);
if (!lean_is_scalar(v___x_2183_))
{
lean_object* v_val_2184_; lean_object* v___x_2186_; uint8_t v_isShared_2187_; uint8_t v_isSharedCheck_2192_; 
lean_dec(v_val_2152_);
lean_dec(v_fid_2137_);
v_val_2184_ = lean_ctor_get(v___x_2183_, 0);
v_isSharedCheck_2192_ = !lean_is_exclusive(v___x_2183_);
if (v_isSharedCheck_2192_ == 0)
{
v___x_2186_ = v___x_2183_;
v_isShared_2187_ = v_isSharedCheck_2192_;
goto v_resetjp_2185_;
}
else
{
lean_inc(v_val_2184_);
lean_dec(v___x_2183_);
v___x_2186_ = lean_box(0);
v_isShared_2187_ = v_isSharedCheck_2192_;
goto v_resetjp_2185_;
}
v_resetjp_2185_:
{
lean_object* v_snd_2188_; lean_object* v___x_2190_; 
v_snd_2188_ = lean_ctor_get(v_val_2184_, 1);
lean_inc(v_snd_2188_);
lean_dec(v_val_2184_);
if (v_isShared_2187_ == 0)
{
lean_ctor_set(v___x_2186_, 0, v_snd_2188_);
v___x_2190_ = v___x_2186_;
goto v_reusejp_2189_;
}
else
{
lean_object* v_reuseFailAlloc_2191_; 
v_reuseFailAlloc_2191_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2191_, 0, v_snd_2188_);
v___x_2190_ = v_reuseFailAlloc_2191_;
goto v_reusejp_2189_;
}
v_reusejp_2189_:
{
return v___x_2190_;
}
}
}
else
{
goto v___jp_2153_;
}
}
}
v___jp_2153_:
{
uint8_t v___x_2154_; lean_object* v___x_2155_; lean_object* v___x_2156_; lean_object* v___x_2157_; uint8_t v___x_2158_; 
v___x_2154_ = 0;
v___x_2155_ = l_Lean_PersistentEnvExtension_getModuleEntries___redArg(v___x_2138_, v___x_2139_, v_env_2136_, v_val_2152_, v___x_2154_);
lean_dec(v_val_2152_);
v___x_2156_ = lean_unsigned_to_nat(0u);
v___x_2157_ = lean_array_get_size(v___x_2155_);
v___x_2158_ = lean_nat_dec_lt(v___x_2156_, v___x_2157_);
if (v___x_2158_ == 0)
{
lean_dec_ref(v___x_2155_);
goto v___jp_2140_;
}
else
{
lean_object* v___x_2159_; lean_object* v___x_2160_; uint8_t v___x_2161_; 
v___x_2159_ = lean_unsigned_to_nat(1u);
v___x_2160_ = lean_nat_sub(v___x_2157_, v___x_2159_);
v___x_2161_ = lean_nat_dec_le(v___x_2156_, v___x_2160_);
if (v___x_2161_ == 0)
{
lean_dec(v___x_2160_);
lean_dec_ref(v___x_2155_);
goto v___jp_2140_;
}
else
{
lean_object* v___x_2162_; lean_object* v___x_2163_; lean_object* v___x_2164_; 
v___x_2162_ = lean_box(0);
lean_inc(v_fid_2137_);
v___x_2163_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2163_, 0, v_fid_2137_);
lean_ctor_set(v___x_2163_, 1, v___x_2162_);
v___x_2164_ = l_Array_binSearchAux___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__1___redArg(v___x_2155_, v___x_2163_, v___x_2156_, v___x_2160_);
lean_dec_ref_known(v___x_2163_, 2);
lean_dec_ref(v___x_2155_);
if (!lean_is_scalar(v___x_2164_))
{
lean_object* v_val_2165_; lean_object* v___x_2167_; uint8_t v_isShared_2168_; uint8_t v_isSharedCheck_2173_; 
lean_dec(v_fid_2137_);
v_val_2165_ = lean_ctor_get(v___x_2164_, 0);
v_isSharedCheck_2173_ = !lean_is_exclusive(v___x_2164_);
if (v_isSharedCheck_2173_ == 0)
{
v___x_2167_ = v___x_2164_;
v_isShared_2168_ = v_isSharedCheck_2173_;
goto v_resetjp_2166_;
}
else
{
lean_inc(v_val_2165_);
lean_dec(v___x_2164_);
v___x_2167_ = lean_box(0);
v_isShared_2168_ = v_isSharedCheck_2173_;
goto v_resetjp_2166_;
}
v_resetjp_2166_:
{
lean_object* v_snd_2169_; lean_object* v___x_2171_; 
v_snd_2169_ = lean_ctor_get(v_val_2165_, 1);
lean_inc(v_snd_2169_);
lean_dec(v_val_2165_);
if (v_isShared_2168_ == 0)
{
lean_ctor_set(v___x_2167_, 0, v_snd_2169_);
v___x_2171_ = v___x_2167_;
goto v_reusejp_2170_;
}
else
{
lean_object* v_reuseFailAlloc_2172_; 
v_reuseFailAlloc_2172_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2172_, 0, v_snd_2169_);
v___x_2171_ = v_reuseFailAlloc_2172_;
goto v_reusejp_2170_;
}
v_reusejp_2170_:
{
return v___x_2171_;
}
}
}
else
{
goto v___jp_2140_;
}
}
}
}
}
else
{
goto v___jp_2140_;
}
v___jp_2140_:
{
lean_object* v_toEnvExtension_2141_; lean_object* v_asyncMode_2142_; lean_object* v___x_2143_; uint8_t v___x_2144_; lean_object* v___x_2145_; lean_object* v___x_2146_; lean_object* v_state_2147_; lean_object* v_snd_2148_; lean_object* v___x_2149_; lean_object* v___x_2150_; 
v_toEnvExtension_2141_ = lean_ctor_get(v___x_2139_, 0);
v_asyncMode_2142_ = lean_ctor_get(v_toEnvExtension_2141_, 2);
v___x_2143_ = lean_box(0);
v___x_2144_ = 0;
v___x_2145_ = lean_obj_once(&l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f___closed__3, &l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f___closed__3_once, _init_l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f___closed__3);
v___x_2146_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_2145_, v_toEnvExtension_2141_, v_env_2136_, v_asyncMode_2142_, v___x_2143_, v___x_2144_);
v_state_2147_ = lean_ctor_get(v___x_2146_, 1);
lean_inc(v_state_2147_);
lean_dec(v___x_2146_);
v_snd_2148_ = lean_ctor_get(v_state_2147_, 1);
lean_inc(v_snd_2148_);
lean_dec(v_state_2147_);
v___x_2149_ = lean_thunk_get_own(v_snd_2148_);
lean_dec(v_snd_2148_);
v___x_2150_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0___redArg(v___x_2149_, v_fid_2137_);
lean_dec(v_fid_2137_);
lean_dec(v___x_2149_);
return v___x_2150_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f___boxed(lean_object* v_env_2193_, lean_object* v_fid_2194_){
_start:
{
lean_object* v_res_2195_; 
v_res_2195_ = l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f(v_env_2193_, v_fid_2194_);
lean_dec_ref(v_env_2193_);
return v_res_2195_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0(lean_object* v_00_u03b2_2196_, lean_object* v_x_2197_, lean_object* v_x_2198_){
_start:
{
lean_object* v___x_2199_; 
v___x_2199_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0___redArg(v_x_2197_, v_x_2198_);
return v___x_2199_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0___boxed(lean_object* v_00_u03b2_2200_, lean_object* v_x_2201_, lean_object* v_x_2202_){
_start:
{
lean_object* v_res_2203_; 
v_res_2203_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0(v_00_u03b2_2200_, v_x_2201_, v_x_2202_);
lean_dec(v_x_2202_);
lean_dec_ref(v_x_2201_);
return v_res_2203_;
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__1(lean_object* v_as_2204_, lean_object* v_k_2205_, lean_object* v_x_2206_, lean_object* v_x_2207_, lean_object* v_x_2208_){
_start:
{
lean_object* v___x_2209_; 
v___x_2209_ = l_Array_binSearchAux___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__1___redArg(v_as_2204_, v_k_2205_, v_x_2206_, v_x_2207_);
return v___x_2209_;
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__1___boxed(lean_object* v_as_2210_, lean_object* v_k_2211_, lean_object* v_x_2212_, lean_object* v_x_2213_, lean_object* v_x_2214_){
_start:
{
lean_object* v_res_2215_; 
v_res_2215_ = l_Array_binSearchAux___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__1(v_as_2210_, v_k_2211_, v_x_2212_, v_x_2213_, v_x_2214_);
lean_dec_ref(v_k_2211_);
lean_dec_ref(v_as_2210_);
return v_res_2215_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0_spec__0(lean_object* v_00_u03b2_2216_, lean_object* v_x_2217_, size_t v_x_2218_, lean_object* v_x_2219_){
_start:
{
lean_object* v___x_2220_; 
v___x_2220_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0_spec__0___redArg(v_x_2217_, v_x_2218_, v_x_2219_);
return v___x_2220_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0_spec__0___boxed(lean_object* v_00_u03b2_2221_, lean_object* v_x_2222_, lean_object* v_x_2223_, lean_object* v_x_2224_){
_start:
{
size_t v_x_670__boxed_2225_; lean_object* v_res_2226_; 
v_x_670__boxed_2225_ = lean_unbox_usize(v_x_2223_);
lean_dec(v_x_2223_);
v_res_2226_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0_spec__0(v_00_u03b2_2221_, v_x_2222_, v_x_670__boxed_2225_, v_x_2224_);
lean_dec(v_x_2224_);
lean_dec_ref(v_x_2222_);
return v_res_2226_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_2227_, lean_object* v_keys_2228_, lean_object* v_vals_2229_, lean_object* v_heq_2230_, lean_object* v_k_2231_, lean_object* v_miss_2232_, size_t v_i_2233_){
_start:
{
lean_object* v___x_2234_; 
v___x_2234_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0_spec__0_spec__1___redArg(v_keys_2228_, v_vals_2229_, v_k_2231_, v_miss_2232_, v_i_2233_);
return v___x_2234_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_2235_, lean_object* v_keys_2236_, lean_object* v_vals_2237_, lean_object* v_heq_2238_, lean_object* v_k_2239_, lean_object* v_miss_2240_, lean_object* v_i_2241_){
_start:
{
size_t v_i_boxed_2242_; lean_object* v_res_2243_; 
v_i_boxed_2242_ = lean_unbox_usize(v_i_2241_);
lean_dec(v_i_2241_);
v_res_2243_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f_spec__0_spec__0_spec__1(v_00_u03b2_2235_, v_keys_2236_, v_vals_2237_, v_heq_2238_, v_k_2239_, v_miss_2240_, v_i_boxed_2242_);
lean_dec(v_miss_2240_);
lean_dec(v_k_2239_);
lean_dec_ref(v_vals_2237_);
lean_dec_ref(v_keys_2236_);
return v_res_2243_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_UnreachableBranches_getAssignment___redArg___closed__0(void){
_start:
{
lean_object* v___x_2244_; 
v___x_2244_ = l_Std_HashMap_instInhabited___redArg();
return v___x_2244_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_UnreachableBranches_getAssignment___redArg(lean_object* v_a_2245_, lean_object* v_a_2246_){
_start:
{
lean_object* v___x_2248_; lean_object* v___x_2249_; lean_object* v_assignments_2250_; lean_object* v_currFnIdx_2251_; lean_object* v___x_2252_; uint8_t v_tag_2253_; 
v___x_2248_ = lean_obj_once(&l_Lean_Compiler_LCNF_UnreachableBranches_getAssignment___redArg___closed__0, &l_Lean_Compiler_LCNF_UnreachableBranches_getAssignment___redArg___closed__0_once, _init_l_Lean_Compiler_LCNF_UnreachableBranches_getAssignment___redArg___closed__0);
v___x_2249_ = lean_st_ref_get(v_a_2246_);
v_assignments_2250_ = lean_ctor_get(v___x_2249_, 0);
lean_inc_ref(v_assignments_2250_);
lean_dec(v___x_2249_);
v_currFnIdx_2251_ = lean_ctor_get(v_a_2245_, 1);
v___x_2252_ = lean_array_get(v___x_2248_, v_assignments_2250_, v_currFnIdx_2251_);
lean_dec_ref(v_assignments_2250_);
v_tag_2253_ = 0;
struct lean_results_1 _res = {v___x_2252_, v_tag_2253_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_getAssignment___redArg___boxed(lean_object* v_a_2254_, lean_object* v_a_2255_, lean_object* v_a_2256_){
_start:
{
lean_object* v_res_2257_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_UnreachableBranches_getAssignment___redArg(v_a_2254_, v_a_2255_);
v_res_2257_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2257_, 0, _res.v0);
}
lean_dec(v_a_2255_);
lean_dec_ref(v_a_2254_);
return v_res_2257_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_UnreachableBranches_getAssignment(lean_object* v_a_2258_, lean_object* v_a_2259_, lean_object* v_a_2260_, lean_object* v_a_2261_, lean_object* v_a_2262_, lean_object* v_a_2263_){
_start:
{
return l_Lean_Compiler_LCNF_UnreachableBranches_getAssignment___redArg(v_a_2258_, v_a_2259_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_getAssignment___boxed(lean_object* v_a_2267_, lean_object* v_a_2268_, lean_object* v_a_2269_, lean_object* v_a_2270_, lean_object* v_a_2271_, lean_object* v_a_2272_, lean_object* v_a_2273_){
_start:
{
lean_object* v_res_2274_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_UnreachableBranches_getAssignment(v_a_2267_, v_a_2268_, v_a_2269_, v_a_2270_, v_a_2271_, v_a_2272_);
v_res_2274_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2274_, 0, _res.v0);
}
lean_dec(v_a_2272_);
lean_dec_ref(v_a_2271_);
lean_dec(v_a_2270_);
lean_dec_ref(v_a_2269_);
lean_dec(v_a_2268_);
lean_dec_ref(v_a_2267_);
return v_res_2274_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_UnreachableBranches_getFunVal___redArg(lean_object* v_funIdx_2275_, lean_object* v_a_2276_){
_start:
{
lean_object* v___x_2278_; lean_object* v___x_2279_; lean_object* v_funVals_2280_; lean_object* v___x_2281_; uint8_t v_tag_2282_; 
v___x_2278_ = lean_box(0);
v___x_2279_ = lean_st_ref_get(v_a_2276_);
v_funVals_2280_ = lean_ctor_get(v___x_2279_, 1);
lean_inc_ref(v_funVals_2280_);
lean_dec(v___x_2279_);
v___x_2281_ = lean_array_get(v___x_2278_, v_funVals_2280_, v_funIdx_2275_);
lean_dec_ref(v_funVals_2280_);
v_tag_2282_ = 0;
struct lean_results_1 _res = {v___x_2281_, v_tag_2282_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_getFunVal___redArg___boxed(lean_object* v_funIdx_2283_, lean_object* v_a_2284_, lean_object* v_a_2285_){
_start:
{
lean_object* v_res_2286_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_UnreachableBranches_getFunVal___redArg(v_funIdx_2283_, v_a_2284_);
v_res_2286_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2286_, 0, _res.v0);
}
lean_dec(v_a_2284_);
lean_dec(v_funIdx_2283_);
return v_res_2286_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_UnreachableBranches_getFunVal(lean_object* v_funIdx_2287_, lean_object* v_a_2288_, lean_object* v_a_2289_, lean_object* v_a_2290_, lean_object* v_a_2291_, lean_object* v_a_2292_, lean_object* v_a_2293_){
_start:
{
return l_Lean_Compiler_LCNF_UnreachableBranches_getFunVal___redArg(v_funIdx_2287_, v_a_2289_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_getFunVal___boxed(lean_object* v_funIdx_2297_, lean_object* v_a_2298_, lean_object* v_a_2299_, lean_object* v_a_2300_, lean_object* v_a_2301_, lean_object* v_a_2302_, lean_object* v_a_2303_, lean_object* v_a_2304_){
_start:
{
lean_object* v_res_2305_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_UnreachableBranches_getFunVal(v_funIdx_2297_, v_a_2298_, v_a_2299_, v_a_2300_, v_a_2301_, v_a_2302_, v_a_2303_);
v_res_2305_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2305_, 0, _res.v0);
}
lean_dec(v_a_2303_);
lean_dec_ref(v_a_2302_);
lean_dec(v_a_2301_);
lean_dec_ref(v_a_2300_);
lean_dec(v_a_2299_);
lean_dec_ref(v_a_2298_);
lean_dec(v_funIdx_2297_);
return v_res_2305_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_findFunVal_x3f_spec__0(lean_object* v_declName_2306_, lean_object* v_as_2307_, lean_object* v_j_2308_){
_start:
{
lean_object* v___x_2309_; uint8_t v___x_2310_; 
v___x_2309_ = lean_array_get_size(v_as_2307_);
v___x_2310_ = lean_nat_dec_lt(v_j_2308_, v___x_2309_);
if (v___x_2310_ == 0)
{
lean_object* v___x_2311_; 
lean_dec(v_j_2308_);
v___x_2311_ = lean_box(0);
return v___x_2311_;
}
else
{
lean_object* v___x_2312_; lean_object* v_toSignature_2313_; lean_object* v_name_2314_; uint8_t v___x_2315_; 
v___x_2312_ = lean_array_fget_borrowed(v_as_2307_, v_j_2308_);
v_toSignature_2313_ = lean_ctor_get(v___x_2312_, 0);
v_name_2314_ = lean_ctor_get(v_toSignature_2313_, 0);
v___x_2315_ = lean_name_eq(v_name_2314_, v_declName_2306_);
if (v___x_2315_ == 0)
{
lean_object* v___x_2316_; lean_object* v___x_2317_; 
v___x_2316_ = lean_unsigned_to_nat(1u);
v___x_2317_ = lean_nat_add(v_j_2308_, v___x_2316_);
lean_dec(v_j_2308_);
v_j_2308_ = v___x_2317_;
goto _start;
}
else
{
lean_object* v___x_2319_; 
v___x_2319_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2319_, 0, v_j_2308_);
return v___x_2319_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_findFunVal_x3f_spec__0___boxed(lean_object* v_declName_2320_, lean_object* v_as_2321_, lean_object* v_j_2322_){
_start:
{
lean_object* v_res_2323_; 
v_res_2323_ = l_Array_findIdx_x3f_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_findFunVal_x3f_spec__0(v_declName_2320_, v_as_2321_, v_j_2322_);
lean_dec_ref(v_as_2321_);
lean_dec(v_declName_2320_);
return v_res_2323_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_UnreachableBranches_findFunVal_x3f___redArg(lean_object* v_declName_2324_, lean_object* v_a_2325_, lean_object* v_a_2326_){
_start:
{
lean_object* v_decls_2328_; lean_object* v___x_2329_; lean_object* v___x_2330_; 
v_decls_2328_ = lean_ctor_get(v_a_2325_, 0);
v___x_2329_ = lean_unsigned_to_nat(0u);
v___x_2330_ = l_Array_findIdx_x3f_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_findFunVal_x3f_spec__0(v_declName_2324_, v_decls_2328_, v___x_2329_);
if (!lean_is_scalar(v___x_2330_))
{
lean_object* v_val_2333_; lean_object* v___x_2335_; uint8_t v_isShared_2336_; uint8_t v_isSharedCheck_2343_; 
v_val_2333_ = lean_ctor_get(v___x_2330_, 0);
v_isSharedCheck_2343_ = !lean_is_exclusive(v___x_2330_);
if (v_isSharedCheck_2343_ == 0)
{
v___x_2335_ = v___x_2330_;
v_isShared_2336_ = v_isSharedCheck_2343_;
goto v_resetjp_2334_;
}
else
{
lean_inc(v_val_2333_);
lean_dec(v___x_2330_);
v___x_2335_ = lean_box(0);
v_isShared_2336_ = v_isSharedCheck_2343_;
goto v_resetjp_2334_;
}
v_resetjp_2334_:
{
lean_object* v___y_2337_; uint8_t v___y_2338_; lean_object* v___x_2340_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_UnreachableBranches_getFunVal___redArg(v_val_2333_, v_a_2326_);
v___y_2337_ = _res.v0;
v___y_2338_ = _res.v1;
}
lean_dec(v_val_2333_);
if (v_isShared_2336_ == 0)
{
lean_ctor_set(v___x_2335_, 0, v___y_2337_);
v___x_2340_ = v___x_2335_;
goto v_reusejp_2339_;
}
else
{
lean_object* v_reuseFailAlloc_2342_; 
v_reuseFailAlloc_2342_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2342_, 0, v___y_2337_);
v___x_2340_ = v_reuseFailAlloc_2342_;
goto v_reusejp_2339_;
}
v_reusejp_2339_:
{
uint8_t v_tag_2341_; 
v_tag_2341_ = 0;
struct lean_results_1 _res = {v___x_2340_, v_tag_2341_};
return _res;
}
}
}
else
{
lean_object* v___x_2331_; uint8_t v_tag_2332_; 
v___x_2331_ = lean_box(0);
v_tag_2332_ = 0;
struct lean_results_1 _res = {v___x_2331_, v_tag_2332_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_findFunVal_x3f___redArg___boxed(lean_object* v_declName_2344_, lean_object* v_a_2345_, lean_object* v_a_2346_, lean_object* v_a_2347_){
_start:
{
lean_object* v_res_2348_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_UnreachableBranches_findFunVal_x3f___redArg(v_declName_2344_, v_a_2345_, v_a_2346_);
v_res_2348_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2348_, 0, _res.v0);
}
lean_dec(v_a_2346_);
lean_dec_ref(v_a_2345_);
lean_dec(v_declName_2344_);
return v_res_2348_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_UnreachableBranches_findFunVal_x3f(lean_object* v_declName_2349_, lean_object* v_a_2350_, lean_object* v_a_2351_, lean_object* v_a_2352_, lean_object* v_a_2353_, lean_object* v_a_2354_, lean_object* v_a_2355_){
_start:
{
return l_Lean_Compiler_LCNF_UnreachableBranches_findFunVal_x3f___redArg(v_declName_2349_, v_a_2350_, v_a_2351_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_findFunVal_x3f___boxed(lean_object* v_declName_2359_, lean_object* v_a_2360_, lean_object* v_a_2361_, lean_object* v_a_2362_, lean_object* v_a_2363_, lean_object* v_a_2364_, lean_object* v_a_2365_, lean_object* v_a_2366_){
_start:
{
lean_object* v_res_2367_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_UnreachableBranches_findFunVal_x3f(v_declName_2359_, v_a_2360_, v_a_2361_, v_a_2362_, v_a_2363_, v_a_2364_, v_a_2365_);
v_res_2367_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2367_, 0, _res.v0);
}
lean_dec(v_a_2365_);
lean_dec_ref(v_a_2364_);
lean_dec(v_a_2363_);
lean_dec_ref(v_a_2362_);
lean_dec(v_a_2361_);
lean_dec_ref(v_a_2360_);
lean_dec(v_declName_2359_);
return v_res_2367_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_UnreachableBranches_modifyAssignment___redArg(lean_object* v_f_2368_, lean_object* v_a_2369_, lean_object* v_a_2370_){
_start:
{
lean_object* v_currFnIdx_2372_; lean_object* v___x_2373_; lean_object* v_assignments_2374_; lean_object* v_funVals_2375_; lean_object* v___x_2377_; uint8_t v_isShared_2378_; uint8_t v_isSharedCheck_2394_; 
v_currFnIdx_2372_ = lean_ctor_get(v_a_2369_, 1);
v___x_2373_ = lean_st_ref_take(v_a_2370_);
v_assignments_2374_ = lean_ctor_get(v___x_2373_, 0);
v_funVals_2375_ = lean_ctor_get(v___x_2373_, 1);
v_isSharedCheck_2394_ = !lean_is_exclusive(v___x_2373_);
if (v_isSharedCheck_2394_ == 0)
{
v___x_2377_ = v___x_2373_;
v_isShared_2378_ = v_isSharedCheck_2394_;
goto v_resetjp_2376_;
}
else
{
lean_inc(v_funVals_2375_);
lean_inc(v_assignments_2374_);
lean_dec(v___x_2373_);
v___x_2377_ = lean_box(0);
v_isShared_2378_ = v_isSharedCheck_2394_;
goto v_resetjp_2376_;
}
v_resetjp_2376_:
{
lean_object* v___x_2379_; lean_object* v___y_2381_; lean_object* v___x_2387_; uint8_t v___x_2388_; 
v___x_2379_ = lean_box(0);
v___x_2387_ = lean_array_get_size(v_assignments_2374_);
v___x_2388_ = lean_nat_dec_lt(v_currFnIdx_2372_, v___x_2387_);
if (v___x_2388_ == 0)
{
lean_dec_ref(v_f_2368_);
v___y_2381_ = v_assignments_2374_;
goto v___jp_2380_;
}
else
{
lean_object* v_xs_2389_; lean_object* v_v_2390_; lean_object* v_xs_x27_2391_; lean_object* v___x_2392_; lean_object* v___x_2393_; 
v_xs_2389_ = lean_ensure_exclusive_array(v_assignments_2374_);
v_v_2390_ = lean_array_fget_borrowed(v_xs_2389_, v_currFnIdx_2372_);
v_xs_x27_2391_ = lean_array_fset_exclusive_no_dec(v_xs_2389_, v_currFnIdx_2372_, v___x_2379_);
v___x_2392_ = lean_apply_1(v_f_2368_, v_v_2390_);
v___x_2393_ = lean_array_fset(v_xs_x27_2391_, v_currFnIdx_2372_, v___x_2392_);
v___y_2381_ = v___x_2393_;
goto v___jp_2380_;
}
v___jp_2380_:
{
lean_object* v___x_2383_; 
if (v_isShared_2378_ == 0)
{
lean_ctor_set(v___x_2377_, 0, v___y_2381_);
v___x_2383_ = v___x_2377_;
goto v_reusejp_2382_;
}
else
{
lean_object* v_reuseFailAlloc_2386_; 
v_reuseFailAlloc_2386_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2386_, 0, v___y_2381_);
lean_ctor_set(v_reuseFailAlloc_2386_, 1, v_funVals_2375_);
v___x_2383_ = v_reuseFailAlloc_2386_;
goto v_reusejp_2382_;
}
v_reusejp_2382_:
{
lean_object* v___x_2384_; uint8_t v_tag_2385_; 
v___x_2384_ = lean_st_ref_put(v_a_2370_, v___x_2383_);
v_tag_2385_ = 0;
struct lean_results_1 _res = {v___x_2379_, v_tag_2385_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_modifyAssignment___redArg___boxed(lean_object* v_f_2395_, lean_object* v_a_2396_, lean_object* v_a_2397_, lean_object* v_a_2398_){
_start:
{
lean_object* v_res_2399_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_UnreachableBranches_modifyAssignment___redArg(v_f_2395_, v_a_2396_, v_a_2397_);
v_res_2399_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2399_, 0, _res.v0);
}
lean_dec(v_a_2397_);
lean_dec_ref(v_a_2396_);
return v_res_2399_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_UnreachableBranches_modifyAssignment(lean_object* v_f_2400_, lean_object* v_a_2401_, lean_object* v_a_2402_, lean_object* v_a_2403_, lean_object* v_a_2404_, lean_object* v_a_2405_, lean_object* v_a_2406_){
_start:
{
return l_Lean_Compiler_LCNF_UnreachableBranches_modifyAssignment___redArg(v_f_2400_, v_a_2401_, v_a_2402_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_modifyAssignment___boxed(lean_object* v_f_2410_, lean_object* v_a_2411_, lean_object* v_a_2412_, lean_object* v_a_2413_, lean_object* v_a_2414_, lean_object* v_a_2415_, lean_object* v_a_2416_, lean_object* v_a_2417_){
_start:
{
lean_object* v_res_2418_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_UnreachableBranches_modifyAssignment(v_f_2410_, v_a_2411_, v_a_2412_, v_a_2413_, v_a_2414_, v_a_2415_, v_a_2416_);
v_res_2418_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2418_, 0, _res.v0);
}
lean_dec(v_a_2416_);
lean_dec_ref(v_a_2415_);
lean_dec(v_a_2414_);
lean_dec_ref(v_a_2413_);
lean_dec(v_a_2412_);
lean_dec_ref(v_a_2411_);
return v_res_2418_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0_spec__0___redArg(lean_object* v_a_2419_, lean_object* v_fallback_2420_, lean_object* v_x_2421_){
_start:
{
if (!lean_is_scalar(v_x_2421_))
{
lean_object* v_key_2422_; lean_object* v_value_2423_; lean_object* v_tail_2424_; uint8_t v___x_2425_; 
v_key_2422_ = lean_ctor_get(v_x_2421_, 0);
v_value_2423_ = lean_ctor_get(v_x_2421_, 1);
v_tail_2424_ = lean_ctor_get(v_x_2421_, 2);
v___x_2425_ = l_Lean_instBEqFVarId_beq(v_key_2422_, v_a_2419_);
if (v___x_2425_ == 0)
{
v_x_2421_ = v_tail_2424_;
goto _start;
}
else
{
lean_inc(v_value_2423_);
return v_value_2423_;
}
}
else
{
lean_inc(v_fallback_2420_);
return v_fallback_2420_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0_spec__0___redArg___boxed(lean_object* v_a_2427_, lean_object* v_fallback_2428_, lean_object* v_x_2429_){
_start:
{
lean_object* v_res_2430_; 
v_res_2430_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0_spec__0___redArg(v_a_2427_, v_fallback_2428_, v_x_2429_);
lean_dec(v_x_2429_);
lean_dec(v_fallback_2428_);
lean_dec(v_a_2427_);
return v_res_2430_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0___redArg(lean_object* v_m_2431_, lean_object* v_a_2432_, lean_object* v_fallback_2433_){
_start:
{
lean_object* v_buckets_2434_; lean_object* v___x_2435_; uint64_t v___x_2436_; uint64_t v___x_2437_; uint64_t v___x_2438_; uint64_t v_fold_2439_; uint64_t v___x_2440_; uint64_t v___x_2441_; uint64_t v___x_2442_; size_t v___x_2443_; size_t v___x_2444_; size_t v___x_2445_; size_t v___x_2446_; size_t v___x_2447_; lean_object* v___x_2448_; lean_object* v___x_2449_; 
v_buckets_2434_ = lean_ctor_get(v_m_2431_, 1);
v___x_2435_ = lean_array_get_size(v_buckets_2434_);
v___x_2436_ = l_Lean_instHashableFVarId_hash(v_a_2432_);
v___x_2437_ = 32ULL;
v___x_2438_ = lean_uint64_shift_right(v___x_2436_, v___x_2437_);
v_fold_2439_ = lean_uint64_xor(v___x_2436_, v___x_2438_);
v___x_2440_ = 16ULL;
v___x_2441_ = lean_uint64_shift_right(v_fold_2439_, v___x_2440_);
v___x_2442_ = lean_uint64_xor(v_fold_2439_, v___x_2441_);
v___x_2443_ = lean_uint64_to_usize(v___x_2442_);
v___x_2444_ = lean_usize_of_nat(v___x_2435_);
v___x_2445_ = ((size_t)1ULL);
v___x_2446_ = lean_usize_sub(v___x_2444_, v___x_2445_);
v___x_2447_ = lean_usize_land(v___x_2443_, v___x_2446_);
v___x_2448_ = lean_array_uget_borrowed(v_buckets_2434_, v___x_2447_);
v___x_2449_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0_spec__0___redArg(v_a_2432_, v_fallback_2433_, v___x_2448_);
return v___x_2449_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0___redArg___boxed(lean_object* v_m_2450_, lean_object* v_a_2451_, lean_object* v_fallback_2452_){
_start:
{
lean_object* v_res_2453_; 
v_res_2453_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0___redArg(v_m_2450_, v_a_2451_, v_fallback_2452_);
lean_dec(v_fallback_2452_);
lean_dec(v_a_2451_);
lean_dec_ref(v_m_2450_);
return v_res_2453_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_UnreachableBranches_findVarValue___redArg(lean_object* v_var_2454_, lean_object* v_a_2455_, lean_object* v_a_2456_){
_start:
{
lean_object* v___y_2458_; uint8_t v___y_2459_; lean_object* v___x_2460_; lean_object* v___x_2461_; uint8_t v_tag_2462_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_UnreachableBranches_getAssignment___redArg(v_a_2455_, v_a_2456_);
v___y_2458_ = _res.v0;
v___y_2459_ = _res.v1;
}
v___x_2460_ = lean_box(0);
v___x_2461_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0___redArg(v___y_2458_, v_var_2454_, v___x_2460_);
lean_dec(v___y_2458_);
v_tag_2462_ = 0;
struct lean_results_1 _res = {v___x_2461_, v_tag_2462_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_findVarValue___redArg___boxed(lean_object* v_var_2463_, lean_object* v_a_2464_, lean_object* v_a_2465_, lean_object* v_a_2466_){
_start:
{
lean_object* v_res_2467_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_UnreachableBranches_findVarValue___redArg(v_var_2463_, v_a_2464_, v_a_2465_);
v_res_2467_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2467_, 0, _res.v0);
}
lean_dec(v_a_2465_);
lean_dec_ref(v_a_2464_);
lean_dec(v_var_2463_);
return v_res_2467_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_UnreachableBranches_findVarValue(lean_object* v_var_2468_, lean_object* v_a_2469_, lean_object* v_a_2470_, lean_object* v_a_2471_, lean_object* v_a_2472_, lean_object* v_a_2473_, lean_object* v_a_2474_){
_start:
{
return l_Lean_Compiler_LCNF_UnreachableBranches_findVarValue___redArg(v_var_2468_, v_a_2469_, v_a_2470_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_findVarValue___boxed(lean_object* v_var_2478_, lean_object* v_a_2479_, lean_object* v_a_2480_, lean_object* v_a_2481_, lean_object* v_a_2482_, lean_object* v_a_2483_, lean_object* v_a_2484_, lean_object* v_a_2485_){
_start:
{
lean_object* v_res_2486_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_UnreachableBranches_findVarValue(v_var_2478_, v_a_2479_, v_a_2480_, v_a_2481_, v_a_2482_, v_a_2483_, v_a_2484_);
v_res_2486_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2486_, 0, _res.v0);
}
lean_dec(v_a_2484_);
lean_dec_ref(v_a_2483_);
lean_dec(v_a_2482_);
lean_dec_ref(v_a_2481_);
lean_dec(v_a_2480_);
lean_dec_ref(v_a_2479_);
lean_dec(v_var_2478_);
return v_res_2486_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0(lean_object* v_00_u03b2_2487_, lean_object* v_m_2488_, lean_object* v_a_2489_, lean_object* v_fallback_2490_){
_start:
{
lean_object* v___x_2491_; 
v___x_2491_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0___redArg(v_m_2488_, v_a_2489_, v_fallback_2490_);
return v___x_2491_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0___boxed(lean_object* v_00_u03b2_2492_, lean_object* v_m_2493_, lean_object* v_a_2494_, lean_object* v_fallback_2495_){
_start:
{
lean_object* v_res_2496_; 
v_res_2496_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0(v_00_u03b2_2492_, v_m_2493_, v_a_2494_, v_fallback_2495_);
lean_dec(v_fallback_2495_);
lean_dec(v_a_2494_);
lean_dec_ref(v_m_2493_);
return v_res_2496_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0_spec__0(lean_object* v_00_u03b2_2497_, lean_object* v_a_2498_, lean_object* v_fallback_2499_, lean_object* v_x_2500_){
_start:
{
lean_object* v___x_2501_; 
v___x_2501_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0_spec__0___redArg(v_a_2498_, v_fallback_2499_, v_x_2500_);
return v___x_2501_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0_spec__0___boxed(lean_object* v_00_u03b2_2502_, lean_object* v_a_2503_, lean_object* v_fallback_2504_, lean_object* v_x_2505_){
_start:
{
lean_object* v_res_2506_; 
v_res_2506_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0_spec__0(v_00_u03b2_2502_, v_a_2503_, v_fallback_2504_, v_x_2505_);
lean_dec(v_x_2505_);
lean_dec(v_fallback_2504_);
lean_dec(v_a_2503_);
return v_res_2506_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_UnreachableBranches_findArgValue___redArg(lean_object* v_arg_2507_, lean_object* v_a_2508_, lean_object* v_a_2509_){
_start:
{
if (lean_obj_tag(v_arg_2507_) == 1)
{
lean_object* v_fvarId_2511_; 
v_fvarId_2511_ = lean_ctor_get(v_arg_2507_, 0);
return l_Lean_Compiler_LCNF_UnreachableBranches_findVarValue___redArg(v_fvarId_2511_, v_a_2508_, v_a_2509_);
}
else
{
lean_object* v___x_2514_; uint8_t v_tag_2515_; 
v___x_2514_ = lean_box(1);
v_tag_2515_ = 0;
struct lean_results_1 _res = {v___x_2514_, v_tag_2515_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_findArgValue___redArg___boxed(lean_object* v_arg_2516_, lean_object* v_a_2517_, lean_object* v_a_2518_, lean_object* v_a_2519_){
_start:
{
lean_object* v_res_2520_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_UnreachableBranches_findArgValue___redArg(v_arg_2516_, v_a_2517_, v_a_2518_);
v_res_2520_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2520_, 0, _res.v0);
}
lean_dec(v_a_2518_);
lean_dec_ref(v_a_2517_);
lean_dec(v_arg_2516_);
return v_res_2520_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_UnreachableBranches_findArgValue(lean_object* v_arg_2521_, lean_object* v_a_2522_, lean_object* v_a_2523_, lean_object* v_a_2524_, lean_object* v_a_2525_, lean_object* v_a_2526_, lean_object* v_a_2527_){
_start:
{
return l_Lean_Compiler_LCNF_UnreachableBranches_findArgValue___redArg(v_arg_2521_, v_a_2522_, v_a_2523_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_findArgValue___boxed(lean_object* v_arg_2531_, lean_object* v_a_2532_, lean_object* v_a_2533_, lean_object* v_a_2534_, lean_object* v_a_2535_, lean_object* v_a_2536_, lean_object* v_a_2537_, lean_object* v_a_2538_){
_start:
{
lean_object* v_res_2539_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_UnreachableBranches_findArgValue(v_arg_2531_, v_a_2532_, v_a_2533_, v_a_2534_, v_a_2535_, v_a_2536_, v_a_2537_);
v_res_2539_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2539_, 0, _res.v0);
}
lean_dec(v_a_2537_);
lean_dec_ref(v_a_2536_);
lean_dec(v_a_2535_);
lean_dec_ref(v_a_2534_);
lean_dec(v_a_2533_);
lean_dec_ref(v_a_2532_);
lean_dec(v_arg_2531_);
return v_res_2539_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__2___redArg(lean_object* v_a_2540_, lean_object* v_b_2541_, lean_object* v_x_2542_){
_start:
{
if (!lean_is_scalar(v_x_2542_))
{
lean_object* v_key_2543_; lean_object* v_value_2544_; lean_object* v_tail_2545_; lean_object* v___x_2547_; uint8_t v_isShared_2548_; uint8_t v_isSharedCheck_2557_; 
v_key_2543_ = lean_ctor_get(v_x_2542_, 0);
v_value_2544_ = lean_ctor_get(v_x_2542_, 1);
v_tail_2545_ = lean_ctor_get(v_x_2542_, 2);
v_isSharedCheck_2557_ = !lean_is_exclusive(v_x_2542_);
if (v_isSharedCheck_2557_ == 0)
{
v___x_2547_ = v_x_2542_;
v_isShared_2548_ = v_isSharedCheck_2557_;
goto v_resetjp_2546_;
}
else
{
lean_inc(v_tail_2545_);
lean_inc(v_value_2544_);
lean_inc(v_key_2543_);
lean_dec(v_x_2542_);
v___x_2547_ = lean_box(0);
v_isShared_2548_ = v_isSharedCheck_2557_;
goto v_resetjp_2546_;
}
v_resetjp_2546_:
{
uint8_t v___x_2549_; 
v___x_2549_ = l_Lean_instBEqFVarId_beq(v_key_2543_, v_a_2540_);
if (v___x_2549_ == 0)
{
lean_object* v___x_2550_; lean_object* v___x_2552_; 
v___x_2550_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__2___redArg(v_a_2540_, v_b_2541_, v_tail_2545_);
if (v_isShared_2548_ == 0)
{
lean_ctor_set(v___x_2547_, 2, v___x_2550_);
v___x_2552_ = v___x_2547_;
goto v_reusejp_2551_;
}
else
{
lean_object* v_reuseFailAlloc_2553_; 
v_reuseFailAlloc_2553_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2553_, 0, v_key_2543_);
lean_ctor_set(v_reuseFailAlloc_2553_, 1, v_value_2544_);
lean_ctor_set(v_reuseFailAlloc_2553_, 2, v___x_2550_);
v___x_2552_ = v_reuseFailAlloc_2553_;
goto v_reusejp_2551_;
}
v_reusejp_2551_:
{
return v___x_2552_;
}
}
else
{
lean_object* v___x_2555_; 
lean_dec(v_value_2544_);
lean_dec(v_key_2543_);
if (v_isShared_2548_ == 0)
{
lean_ctor_set(v___x_2547_, 1, v_b_2541_);
lean_ctor_set(v___x_2547_, 0, v_a_2540_);
v___x_2555_ = v___x_2547_;
goto v_reusejp_2554_;
}
else
{
lean_object* v_reuseFailAlloc_2556_; 
v_reuseFailAlloc_2556_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2556_, 0, v_a_2540_);
lean_ctor_set(v_reuseFailAlloc_2556_, 1, v_b_2541_);
lean_ctor_set(v_reuseFailAlloc_2556_, 2, v_tail_2545_);
v___x_2555_ = v_reuseFailAlloc_2556_;
goto v_reusejp_2554_;
}
v_reusejp_2554_:
{
return v___x_2555_;
}
}
}
}
else
{
lean_dec(v_b_2541_);
lean_dec(v_a_2540_);
return v_x_2542_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__1_spec__2_spec__3___redArg(lean_object* v_x_2558_, lean_object* v_x_2559_){
_start:
{
if (!lean_is_scalar(v_x_2559_))
{
lean_object* v_key_2560_; lean_object* v_value_2561_; lean_object* v_tail_2562_; lean_object* v___x_2564_; uint8_t v_isShared_2565_; uint8_t v_isSharedCheck_2585_; 
v_key_2560_ = lean_ctor_get(v_x_2559_, 0);
v_value_2561_ = lean_ctor_get(v_x_2559_, 1);
v_tail_2562_ = lean_ctor_get(v_x_2559_, 2);
v_isSharedCheck_2585_ = !lean_is_exclusive(v_x_2559_);
if (v_isSharedCheck_2585_ == 0)
{
v___x_2564_ = v_x_2559_;
v_isShared_2565_ = v_isSharedCheck_2585_;
goto v_resetjp_2563_;
}
else
{
lean_inc(v_tail_2562_);
lean_inc(v_value_2561_);
lean_inc(v_key_2560_);
lean_dec(v_x_2559_);
v___x_2564_ = lean_box(0);
v_isShared_2565_ = v_isSharedCheck_2585_;
goto v_resetjp_2563_;
}
v_resetjp_2563_:
{
lean_object* v___x_2566_; uint64_t v___x_2567_; uint64_t v___x_2568_; uint64_t v___x_2569_; uint64_t v_fold_2570_; uint64_t v___x_2571_; uint64_t v___x_2572_; uint64_t v___x_2573_; size_t v___x_2574_; size_t v___x_2575_; size_t v___x_2576_; size_t v___x_2577_; size_t v___x_2578_; lean_object* v___x_2579_; lean_object* v___x_2581_; 
v___x_2566_ = lean_array_get_size(v_x_2558_);
v___x_2567_ = l_Lean_instHashableFVarId_hash(v_key_2560_);
v___x_2568_ = 32ULL;
v___x_2569_ = lean_uint64_shift_right(v___x_2567_, v___x_2568_);
v_fold_2570_ = lean_uint64_xor(v___x_2567_, v___x_2569_);
v___x_2571_ = 16ULL;
v___x_2572_ = lean_uint64_shift_right(v_fold_2570_, v___x_2571_);
v___x_2573_ = lean_uint64_xor(v_fold_2570_, v___x_2572_);
v___x_2574_ = lean_uint64_to_usize(v___x_2573_);
v___x_2575_ = lean_usize_of_nat(v___x_2566_);
v___x_2576_ = ((size_t)1ULL);
v___x_2577_ = lean_usize_sub(v___x_2575_, v___x_2576_);
v___x_2578_ = lean_usize_land(v___x_2574_, v___x_2577_);
v___x_2579_ = lean_array_uget_borrowed(v_x_2558_, v___x_2578_);
lean_inc(v___x_2579_);
if (v_isShared_2565_ == 0)
{
lean_ctor_set(v___x_2564_, 2, v___x_2579_);
v___x_2581_ = v___x_2564_;
goto v_reusejp_2580_;
}
else
{
lean_object* v_reuseFailAlloc_2584_; 
v_reuseFailAlloc_2584_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2584_, 0, v_key_2560_);
lean_ctor_set(v_reuseFailAlloc_2584_, 1, v_value_2561_);
lean_ctor_set(v_reuseFailAlloc_2584_, 2, v___x_2579_);
v___x_2581_ = v_reuseFailAlloc_2584_;
goto v_reusejp_2580_;
}
v_reusejp_2580_:
{
lean_object* v___x_2582_; 
v___x_2582_ = lean_array_uset(v_x_2558_, v___x_2578_, v___x_2581_);
v_x_2558_ = v___x_2582_;
v_x_2559_ = v_tail_2562_;
goto _start;
}
}
}
else
{
return v_x_2558_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__1_spec__2___redArg(lean_object* v_i_2586_, lean_object* v_source_2587_, lean_object* v_target_2588_){
_start:
{
lean_object* v___x_2589_; uint8_t v___x_2590_; 
v___x_2589_ = lean_array_get_size(v_source_2587_);
v___x_2590_ = lean_nat_dec_lt(v_i_2586_, v___x_2589_);
if (v___x_2590_ == 0)
{
lean_dec_ref(v_source_2587_);
lean_dec(v_i_2586_);
return v_target_2588_;
}
else
{
lean_object* v_xs_2591_; lean_object* v_es_2592_; lean_object* v___x_2593_; lean_object* v_source_2594_; lean_object* v_target_2595_; lean_object* v___x_2596_; lean_object* v___x_2597_; 
v_xs_2591_ = lean_ensure_exclusive_array(v_source_2587_);
v_es_2592_ = lean_array_fget_borrowed(v_xs_2591_, v_i_2586_);
v___x_2593_ = lean_box(0);
v_source_2594_ = lean_array_fset_exclusive_no_dec(v_xs_2591_, v_i_2586_, v___x_2593_);
v_target_2595_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__1_spec__2_spec__3___redArg(v_target_2588_, v_es_2592_);
v___x_2596_ = lean_unsigned_to_nat(1u);
v___x_2597_ = lean_nat_add(v_i_2586_, v___x_2596_);
lean_dec(v_i_2586_);
v_i_2586_ = v___x_2597_;
v_source_2587_ = v_source_2594_;
v_target_2588_ = v_target_2595_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__1___redArg(lean_object* v_data_2599_){
_start:
{
lean_object* v___x_2600_; lean_object* v___x_2601_; lean_object* v_nbuckets_2602_; lean_object* v___x_2603_; lean_object* v___x_2604_; lean_object* v___x_2605_; lean_object* v___x_2606_; lean_object* v___x_2607_; 
v___x_2600_ = lean_array_get_size(v_data_2599_);
v___x_2601_ = lean_unsigned_to_nat(2u);
v_nbuckets_2602_ = lean_nat_mul(v___x_2600_, v___x_2601_);
v___x_2603_ = lean_unsigned_to_nat(0u);
v___x_2604_ = lean_box(0);
v___x_2605_ = lean_mk_array(v_nbuckets_2602_, v___x_2604_);
v___x_2606_ = lean_array_propagate_mark(v_data_2599_, v___x_2605_);
v___x_2607_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__1_spec__2___redArg(v___x_2603_, v_data_2599_, v___x_2606_);
return v___x_2607_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__0___redArg(lean_object* v_a_2608_, lean_object* v_x_2609_){
_start:
{
if (!lean_is_scalar(v_x_2609_))
{
lean_object* v_key_2611_; lean_object* v_tail_2612_; uint8_t v___x_2613_; 
v_key_2611_ = lean_ctor_get(v_x_2609_, 0);
v_tail_2612_ = lean_ctor_get(v_x_2609_, 2);
v___x_2613_ = l_Lean_instBEqFVarId_beq(v_key_2611_, v_a_2608_);
if (v___x_2613_ == 0)
{
v_x_2609_ = v_tail_2612_;
goto _start;
}
else
{
return v___x_2613_;
}
}
else
{
uint8_t v___x_2610_; 
v___x_2610_ = 0;
return v___x_2610_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__0___redArg___boxed(lean_object* v_a_2615_, lean_object* v_x_2616_){
_start:
{
uint8_t v_res_2617_; lean_object* v_r_2618_; 
v_res_2617_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__0___redArg(v_a_2615_, v_x_2616_);
lean_dec(v_x_2616_);
lean_dec(v_a_2615_);
v_r_2618_ = lean_box(v_res_2617_);
return v_r_2618_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0___redArg(lean_object* v_m_2619_, lean_object* v_a_2620_, lean_object* v_b_2621_){
_start:
{
lean_object* v_size_2622_; lean_object* v_buckets_2623_; lean_object* v___x_2625_; uint8_t v_isShared_2626_; uint8_t v_isSharedCheck_2666_; 
v_size_2622_ = lean_ctor_get(v_m_2619_, 0);
v_buckets_2623_ = lean_ctor_get(v_m_2619_, 1);
v_isSharedCheck_2666_ = !lean_is_exclusive(v_m_2619_);
if (v_isSharedCheck_2666_ == 0)
{
v___x_2625_ = v_m_2619_;
v_isShared_2626_ = v_isSharedCheck_2666_;
goto v_resetjp_2624_;
}
else
{
lean_inc(v_buckets_2623_);
lean_inc(v_size_2622_);
lean_dec(v_m_2619_);
v___x_2625_ = lean_box(0);
v_isShared_2626_ = v_isSharedCheck_2666_;
goto v_resetjp_2624_;
}
v_resetjp_2624_:
{
lean_object* v___x_2627_; uint64_t v___x_2628_; uint64_t v___x_2629_; uint64_t v___x_2630_; uint64_t v_fold_2631_; uint64_t v___x_2632_; uint64_t v___x_2633_; uint64_t v___x_2634_; size_t v___x_2635_; size_t v___x_2636_; size_t v___x_2637_; size_t v___x_2638_; size_t v___x_2639_; lean_object* v_bkt_2640_; uint8_t v___x_2641_; 
v___x_2627_ = lean_array_get_size(v_buckets_2623_);
v___x_2628_ = l_Lean_instHashableFVarId_hash(v_a_2620_);
v___x_2629_ = 32ULL;
v___x_2630_ = lean_uint64_shift_right(v___x_2628_, v___x_2629_);
v_fold_2631_ = lean_uint64_xor(v___x_2628_, v___x_2630_);
v___x_2632_ = 16ULL;
v___x_2633_ = lean_uint64_shift_right(v_fold_2631_, v___x_2632_);
v___x_2634_ = lean_uint64_xor(v_fold_2631_, v___x_2633_);
v___x_2635_ = lean_uint64_to_usize(v___x_2634_);
v___x_2636_ = lean_usize_of_nat(v___x_2627_);
v___x_2637_ = ((size_t)1ULL);
v___x_2638_ = lean_usize_sub(v___x_2636_, v___x_2637_);
v___x_2639_ = lean_usize_land(v___x_2635_, v___x_2638_);
v_bkt_2640_ = lean_array_uget_borrowed(v_buckets_2623_, v___x_2639_);
v___x_2641_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__0___redArg(v_a_2620_, v_bkt_2640_);
if (v___x_2641_ == 0)
{
lean_object* v___x_2642_; lean_object* v_size_x27_2643_; lean_object* v___x_2644_; lean_object* v_buckets_x27_2645_; lean_object* v___x_2646_; lean_object* v___x_2647_; lean_object* v___x_2648_; lean_object* v___x_2649_; lean_object* v___x_2650_; uint8_t v___x_2651_; 
v___x_2642_ = lean_unsigned_to_nat(1u);
v_size_x27_2643_ = lean_nat_add(v_size_2622_, v___x_2642_);
lean_dec(v_size_2622_);
lean_inc(v_bkt_2640_);
v___x_2644_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2644_, 0, v_a_2620_);
lean_ctor_set(v___x_2644_, 1, v_b_2621_);
lean_ctor_set(v___x_2644_, 2, v_bkt_2640_);
v_buckets_x27_2645_ = lean_array_uset(v_buckets_2623_, v___x_2639_, v___x_2644_);
v___x_2646_ = lean_unsigned_to_nat(4u);
v___x_2647_ = lean_nat_mul(v_size_x27_2643_, v___x_2646_);
v___x_2648_ = lean_unsigned_to_nat(3u);
v___x_2649_ = lean_nat_div(v___x_2647_, v___x_2648_);
lean_dec(v___x_2647_);
v___x_2650_ = lean_array_get_size(v_buckets_x27_2645_);
v___x_2651_ = lean_nat_dec_le(v___x_2649_, v___x_2650_);
lean_dec(v___x_2649_);
if (v___x_2651_ == 0)
{
lean_object* v_val_2652_; lean_object* v___x_2654_; 
v_val_2652_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__1___redArg(v_buckets_x27_2645_);
if (v_isShared_2626_ == 0)
{
lean_ctor_set(v___x_2625_, 1, v_val_2652_);
lean_ctor_set(v___x_2625_, 0, v_size_x27_2643_);
v___x_2654_ = v___x_2625_;
goto v_reusejp_2653_;
}
else
{
lean_object* v_reuseFailAlloc_2655_; 
v_reuseFailAlloc_2655_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2655_, 0, v_size_x27_2643_);
lean_ctor_set(v_reuseFailAlloc_2655_, 1, v_val_2652_);
v___x_2654_ = v_reuseFailAlloc_2655_;
goto v_reusejp_2653_;
}
v_reusejp_2653_:
{
return v___x_2654_;
}
}
else
{
lean_object* v___x_2657_; 
if (v_isShared_2626_ == 0)
{
lean_ctor_set(v___x_2625_, 1, v_buckets_x27_2645_);
lean_ctor_set(v___x_2625_, 0, v_size_x27_2643_);
v___x_2657_ = v___x_2625_;
goto v_reusejp_2656_;
}
else
{
lean_object* v_reuseFailAlloc_2658_; 
v_reuseFailAlloc_2658_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2658_, 0, v_size_x27_2643_);
lean_ctor_set(v_reuseFailAlloc_2658_, 1, v_buckets_x27_2645_);
v___x_2657_ = v_reuseFailAlloc_2658_;
goto v_reusejp_2656_;
}
v_reusejp_2656_:
{
return v___x_2657_;
}
}
}
else
{
lean_object* v___x_2659_; lean_object* v_buckets_x27_2660_; lean_object* v___x_2661_; lean_object* v___x_2662_; lean_object* v___x_2664_; 
lean_inc(v_bkt_2640_);
v___x_2659_ = lean_box(0);
v_buckets_x27_2660_ = lean_array_uset(v_buckets_2623_, v___x_2639_, v___x_2659_);
v___x_2661_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__2___redArg(v_a_2620_, v_b_2621_, v_bkt_2640_);
v___x_2662_ = lean_array_uset(v_buckets_x27_2660_, v___x_2639_, v___x_2661_);
if (v_isShared_2626_ == 0)
{
lean_ctor_set(v___x_2625_, 1, v___x_2662_);
v___x_2664_ = v___x_2625_;
goto v_reusejp_2663_;
}
else
{
lean_object* v_reuseFailAlloc_2665_; 
v_reuseFailAlloc_2665_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2665_, 0, v_size_2622_);
lean_ctor_set(v_reuseFailAlloc_2665_, 1, v___x_2662_);
v___x_2664_ = v_reuseFailAlloc_2665_;
goto v_reusejp_2663_;
}
v_reusejp_2663_:
{
return v___x_2664_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment___redArg___lam__0(lean_object* v_var_2667_, lean_object* v___x_2668_, lean_object* v_x_2669_){
_start:
{
lean_object* v___x_2670_; 
v___x_2670_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0___redArg(v_x_2669_, v_var_2667_, v___x_2668_);
return v___x_2670_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment___redArg(lean_object* v_var_2671_, lean_object* v_newVal_2672_, lean_object* v_a_2673_, lean_object* v_a_2674_, lean_object* v_a_2675_){
_start:
{
lean_object* v___x_2677_; lean_object* v_env_2678_; lean_object* v___y_2679_; uint8_t v___y_2680_; 
v___x_2677_ = lean_st_ref_get(v_a_2675_);
v_env_2678_ = lean_ctor_get(v___x_2677_, 0);
lean_inc_ref(v_env_2678_);
lean_dec(v___x_2677_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_UnreachableBranches_findVarValue___redArg(v_var_2671_, v_a_2673_, v_a_2674_);
v___y_2679_ = _res.v0;
v___y_2680_ = _res.v1;
}
if (v___y_2680_ == 0)
{
lean_object* v___x_2681_; lean_object* v___f_2682_; 
v___x_2681_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_widening(v_env_2678_, v___y_2679_, v_newVal_2672_);
lean_dec_ref(v_env_2678_);
v___f_2682_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2682_, 0, v_var_2671_);
lean_closure_set(v___f_2682_, 1, v___x_2681_);
return l_Lean_Compiler_LCNF_UnreachableBranches_modifyAssignment___redArg(v___f_2682_, v_a_2673_, v_a_2674_);
}
else
{
uint8_t v_tag_2685_; 
lean_dec_ref(v_env_2678_);
lean_dec(v_newVal_2672_);
lean_dec(v_var_2671_);
v_tag_2685_ = 1;
struct lean_results_1 _res = {v___y_2679_, v_tag_2685_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment___redArg___boxed(lean_object* v_var_2686_, lean_object* v_newVal_2687_, lean_object* v_a_2688_, lean_object* v_a_2689_, lean_object* v_a_2690_, lean_object* v_a_2691_){
_start:
{
lean_object* v_res_2692_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment___redArg(v_var_2686_, v_newVal_2687_, v_a_2688_, v_a_2689_, v_a_2690_);
v_res_2692_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2692_, 0, _res.v0);
}
lean_dec(v_a_2690_);
lean_dec(v_a_2689_);
lean_dec_ref(v_a_2688_);
return v_res_2692_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment(lean_object* v_var_2693_, lean_object* v_newVal_2694_, lean_object* v_a_2695_, lean_object* v_a_2696_, lean_object* v_a_2697_, lean_object* v_a_2698_, lean_object* v_a_2699_, lean_object* v_a_2700_){
_start:
{
return l_Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment___redArg(v_var_2693_, v_newVal_2694_, v_a_2695_, v_a_2696_, v_a_2700_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment___boxed(lean_object* v_var_2704_, lean_object* v_newVal_2705_, lean_object* v_a_2706_, lean_object* v_a_2707_, lean_object* v_a_2708_, lean_object* v_a_2709_, lean_object* v_a_2710_, lean_object* v_a_2711_, lean_object* v_a_2712_){
_start:
{
lean_object* v_res_2713_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment(v_var_2704_, v_newVal_2705_, v_a_2706_, v_a_2707_, v_a_2708_, v_a_2709_, v_a_2710_, v_a_2711_);
v_res_2713_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2713_, 0, _res.v0);
}
lean_dec(v_a_2711_);
lean_dec_ref(v_a_2710_);
lean_dec(v_a_2709_);
lean_dec_ref(v_a_2708_);
lean_dec(v_a_2707_);
lean_dec_ref(v_a_2706_);
return v_res_2713_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0(lean_object* v_00_u03b2_2714_, lean_object* v_m_2715_, lean_object* v_a_2716_, lean_object* v_b_2717_){
_start:
{
lean_object* v___x_2718_; 
v___x_2718_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0___redArg(v_m_2715_, v_a_2716_, v_b_2717_);
return v___x_2718_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__0(lean_object* v_00_u03b2_2719_, lean_object* v_a_2720_, lean_object* v_x_2721_){
_start:
{
uint8_t v___x_2722_; 
v___x_2722_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__0___redArg(v_a_2720_, v_x_2721_);
return v___x_2722_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__0___boxed(lean_object* v_00_u03b2_2723_, lean_object* v_a_2724_, lean_object* v_x_2725_){
_start:
{
uint8_t v_res_2726_; lean_object* v_r_2727_; 
v_res_2726_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__0(v_00_u03b2_2723_, v_a_2724_, v_x_2725_);
lean_dec(v_x_2725_);
lean_dec(v_a_2724_);
v_r_2727_ = lean_box(v_res_2726_);
return v_r_2727_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__1(lean_object* v_00_u03b2_2728_, lean_object* v_data_2729_){
_start:
{
lean_object* v___x_2730_; 
v___x_2730_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__1___redArg(v_data_2729_);
return v___x_2730_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__2(lean_object* v_00_u03b2_2731_, lean_object* v_a_2732_, lean_object* v_b_2733_, lean_object* v_x_2734_){
_start:
{
lean_object* v___x_2735_; 
v___x_2735_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__2___redArg(v_a_2732_, v_b_2733_, v_x_2734_);
return v___x_2735_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_2736_, lean_object* v_i_2737_, lean_object* v_source_2738_, lean_object* v_target_2739_){
_start:
{
lean_object* v___x_2740_; 
v___x_2740_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__1_spec__2___redArg(v_i_2737_, v_source_2738_, v_target_2739_);
return v___x_2740_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_2741_, lean_object* v_x_2742_, lean_object* v_x_2743_){
_start:
{
lean_object* v___x_2744_; 
v___x_2744_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0_spec__1_spec__2_spec__3___redArg(v_x_2742_, v_x_2743_);
return v___x_2744_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_resetVarAssignment___redArg___lam__0(lean_object* v_var_2745_, lean_object* v_x_2746_){
_start:
{
lean_object* v___x_2747_; lean_object* v___x_2748_; 
v___x_2747_ = lean_box(0);
v___x_2748_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0___redArg(v_x_2746_, v_var_2745_, v___x_2747_);
return v___x_2748_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_UnreachableBranches_resetVarAssignment___redArg(lean_object* v_var_2749_, lean_object* v_a_2750_, lean_object* v_a_2751_){
_start:
{
lean_object* v___f_2753_; 
v___f_2753_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_UnreachableBranches_resetVarAssignment___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2753_, 0, v_var_2749_);
return l_Lean_Compiler_LCNF_UnreachableBranches_modifyAssignment___redArg(v___f_2753_, v_a_2750_, v_a_2751_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_resetVarAssignment___redArg___boxed(lean_object* v_var_2756_, lean_object* v_a_2757_, lean_object* v_a_2758_, lean_object* v_a_2759_){
_start:
{
lean_object* v_res_2760_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_UnreachableBranches_resetVarAssignment___redArg(v_var_2756_, v_a_2757_, v_a_2758_);
v_res_2760_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2760_, 0, _res.v0);
}
lean_dec(v_a_2758_);
lean_dec_ref(v_a_2757_);
return v_res_2760_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_UnreachableBranches_resetVarAssignment(lean_object* v_var_2761_, lean_object* v_a_2762_, lean_object* v_a_2763_, lean_object* v_a_2764_, lean_object* v_a_2765_, lean_object* v_a_2766_, lean_object* v_a_2767_){
_start:
{
return l_Lean_Compiler_LCNF_UnreachableBranches_resetVarAssignment___redArg(v_var_2761_, v_a_2762_, v_a_2763_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_resetVarAssignment___boxed(lean_object* v_var_2771_, lean_object* v_a_2772_, lean_object* v_a_2773_, lean_object* v_a_2774_, lean_object* v_a_2775_, lean_object* v_a_2776_, lean_object* v_a_2777_, lean_object* v_a_2778_){
_start:
{
lean_object* v_res_2779_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_UnreachableBranches_resetVarAssignment(v_var_2771_, v_a_2772_, v_a_2773_, v_a_2774_, v_a_2775_, v_a_2776_, v_a_2777_);
v_res_2779_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2779_, 0, _res.v0);
}
lean_dec(v_a_2777_);
lean_dec_ref(v_a_2776_);
lean_dec(v_a_2775_);
lean_dec_ref(v_a_2774_);
lean_dec(v_a_2773_);
lean_dec_ref(v_a_2772_);
return v_res_2779_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_UnreachableBranches_updateCurrFnSummary___redArg(lean_object* v_v_2780_, lean_object* v_a_2781_, lean_object* v_a_2782_, lean_object* v_a_2783_){
_start:
{
lean_object* v___x_2785_; lean_object* v_env_2786_; lean_object* v_currFnIdx_2787_; lean_object* v___x_2788_; lean_object* v_fst_2790_; lean_object* v_snd_2791_; lean_object* v_assignments_2794_; lean_object* v_funVals_2795_; lean_object* v___x_2796_; lean_object* v___x_2797_; uint8_t v___x_2798_; 
v___x_2785_ = lean_st_ref_get(v_a_2783_);
v_env_2786_ = lean_ctor_get(v___x_2785_, 0);
lean_inc_ref(v_env_2786_);
lean_dec(v___x_2785_);
v_currFnIdx_2787_ = lean_ctor_get(v_a_2781_, 1);
v___x_2788_ = lean_st_ref_take(v_a_2782_);
v_assignments_2794_ = lean_ctor_get(v___x_2788_, 0);
v_funVals_2795_ = lean_ctor_get(v___x_2788_, 1);
v___x_2796_ = lean_box(0);
v___x_2797_ = lean_array_get_size(v_funVals_2795_);
v___x_2798_ = lean_nat_dec_lt(v_currFnIdx_2787_, v___x_2797_);
if (v___x_2798_ == 0)
{
lean_dec_ref(v_env_2786_);
lean_dec(v_v_2780_);
v_fst_2790_ = v___x_2796_;
v_snd_2791_ = v___x_2788_;
goto v___jp_2789_;
}
else
{
lean_object* v___x_2800_; uint8_t v_isShared_2801_; uint8_t v_isSharedCheck_2810_; 
lean_inc_ref(v_funVals_2795_);
lean_inc_ref(v_assignments_2794_);
v_isSharedCheck_2810_ = !lean_is_exclusive(v___x_2788_);
if (v_isSharedCheck_2810_ == 0)
{
lean_object* v_unused_2811_; lean_object* v_unused_2812_; 
v_unused_2811_ = lean_ctor_get(v___x_2788_, 1);
lean_dec(v_unused_2811_);
v_unused_2812_ = lean_ctor_get(v___x_2788_, 0);
lean_dec(v_unused_2812_);
v___x_2800_ = v___x_2788_;
v_isShared_2801_ = v_isSharedCheck_2810_;
goto v_resetjp_2799_;
}
else
{
lean_dec(v___x_2788_);
v___x_2800_ = lean_box(0);
v_isShared_2801_ = v_isSharedCheck_2810_;
goto v_resetjp_2799_;
}
v_resetjp_2799_:
{
lean_object* v_xs_2802_; lean_object* v_v_2803_; lean_object* v_xs_x27_2804_; lean_object* v___x_2805_; lean_object* v___x_2806_; lean_object* v___x_2808_; 
v_xs_2802_ = lean_ensure_exclusive_array(v_funVals_2795_);
v_v_2803_ = lean_array_fget_borrowed(v_xs_2802_, v_currFnIdx_2787_);
v_xs_x27_2804_ = lean_array_fset_exclusive_no_dec(v_xs_2802_, v_currFnIdx_2787_, v___x_2796_);
v___x_2805_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_widening(v_env_2786_, v_v_2780_, v_v_2803_);
lean_dec_ref(v_env_2786_);
v___x_2806_ = lean_array_fset(v_xs_x27_2804_, v_currFnIdx_2787_, v___x_2805_);
if (v_isShared_2801_ == 0)
{
lean_ctor_set(v___x_2800_, 1, v___x_2806_);
v___x_2808_ = v___x_2800_;
goto v_reusejp_2807_;
}
else
{
lean_object* v_reuseFailAlloc_2809_; 
v_reuseFailAlloc_2809_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2809_, 0, v_assignments_2794_);
lean_ctor_set(v_reuseFailAlloc_2809_, 1, v___x_2806_);
v___x_2808_ = v_reuseFailAlloc_2809_;
goto v_reusejp_2807_;
}
v_reusejp_2807_:
{
v_fst_2790_ = v___x_2796_;
v_snd_2791_ = v___x_2808_;
goto v___jp_2789_;
}
}
}
v___jp_2789_:
{
lean_object* v___x_2792_; uint8_t v_tag_2793_; 
v___x_2792_ = lean_st_ref_put(v_a_2782_, v_snd_2791_);
v_tag_2793_ = 0;
struct lean_results_1 _res = {v_fst_2790_, v_tag_2793_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_updateCurrFnSummary___redArg___boxed(lean_object* v_v_2813_, lean_object* v_a_2814_, lean_object* v_a_2815_, lean_object* v_a_2816_, lean_object* v_a_2817_){
_start:
{
lean_object* v_res_2818_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_UnreachableBranches_updateCurrFnSummary___redArg(v_v_2813_, v_a_2814_, v_a_2815_, v_a_2816_);
v_res_2818_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2818_, 0, _res.v0);
}
lean_dec(v_a_2816_);
lean_dec(v_a_2815_);
lean_dec_ref(v_a_2814_);
return v_res_2818_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_UnreachableBranches_updateCurrFnSummary(lean_object* v_v_2819_, lean_object* v_a_2820_, lean_object* v_a_2821_, lean_object* v_a_2822_, lean_object* v_a_2823_, lean_object* v_a_2824_, lean_object* v_a_2825_){
_start:
{
return l_Lean_Compiler_LCNF_UnreachableBranches_updateCurrFnSummary___redArg(v_v_2819_, v_a_2820_, v_a_2821_, v_a_2825_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_updateCurrFnSummary___boxed(lean_object* v_v_2829_, lean_object* v_a_2830_, lean_object* v_a_2831_, lean_object* v_a_2832_, lean_object* v_a_2833_, lean_object* v_a_2834_, lean_object* v_a_2835_, lean_object* v_a_2836_){
_start:
{
lean_object* v_res_2837_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_UnreachableBranches_updateCurrFnSummary(v_v_2829_, v_a_2830_, v_a_2831_, v_a_2832_, v_a_2833_, v_a_2834_, v_a_2835_);
v_res_2837_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2837_, 0, _res.v0);
}
lean_dec(v_a_2835_);
lean_dec_ref(v_a_2834_);
lean_dec(v_a_2833_);
lean_dec_ref(v_a_2832_);
lean_dec(v_a_2831_);
lean_dec_ref(v_a_2830_);
return v_res_2837_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__1___redArg(lean_object* v_a_2838_, uint8_t v_b_2839_, lean_object* v___y_2840_, lean_object* v___y_2841_, lean_object* v___y_2842_){
_start:
{
lean_object* v_array_2844_; lean_object* v_start_2845_; lean_object* v_stop_2846_; lean_object* v___x_2848_; uint8_t v_isShared_2849_; uint8_t v_isSharedCheck_2871_; 
v_array_2844_ = lean_ctor_get(v_a_2838_, 0);
v_start_2845_ = lean_ctor_get(v_a_2838_, 1);
v_stop_2846_ = lean_ctor_get(v_a_2838_, 2);
v_isSharedCheck_2871_ = !lean_is_exclusive(v_a_2838_);
if (v_isSharedCheck_2871_ == 0)
{
v___x_2848_ = v_a_2838_;
v_isShared_2849_ = v_isSharedCheck_2871_;
goto v_resetjp_2847_;
}
else
{
lean_inc(v_stop_2846_);
lean_inc(v_start_2845_);
lean_inc(v_array_2844_);
lean_dec(v_a_2838_);
v___x_2848_ = lean_box(0);
v_isShared_2849_ = v_isSharedCheck_2871_;
goto v_resetjp_2847_;
}
v_resetjp_2847_:
{
uint8_t v___x_2850_; 
v___x_2850_ = lean_nat_dec_lt(v_start_2845_, v_stop_2846_);
if (v___x_2850_ == 0)
{
uint8_t v_tag_2851_; lean_object* v___x_2852_; 
lean_del_object(v___x_2848_);
lean_dec(v_stop_2846_);
lean_dec(v_start_2845_);
lean_dec_ref(v_array_2844_);
v_tag_2851_ = 0;
v___x_2852_ = lean_box(v_b_2839_);
struct lean_results_1 _res = {v___x_2852_, v_tag_2851_};
return _res;
}
else
{
lean_object* v___x_2853_; lean_object* v_fvarId_2854_; lean_object* v___x_2855_; lean_object* v___x_2856_; lean_object* v___x_2858_; 
v___x_2853_ = lean_array_fget_borrowed(v_array_2844_, v_start_2845_);
v_fvarId_2854_ = lean_ctor_get(v___x_2853_, 0);
lean_inc(v_fvarId_2854_);
v___x_2855_ = lean_unsigned_to_nat(1u);
v___x_2856_ = lean_nat_add(v_start_2845_, v___x_2855_);
lean_dec(v_start_2845_);
if (v_isShared_2849_ == 0)
{
lean_ctor_set(v___x_2848_, 1, v___x_2856_);
v___x_2858_ = v___x_2848_;
goto v_reusejp_2857_;
}
else
{
lean_object* v_reuseFailAlloc_2870_; 
v_reuseFailAlloc_2870_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2870_, 0, v_array_2844_);
lean_ctor_set(v_reuseFailAlloc_2870_, 1, v___x_2856_);
lean_ctor_set(v_reuseFailAlloc_2870_, 2, v_stop_2846_);
v___x_2858_ = v_reuseFailAlloc_2870_;
goto v_reusejp_2857_;
}
v_reusejp_2857_:
{
lean_object* v___y_2859_; uint8_t v___y_2860_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_UnreachableBranches_findVarValue___redArg(v_fvarId_2854_, v___y_2840_, v___y_2841_);
v___y_2859_ = _res.v0;
v___y_2860_ = _res.v1;
}
if (v___y_2860_ == 0)
{
lean_object* v___x_2861_; uint8_t v___x_2862_; lean_object* v___x_2863_; lean_object* v___y_2864_; uint8_t v___y_2865_; 
v___x_2861_ = lean_box(0);
v___x_2862_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_beq(v___y_2859_, v___x_2861_);
lean_dec(v___y_2859_);
v___x_2863_ = lean_box(1);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment___redArg(v_fvarId_2854_, v___x_2863_, v___y_2840_, v___y_2841_, v___y_2842_);
v___y_2864_ = _res.v0;
v___y_2865_ = _res.v1;
}
if (v___y_2865_ == 0)
{
lean_dec(v___y_2864_);
v_a_2838_ = v___x_2858_;
v_b_2839_ = v___x_2862_;
goto _start;
}
else
{
uint8_t v_tag_2868_; 
lean_dec_ref(v___x_2858_);
v_tag_2868_ = 1;
struct lean_results_1 _res = {v___y_2864_, v_tag_2868_};
return _res;
}
}
else
{
uint8_t v_tag_2869_; 
lean_dec_ref(v___x_2858_);
lean_dec(v_fvarId_2854_);
v_tag_2869_ = 1;
struct lean_results_1 _res = {v___y_2859_, v_tag_2869_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__1___redArg___boxed(lean_object* v_a_2872_, lean_object* v_b_2873_, lean_object* v___y_2874_, lean_object* v___y_2875_, lean_object* v___y_2876_, lean_object* v___y_2877_){
_start:
{
uint8_t v_b_boxed_2878_; lean_object* v_res_2879_; 
v_b_boxed_2878_ = lean_unbox(v_b_2873_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__1___redArg(v_a_2872_, v_b_boxed_2878_, v___y_2874_, v___y_2875_, v___y_2876_);
v_res_2879_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2879_, 0, _res.v0);
}
lean_dec(v___y_2876_);
lean_dec(v___y_2875_);
lean_dec_ref(v___y_2874_);
return v_res_2879_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__0___redArg___lam__0(lean_object* v_fvarId_2880_, lean_object* v___x_2881_, lean_object* v_x_2882_){
_start:
{
lean_object* v___x_2883_; 
v___x_2883_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0___redArg(v_x_2882_, v_fvarId_2880_, v___x_2881_);
return v___x_2883_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__0___redArg(lean_object* v___x_2884_, lean_object* v_as_2885_, size_t v_sz_2886_, size_t v_i_2887_, lean_object* v_b_2888_, lean_object* v___y_2889_, lean_object* v___y_2890_){
_start:
{
lean_object* v_a_2893_; uint8_t v___x_2898_; 
v___x_2898_ = lean_usize_dec_lt(v_i_2887_, v_sz_2886_);
if (v___x_2898_ == 0)
{
uint8_t v_tag_2899_; 
v_tag_2899_ = 0;
struct lean_results_1 _res = {v_b_2888_, v_tag_2899_};
return _res;
}
else
{
lean_object* v_snd_2900_; lean_object* v_fst_2901_; lean_object* v___x_2903_; uint8_t v_isShared_2904_; uint8_t v_isSharedCheck_2947_; 
v_snd_2900_ = lean_ctor_get(v_b_2888_, 1);
v_fst_2901_ = lean_ctor_get(v_b_2888_, 0);
v_isSharedCheck_2947_ = !lean_is_exclusive(v_b_2888_);
if (v_isSharedCheck_2947_ == 0)
{
v___x_2903_ = v_b_2888_;
v_isShared_2904_ = v_isSharedCheck_2947_;
goto v_resetjp_2902_;
}
else
{
lean_inc(v_snd_2900_);
lean_inc(v_fst_2901_);
lean_dec(v_b_2888_);
v___x_2903_ = lean_box(0);
v_isShared_2904_ = v_isSharedCheck_2947_;
goto v_resetjp_2902_;
}
v_resetjp_2902_:
{
lean_object* v_array_2905_; lean_object* v_start_2906_; lean_object* v_stop_2907_; uint8_t v___x_2908_; 
v_array_2905_ = lean_ctor_get(v_snd_2900_, 0);
v_start_2906_ = lean_ctor_get(v_snd_2900_, 1);
v_stop_2907_ = lean_ctor_get(v_snd_2900_, 2);
v___x_2908_ = lean_nat_dec_lt(v_start_2906_, v_stop_2907_);
if (v___x_2908_ == 0)
{
lean_object* v___x_2910_; 
if (v_isShared_2904_ == 0)
{
v___x_2910_ = v___x_2903_;
goto v_reusejp_2909_;
}
else
{
lean_object* v_reuseFailAlloc_2912_; 
v_reuseFailAlloc_2912_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2912_, 0, v_fst_2901_);
lean_ctor_set(v_reuseFailAlloc_2912_, 1, v_snd_2900_);
v___x_2910_ = v_reuseFailAlloc_2912_;
goto v_reusejp_2909_;
}
v_reusejp_2909_:
{
uint8_t v_tag_2911_; 
v_tag_2911_ = 0;
struct lean_results_1 _res = {v___x_2910_, v_tag_2911_};
return _res;
}
}
else
{
lean_object* v___x_2914_; uint8_t v_isShared_2915_; uint8_t v_isSharedCheck_2943_; 
lean_inc(v_stop_2907_);
lean_inc(v_start_2906_);
lean_inc_ref(v_array_2905_);
v_isSharedCheck_2943_ = !lean_is_exclusive(v_snd_2900_);
if (v_isSharedCheck_2943_ == 0)
{
lean_object* v_unused_2944_; lean_object* v_unused_2945_; lean_object* v_unused_2946_; 
v_unused_2944_ = lean_ctor_get(v_snd_2900_, 2);
lean_dec(v_unused_2944_);
v_unused_2945_ = lean_ctor_get(v_snd_2900_, 1);
lean_dec(v_unused_2945_);
v_unused_2946_ = lean_ctor_get(v_snd_2900_, 0);
lean_dec(v_unused_2946_);
v___x_2914_ = v_snd_2900_;
v_isShared_2915_ = v_isSharedCheck_2943_;
goto v_resetjp_2913_;
}
else
{
lean_dec(v_snd_2900_);
v___x_2914_ = lean_box(0);
v_isShared_2915_ = v_isSharedCheck_2943_;
goto v_resetjp_2913_;
}
v_resetjp_2913_:
{
lean_object* v_a_2916_; lean_object* v_fvarId_2917_; lean_object* v___x_2918_; lean_object* v___x_2919_; lean_object* v___x_2920_; lean_object* v___x_2922_; 
v_a_2916_ = lean_array_uget_borrowed(v_as_2885_, v_i_2887_);
v_fvarId_2917_ = lean_ctor_get(v_a_2916_, 0);
v___x_2918_ = lean_array_fget(v_array_2905_, v_start_2906_);
v___x_2919_ = lean_unsigned_to_nat(1u);
v___x_2920_ = lean_nat_add(v_start_2906_, v___x_2919_);
lean_dec(v_start_2906_);
if (v_isShared_2915_ == 0)
{
lean_ctor_set(v___x_2914_, 1, v___x_2920_);
v___x_2922_ = v___x_2914_;
goto v_reusejp_2921_;
}
else
{
lean_object* v_reuseFailAlloc_2942_; 
v_reuseFailAlloc_2942_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2942_, 0, v_array_2905_);
lean_ctor_set(v_reuseFailAlloc_2942_, 1, v___x_2920_);
lean_ctor_set(v_reuseFailAlloc_2942_, 2, v_stop_2907_);
v___x_2922_ = v_reuseFailAlloc_2942_;
goto v_reusejp_2921_;
}
v_reusejp_2921_:
{
lean_object* v___y_2923_; uint8_t v___y_2924_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_UnreachableBranches_findVarValue___redArg(v_fvarId_2917_, v___y_2889_, v___y_2890_);
v___y_2923_ = _res.v0;
v___y_2924_ = _res.v1;
}
if (v___y_2924_ == 0)
{
lean_object* v___y_2925_; uint8_t v___y_2926_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_UnreachableBranches_findArgValue___redArg(v___x_2918_, v___y_2889_, v___y_2890_);
v___y_2925_ = _res.v0;
v___y_2926_ = _res.v1;
}
lean_dec(v___x_2918_);
if (v___y_2926_ == 0)
{
lean_object* v___x_2927_; uint8_t v___x_2928_; 
lean_inc(v___y_2923_);
v___x_2927_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_widening(v___x_2884_, v___y_2923_, v___y_2925_);
v___x_2928_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_beq(v___x_2927_, v___y_2923_);
lean_dec(v___y_2923_);
if (v___x_2928_ == 0)
{
lean_object* v___f_2929_; lean_object* v___y_2930_; uint8_t v___y_2931_; 
lean_dec(v_fst_2901_);
lean_inc(v_fvarId_2917_);
v___f_2929_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__0___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2929_, 0, v_fvarId_2917_);
lean_closure_set(v___f_2929_, 1, v___x_2927_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_UnreachableBranches_modifyAssignment___redArg(v___f_2929_, v___y_2889_, v___y_2890_);
v___y_2930_ = _res.v0;
v___y_2931_ = _res.v1;
}
if (v___y_2931_ == 0)
{
lean_object* v___x_2932_; lean_object* v___x_2934_; 
lean_dec(v___y_2930_);
v___x_2932_ = lean_box(v___x_2908_);
if (v_isShared_2904_ == 0)
{
lean_ctor_set(v___x_2903_, 1, v___x_2922_);
lean_ctor_set(v___x_2903_, 0, v___x_2932_);
v___x_2934_ = v___x_2903_;
goto v_reusejp_2933_;
}
else
{
lean_object* v_reuseFailAlloc_2935_; 
v_reuseFailAlloc_2935_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2935_, 0, v___x_2932_);
lean_ctor_set(v_reuseFailAlloc_2935_, 1, v___x_2922_);
v___x_2934_ = v_reuseFailAlloc_2935_;
goto v_reusejp_2933_;
}
v_reusejp_2933_:
{
v_a_2893_ = v___x_2934_;
goto v___jp_2892_;
}
}
else
{
uint8_t v_tag_2936_; 
lean_dec_ref(v___x_2922_);
lean_del_object(v___x_2903_);
v_tag_2936_ = 1;
struct lean_results_1 _res = {v___y_2930_, v_tag_2936_};
return _res;
}
}
else
{
lean_object* v___x_2938_; 
lean_dec(v___x_2927_);
if (v_isShared_2904_ == 0)
{
lean_ctor_set(v___x_2903_, 1, v___x_2922_);
v___x_2938_ = v___x_2903_;
goto v_reusejp_2937_;
}
else
{
lean_object* v_reuseFailAlloc_2939_; 
v_reuseFailAlloc_2939_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2939_, 0, v_fst_2901_);
lean_ctor_set(v_reuseFailAlloc_2939_, 1, v___x_2922_);
v___x_2938_ = v_reuseFailAlloc_2939_;
goto v_reusejp_2937_;
}
v_reusejp_2937_:
{
v_a_2893_ = v___x_2938_;
goto v___jp_2892_;
}
}
}
else
{
uint8_t v_tag_2940_; 
lean_dec(v___y_2923_);
lean_dec_ref(v___x_2922_);
lean_del_object(v___x_2903_);
lean_dec(v_fst_2901_);
v_tag_2940_ = 1;
struct lean_results_1 _res = {v___y_2925_, v_tag_2940_};
return _res;
}
}
else
{
uint8_t v_tag_2941_; 
lean_dec_ref(v___x_2922_);
lean_dec(v___x_2918_);
lean_del_object(v___x_2903_);
lean_dec(v_fst_2901_);
v_tag_2941_ = 1;
struct lean_results_1 _res = {v___y_2923_, v_tag_2941_};
return _res;
}
}
}
}
}
}
v___jp_2892_:
{
size_t v___x_2894_; size_t v___x_2895_; 
v___x_2894_ = ((size_t)1ULL);
v___x_2895_ = lean_usize_add(v_i_2887_, v___x_2894_);
v_i_2887_ = v___x_2895_;
v_b_2888_ = v_a_2893_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__0___redArg___boxed(lean_object* v___x_2948_, lean_object* v_as_2949_, lean_object* v_sz_2950_, lean_object* v_i_2951_, lean_object* v_b_2952_, lean_object* v___y_2953_, lean_object* v___y_2954_, lean_object* v___y_2955_){
_start:
{
size_t v_sz_boxed_2956_; size_t v_i_boxed_2957_; lean_object* v_res_2958_; 
v_sz_boxed_2956_ = lean_unbox_usize(v_sz_2950_);
lean_dec(v_sz_2950_);
v_i_boxed_2957_ = lean_unbox_usize(v_i_2951_);
lean_dec(v_i_2951_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__0___redArg(v___x_2948_, v_as_2949_, v_sz_boxed_2956_, v_i_boxed_2957_, v_b_2952_, v___y_2953_, v___y_2954_);
v_res_2958_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2958_, 0, _res.v0);
}
lean_dec(v___y_2954_);
lean_dec_ref(v___y_2953_);
lean_dec_ref(v_as_2949_);
lean_dec_ref(v___x_2948_);
return v_res_2958_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment(lean_object* v_params_2959_, lean_object* v_args_2960_, lean_object* v_a_2961_, lean_object* v_a_2962_, lean_object* v_a_2963_, lean_object* v_a_2964_, lean_object* v_a_2965_, lean_object* v_a_2966_){
_start:
{
uint8_t v_ret_2968_; lean_object* v___x_2969_; lean_object* v_env_2970_; lean_object* v___x_2971_; lean_object* v___x_2972_; lean_object* v___x_2973_; lean_object* v___x_2974_; lean_object* v___x_2975_; size_t v_sz_2976_; size_t v___x_2977_; lean_object* v___y_2978_; uint8_t v___y_2979_; 
v_ret_2968_ = 0;
v___x_2969_ = lean_st_ref_get(v_a_2966_);
v_env_2970_ = lean_ctor_get(v___x_2969_, 0);
lean_inc_ref(v_env_2970_);
lean_dec(v___x_2969_);
v___x_2971_ = lean_unsigned_to_nat(0u);
v___x_2972_ = lean_array_get_size(v_args_2960_);
v___x_2973_ = l_Array_toSubarray___redArg(v_args_2960_, v___x_2971_, v___x_2972_);
v___x_2974_ = lean_box(v_ret_2968_);
v___x_2975_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2975_, 0, v___x_2974_);
lean_ctor_set(v___x_2975_, 1, v___x_2973_);
v_sz_2976_ = lean_array_size(v_params_2959_);
v___x_2977_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__0___redArg(v_env_2970_, v_params_2959_, v_sz_2976_, v___x_2977_, v___x_2975_, v_a_2961_, v_a_2962_);
v___y_2978_ = _res.v0;
v___y_2979_ = _res.v1;
}
lean_dec_ref(v_env_2970_);
if (v___y_2979_ == 0)
{
lean_object* v_fst_2980_; lean_object* v_lower_2982_; lean_object* v_upper_2983_; lean_object* v___x_2988_; uint8_t v___x_2989_; 
v_fst_2980_ = lean_ctor_get(v___y_2978_, 0);
lean_inc(v_fst_2980_);
lean_dec(v___y_2978_);
v___x_2988_ = lean_array_get_size(v_params_2959_);
v___x_2989_ = lean_nat_dec_eq(v___x_2988_, v___x_2972_);
if (v___x_2989_ == 0)
{
uint8_t v___x_2990_; 
v___x_2990_ = lean_nat_dec_le(v___x_2972_, v___x_2971_);
if (v___x_2990_ == 0)
{
v_lower_2982_ = v___x_2972_;
v_upper_2983_ = v___x_2988_;
goto v___jp_2981_;
}
else
{
v_lower_2982_ = v___x_2971_;
v_upper_2983_ = v___x_2988_;
goto v___jp_2981_;
}
}
else
{
uint8_t v_tag_2991_; 
lean_dec_ref(v_params_2959_);
v_tag_2991_ = 0;
struct lean_results_1 _res = {v_fst_2980_, v_tag_2991_};
return _res;
}
v___jp_2981_:
{
lean_object* v___x_2984_; uint8_t v___x_2985_; 
v___x_2984_ = l_Array_toSubarray___redArg(v_params_2959_, v_lower_2982_, v_upper_2983_);
v___x_2985_ = lean_unbox(v_fst_2980_);
lean_dec(v_fst_2980_);
return l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__1___redArg(v___x_2984_, v___x_2985_, v_a_2961_, v_a_2962_, v_a_2966_);
}
}
else
{
uint8_t v_tag_2992_; 
lean_dec_ref(v_params_2959_);
v_tag_2992_ = 1;
struct lean_results_1 _res = {v___y_2978_, v_tag_2992_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment___boxed(lean_object* v_params_2993_, lean_object* v_args_2994_, lean_object* v_a_2995_, lean_object* v_a_2996_, lean_object* v_a_2997_, lean_object* v_a_2998_, lean_object* v_a_2999_, lean_object* v_a_3000_, lean_object* v_a_3001_){
_start:
{
lean_object* v_res_3002_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment(v_params_2993_, v_args_2994_, v_a_2995_, v_a_2996_, v_a_2997_, v_a_2998_, v_a_2999_, v_a_3000_);
v_res_3002_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3002_, 0, _res.v0);
}
lean_dec(v_a_3000_);
lean_dec_ref(v_a_2999_);
lean_dec(v_a_2998_);
lean_dec_ref(v_a_2997_);
lean_dec(v_a_2996_);
lean_dec_ref(v_a_2995_);
return v_res_3002_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__0(lean_object* v___x_3003_, lean_object* v_as_3004_, size_t v_sz_3005_, size_t v_i_3006_, lean_object* v_b_3007_, lean_object* v___y_3008_, lean_object* v___y_3009_, lean_object* v___y_3010_, lean_object* v___y_3011_, lean_object* v___y_3012_, lean_object* v___y_3013_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__0___redArg(v___x_3003_, v_as_3004_, v_sz_3005_, v_i_3006_, v_b_3007_, v___y_3008_, v___y_3009_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__0___boxed(lean_object* v___x_3017_, lean_object* v_as_3018_, lean_object* v_sz_3019_, lean_object* v_i_3020_, lean_object* v_b_3021_, lean_object* v___y_3022_, lean_object* v___y_3023_, lean_object* v___y_3024_, lean_object* v___y_3025_, lean_object* v___y_3026_, lean_object* v___y_3027_, lean_object* v___y_3028_){
_start:
{
size_t v_sz_boxed_3029_; size_t v_i_boxed_3030_; lean_object* v_res_3031_; 
v_sz_boxed_3029_ = lean_unbox_usize(v_sz_3019_);
lean_dec(v_sz_3019_);
v_i_boxed_3030_ = lean_unbox_usize(v_i_3020_);
lean_dec(v_i_3020_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__0(v___x_3017_, v_as_3018_, v_sz_boxed_3029_, v_i_boxed_3030_, v_b_3021_, v___y_3022_, v___y_3023_, v___y_3024_, v___y_3025_, v___y_3026_, v___y_3027_);
v_res_3031_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3031_, 0, _res.v0);
}
lean_dec(v___y_3027_);
lean_dec_ref(v___y_3026_);
lean_dec(v___y_3025_);
lean_dec_ref(v___y_3024_);
lean_dec(v___y_3023_);
lean_dec_ref(v___y_3022_);
lean_dec_ref(v_as_3018_);
lean_dec_ref(v___x_3017_);
return v_res_3031_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__1(lean_object* v_inst_3032_, lean_object* v_R_3033_, lean_object* v_a_3034_, uint8_t v_b_3035_, lean_object* v_c_3036_, lean_object* v___y_3037_, lean_object* v___y_3038_, lean_object* v___y_3039_, lean_object* v___y_3040_, lean_object* v___y_3041_, lean_object* v___y_3042_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__1___redArg(v_a_3034_, v_b_3035_, v___y_3037_, v___y_3038_, v___y_3042_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__1___boxed(lean_object* v_inst_3046_, lean_object* v_R_3047_, lean_object* v_a_3048_, lean_object* v_b_3049_, lean_object* v_c_3050_, lean_object* v___y_3051_, lean_object* v___y_3052_, lean_object* v___y_3053_, lean_object* v___y_3054_, lean_object* v___y_3055_, lean_object* v___y_3056_, lean_object* v___y_3057_){
_start:
{
uint8_t v_b_boxed_3058_; lean_object* v_res_3059_; 
v_b_boxed_3058_ = lean_unbox(v_b_3049_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__1(v_inst_3046_, v_R_3047_, v_a_3048_, v_b_boxed_3058_, v_c_3050_, v___y_3051_, v___y_3052_, v___y_3053_, v___y_3054_, v___y_3055_, v___y_3056_);
v_res_3059_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3059_, 0, _res.v0);
}
lean_dec(v___y_3056_);
lean_dec_ref(v___y_3055_);
lean_dec(v___y_3054_);
lean_dec_ref(v___y_3053_);
lean_dec(v___y_3052_);
lean_dec_ref(v___y_3051_);
return v_res_3059_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsTop_spec__0___redArg(lean_object* v_as_3060_, size_t v_sz_3061_, size_t v_i_3062_, uint8_t v_b_3063_, lean_object* v___y_3064_, lean_object* v___y_3065_){
_start:
{
uint8_t v_a_3068_; uint8_t v___x_3073_; 
v___x_3073_ = lean_usize_dec_lt(v_i_3062_, v_sz_3061_);
if (v___x_3073_ == 0)
{
uint8_t v_tag_3074_; lean_object* v___x_3075_; 
v_tag_3074_ = 0;
v___x_3075_ = lean_box(v_b_3063_);
struct lean_results_1 _res = {v___x_3075_, v_tag_3074_};
return _res;
}
else
{
lean_object* v_a_3076_; lean_object* v_fvarId_3077_; lean_object* v___y_3078_; uint8_t v___y_3079_; 
v_a_3076_ = lean_array_uget_borrowed(v_as_3060_, v_i_3062_);
v_fvarId_3077_ = lean_ctor_get(v_a_3076_, 0);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_UnreachableBranches_findVarValue___redArg(v_fvarId_3077_, v___y_3064_, v___y_3065_);
v___y_3078_ = _res.v0;
v___y_3079_ = _res.v1;
}
if (v___y_3079_ == 0)
{
lean_object* v___x_3080_; uint8_t v___x_3081_; 
v___x_3080_ = lean_box(1);
v___x_3081_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_beq(v___x_3080_, v___y_3078_);
lean_dec(v___y_3078_);
if (v___x_3081_ == 0)
{
lean_object* v___f_3082_; lean_object* v___y_3083_; uint8_t v___y_3084_; 
lean_inc(v_fvarId_3077_);
v___f_3082_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment_spec__0___redArg___lam__0), 3, 2);
lean_closure_set(v___f_3082_, 0, v_fvarId_3077_);
lean_closure_set(v___f_3082_, 1, v___x_3080_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_UnreachableBranches_modifyAssignment___redArg(v___f_3082_, v___y_3064_, v___y_3065_);
v___y_3083_ = _res.v0;
v___y_3084_ = _res.v1;
}
if (v___y_3084_ == 0)
{
lean_dec(v___y_3083_);
v_a_3068_ = v___x_3073_;
goto v___jp_3067_;
}
else
{
uint8_t v_tag_3085_; 
v_tag_3085_ = 1;
struct lean_results_1 _res = {v___y_3083_, v_tag_3085_};
return _res;
}
}
else
{
v_a_3068_ = v_b_3063_;
goto v___jp_3067_;
}
}
else
{
uint8_t v_tag_3086_; 
v_tag_3086_ = 1;
struct lean_results_1 _res = {v___y_3078_, v_tag_3086_};
return _res;
}
}
v___jp_3067_:
{
size_t v___x_3069_; size_t v___x_3070_; 
v___x_3069_ = ((size_t)1ULL);
v___x_3070_ = lean_usize_add(v_i_3062_, v___x_3069_);
v_i_3062_ = v___x_3070_;
v_b_3063_ = v_a_3068_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsTop_spec__0___redArg___boxed(lean_object* v_as_3087_, lean_object* v_sz_3088_, lean_object* v_i_3089_, lean_object* v_b_3090_, lean_object* v___y_3091_, lean_object* v___y_3092_, lean_object* v___y_3093_){
_start:
{
size_t v_sz_boxed_3094_; size_t v_i_boxed_3095_; uint8_t v_b_boxed_3096_; lean_object* v_res_3097_; 
v_sz_boxed_3094_ = lean_unbox_usize(v_sz_3088_);
lean_dec(v_sz_3088_);
v_i_boxed_3095_ = lean_unbox_usize(v_i_3089_);
lean_dec(v_i_3089_);
v_b_boxed_3096_ = lean_unbox(v_b_3090_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsTop_spec__0___redArg(v_as_3087_, v_sz_boxed_3094_, v_i_boxed_3095_, v_b_boxed_3096_, v___y_3091_, v___y_3092_);
v_res_3097_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3097_, 0, _res.v0);
}
lean_dec(v___y_3092_);
lean_dec_ref(v___y_3091_);
lean_dec_ref(v_as_3087_);
return v_res_3097_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsTop(lean_object* v_params_3098_, lean_object* v_a_3099_, lean_object* v_a_3100_, lean_object* v_a_3101_, lean_object* v_a_3102_, lean_object* v_a_3103_, lean_object* v_a_3104_){
_start:
{
uint8_t v_ret_3106_; size_t v_sz_3107_; size_t v___x_3108_; 
v_ret_3106_ = 0;
v_sz_3107_ = lean_array_size(v_params_3098_);
v___x_3108_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsTop_spec__0___redArg(v_params_3098_, v_sz_3107_, v___x_3108_, v_ret_3106_, v_a_3099_, v_a_3100_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsTop___boxed(lean_object* v_params_3111_, lean_object* v_a_3112_, lean_object* v_a_3113_, lean_object* v_a_3114_, lean_object* v_a_3115_, lean_object* v_a_3116_, lean_object* v_a_3117_, lean_object* v_a_3118_){
_start:
{
lean_object* v_res_3119_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsTop(v_params_3111_, v_a_3112_, v_a_3113_, v_a_3114_, v_a_3115_, v_a_3116_, v_a_3117_);
v_res_3119_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3119_, 0, _res.v0);
}
lean_dec(v_a_3117_);
lean_dec_ref(v_a_3116_);
lean_dec(v_a_3115_);
lean_dec_ref(v_a_3114_);
lean_dec(v_a_3113_);
lean_dec_ref(v_a_3112_);
lean_dec_ref(v_params_3111_);
return v_res_3119_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsTop_spec__0(lean_object* v_as_3120_, size_t v_sz_3121_, size_t v_i_3122_, uint8_t v_b_3123_, lean_object* v___y_3124_, lean_object* v___y_3125_, lean_object* v___y_3126_, lean_object* v___y_3127_, lean_object* v___y_3128_, lean_object* v___y_3129_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsTop_spec__0___redArg(v_as_3120_, v_sz_3121_, v_i_3122_, v_b_3123_, v___y_3124_, v___y_3125_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsTop_spec__0___boxed(lean_object* v_as_3133_, lean_object* v_sz_3134_, lean_object* v_i_3135_, lean_object* v_b_3136_, lean_object* v___y_3137_, lean_object* v___y_3138_, lean_object* v___y_3139_, lean_object* v___y_3140_, lean_object* v___y_3141_, lean_object* v___y_3142_, lean_object* v___y_3143_){
_start:
{
size_t v_sz_boxed_3144_; size_t v_i_boxed_3145_; uint8_t v_b_boxed_3146_; lean_object* v_res_3147_; 
v_sz_boxed_3144_ = lean_unbox_usize(v_sz_3134_);
lean_dec(v_sz_3134_);
v_i_boxed_3145_ = lean_unbox_usize(v_i_3135_);
lean_dec(v_i_3135_);
v_b_boxed_3146_ = lean_unbox(v_b_3136_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsTop_spec__0(v_as_3133_, v_sz_boxed_3144_, v_i_boxed_3145_, v_b_boxed_3146_, v___y_3137_, v___y_3138_, v___y_3139_, v___y_3140_, v___y_3141_, v___y_3142_);
v_res_3147_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3147_, 0, _res.v0);
}
lean_dec(v___y_3142_);
lean_dec_ref(v___y_3141_);
lean_dec(v___y_3140_);
lean_dec_ref(v___y_3139_);
lean_dec(v___y_3138_);
lean_dec_ref(v___y_3137_);
lean_dec_ref(v_as_3133_);
return v_res_3147_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams_spec__0___redArg(lean_object* v_as_3148_, size_t v_i_3149_, size_t v_stop_3150_, lean_object* v_b_3151_, lean_object* v___y_3152_, lean_object* v___y_3153_){
_start:
{
uint8_t v___x_3155_; 
v___x_3155_ = lean_usize_dec_eq(v_i_3149_, v_stop_3150_);
if (v___x_3155_ == 0)
{
lean_object* v___x_3156_; lean_object* v_fvarId_3157_; lean_object* v___y_3158_; uint8_t v___y_3159_; 
v___x_3156_ = lean_array_uget_borrowed(v_as_3148_, v_i_3149_);
v_fvarId_3157_ = lean_ctor_get(v___x_3156_, 0);
lean_inc(v_fvarId_3157_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_UnreachableBranches_resetVarAssignment___redArg(v_fvarId_3157_, v___y_3152_, v___y_3153_);
v___y_3158_ = _res.v0;
v___y_3159_ = _res.v1;
}
if (v___y_3159_ == 0)
{
size_t v___x_3160_; size_t v___x_3161_; 
v___x_3160_ = ((size_t)1ULL);
v___x_3161_ = lean_usize_add(v_i_3149_, v___x_3160_);
v_i_3149_ = v___x_3161_;
v_b_3151_ = v___y_3158_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_3158_, v___y_3159_};
return _res;
}
}
else
{
uint8_t v_tag_3164_; 
v_tag_3164_ = 0;
struct lean_results_1 _res = {v_b_3151_, v_tag_3164_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams_spec__0___redArg___boxed(lean_object* v_as_3165_, lean_object* v_i_3166_, lean_object* v_stop_3167_, lean_object* v_b_3168_, lean_object* v___y_3169_, lean_object* v___y_3170_, lean_object* v___y_3171_){
_start:
{
size_t v_i_boxed_3172_; size_t v_stop_boxed_3173_; lean_object* v_res_3174_; 
v_i_boxed_3172_ = lean_unbox_usize(v_i_3166_);
lean_dec(v_i_3166_);
v_stop_boxed_3173_ = lean_unbox_usize(v_stop_3167_);
lean_dec(v_stop_3167_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams_spec__0___redArg(v_as_3165_, v_i_boxed_3172_, v_stop_boxed_3173_, v_b_3168_, v___y_3169_, v___y_3170_);
v_res_3174_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3174_, 0, _res.v0);
}
lean_dec(v___y_3170_);
lean_dec_ref(v___y_3169_);
lean_dec_ref(v_as_3165_);
return v_res_3174_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams(lean_object* v_x_3175_, lean_object* v_a_3176_, lean_object* v_a_3177_, lean_object* v_a_3178_, lean_object* v_a_3179_, lean_object* v_a_3180_, lean_object* v_a_3181_){
_start:
{
lean_object* v_decl_3184_; lean_object* v_k_3185_; lean_object* v___y_3186_; lean_object* v___y_3187_; lean_object* v___y_3188_; lean_object* v___y_3189_; lean_object* v___y_3190_; lean_object* v___y_3191_; 
switch(lean_ptr_tag(v_x_3175_))
{
case 0:
{
lean_object* v_k_3205_; 
v_k_3205_ = lean_ctor_get(v_x_3175_, 1);
v_x_3175_ = v_k_3205_;
goto _start;
}
case 1:
{
lean_object* v_decl_3208_; lean_object* v_k_3209_; 
v_decl_3208_ = lean_ctor_get(v_x_3175_, 0);
v_k_3209_ = lean_ctor_get(v_x_3175_, 1);
v_decl_3184_ = v_decl_3208_;
v_k_3185_ = v_k_3209_;
v___y_3186_ = v_a_3176_;
v___y_3187_ = v_a_3177_;
v___y_3188_ = v_a_3178_;
v___y_3189_ = v_a_3179_;
v___y_3190_ = v_a_3180_;
v___y_3191_ = v_a_3181_;
goto v___jp_3183_;
}
case 2:
{
lean_object* v_decl_3210_; lean_object* v_k_3211_; 
v_decl_3210_ = lean_ctor_get(v_x_3175_, 0);
v_k_3211_ = lean_ctor_get(v_x_3175_, 1);
v_decl_3184_ = v_decl_3210_;
v_k_3185_ = v_k_3211_;
v___y_3186_ = v_a_3176_;
v___y_3187_ = v_a_3177_;
v___y_3188_ = v_a_3178_;
v___y_3189_ = v_a_3179_;
v___y_3190_ = v_a_3180_;
v___y_3191_ = v_a_3181_;
goto v___jp_3183_;
}
case 4:
{
lean_object* v_cases_3212_; lean_object* v_alts_3213_; lean_object* v___x_3214_; lean_object* v___x_3215_; lean_object* v___x_3216_; uint8_t v___x_3217_; 
v_cases_3212_ = lean_ctor_get(v_x_3175_, 0);
v_alts_3213_ = lean_ctor_get(v_cases_3212_, 3);
v___x_3214_ = lean_unsigned_to_nat(0u);
v___x_3215_ = lean_array_get_size(v_alts_3213_);
v___x_3216_ = lean_box(0);
v___x_3217_ = lean_nat_dec_lt(v___x_3214_, v___x_3215_);
if (v___x_3217_ == 0)
{
uint8_t v_tag_3218_; 
v_tag_3218_ = 0;
struct lean_results_1 _res = {v___x_3216_, v_tag_3218_};
return _res;
}
else
{
size_t v___x_3219_; size_t v___x_3220_; 
v___x_3219_ = ((size_t)0ULL);
v___x_3220_ = lean_usize_of_nat(v___x_3215_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams_spec__1(v_alts_3213_, v___x_3219_, v___x_3220_, v___x_3216_, v_a_3176_, v_a_3177_, v_a_3178_, v_a_3179_, v_a_3180_, v_a_3181_);
}
}
default: 
{
lean_object* v___x_3223_; uint8_t v_tag_3224_; 
v___x_3223_ = lean_box(0);
v_tag_3224_ = 0;
struct lean_results_1 _res = {v___x_3223_, v_tag_3224_};
return _res;
}
}
v___jp_3183_:
{
lean_object* v_params_3192_; lean_object* v___x_3193_; lean_object* v___x_3194_; uint8_t v___x_3195_; 
v_params_3192_ = lean_ctor_get(v_decl_3184_, 2);
v___x_3193_ = lean_unsigned_to_nat(0u);
v___x_3194_ = lean_array_get_size(v_params_3192_);
v___x_3195_ = lean_nat_dec_lt(v___x_3193_, v___x_3194_);
if (v___x_3195_ == 0)
{
v_x_3175_ = v_k_3185_;
v_a_3176_ = v___y_3186_;
v_a_3177_ = v___y_3187_;
v_a_3178_ = v___y_3188_;
v_a_3179_ = v___y_3189_;
v_a_3180_ = v___y_3190_;
v_a_3181_ = v___y_3191_;
goto _start;
}
else
{
lean_object* v___x_3198_; size_t v___x_3199_; size_t v___x_3200_; lean_object* v___y_3201_; uint8_t v___y_3202_; 
v___x_3198_ = lean_box(0);
v___x_3199_ = ((size_t)0ULL);
v___x_3200_ = lean_usize_of_nat(v___x_3194_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams_spec__0___redArg(v_params_3192_, v___x_3199_, v___x_3200_, v___x_3198_, v___y_3186_, v___y_3187_);
v___y_3201_ = _res.v0;
v___y_3202_ = _res.v1;
}
if (v___y_3202_ == 0)
{
lean_dec(v___y_3201_);
v_x_3175_ = v_k_3185_;
v_a_3176_ = v___y_3186_;
v_a_3177_ = v___y_3187_;
v_a_3178_ = v___y_3188_;
v_a_3179_ = v___y_3189_;
v_a_3180_ = v___y_3190_;
v_a_3181_ = v___y_3191_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_3201_, v___y_3202_};
return _res;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams_spec__1(lean_object* v_as_3225_, size_t v_i_3226_, size_t v_stop_3227_, lean_object* v_b_3228_, lean_object* v___y_3229_, lean_object* v___y_3230_, lean_object* v___y_3231_, lean_object* v___y_3232_, lean_object* v___y_3233_, lean_object* v___y_3234_){
_start:
{
lean_object* v___y_3237_; uint8_t v___x_3244_; 
v___x_3244_ = lean_usize_dec_eq(v_i_3226_, v_stop_3227_);
if (v___x_3244_ == 0)
{
lean_object* v___x_3245_; 
v___x_3245_ = lean_array_uget_borrowed(v_as_3225_, v_i_3226_);
switch(lean_obj_tag(v___x_3245_))
{
case 0:
{
lean_object* v_code_3246_; 
v_code_3246_ = lean_ctor_get(v___x_3245_, 2);
v___y_3237_ = v_code_3246_;
goto v___jp_3236_;
}
case 1:
{
lean_object* v_code_3247_; 
v_code_3247_ = lean_ctor_get(v___x_3245_, 1);
v___y_3237_ = v_code_3247_;
goto v___jp_3236_;
}
case 2:
{
lean_object* v_code_3248_; 
v_code_3248_ = lean_ctor_get(v___x_3245_, 0);
v___y_3237_ = v_code_3248_;
goto v___jp_3236_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v_tag_3249_; 
v_tag_3249_ = 0;
struct lean_results_1 _res = {v_b_3228_, v_tag_3249_};
return _res;
}
v___jp_3236_:
{
lean_object* v___y_3238_; uint8_t v___y_3239_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams(v___y_3237_, v___y_3229_, v___y_3230_, v___y_3231_, v___y_3232_, v___y_3233_, v___y_3234_);
v___y_3238_ = _res.v0;
v___y_3239_ = _res.v1;
}
if (v___y_3239_ == 0)
{
size_t v___x_3240_; size_t v___x_3241_; 
v___x_3240_ = ((size_t)1ULL);
v___x_3241_ = lean_usize_add(v_i_3226_, v___x_3240_);
v_i_3226_ = v___x_3241_;
v_b_3228_ = v___y_3238_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_3238_, v___y_3239_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams_spec__1___boxed(lean_object* v_as_3250_, lean_object* v_i_3251_, lean_object* v_stop_3252_, lean_object* v_b_3253_, lean_object* v___y_3254_, lean_object* v___y_3255_, lean_object* v___y_3256_, lean_object* v___y_3257_, lean_object* v___y_3258_, lean_object* v___y_3259_, lean_object* v___y_3260_){
_start:
{
size_t v_i_boxed_3261_; size_t v_stop_boxed_3262_; lean_object* v_res_3263_; 
v_i_boxed_3261_ = lean_unbox_usize(v_i_3251_);
lean_dec(v_i_3251_);
v_stop_boxed_3262_ = lean_unbox_usize(v_stop_3252_);
lean_dec(v_stop_3252_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams_spec__1(v_as_3250_, v_i_boxed_3261_, v_stop_boxed_3262_, v_b_3253_, v___y_3254_, v___y_3255_, v___y_3256_, v___y_3257_, v___y_3258_, v___y_3259_);
v_res_3263_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3263_, 0, _res.v0);
}
lean_dec(v___y_3259_);
lean_dec_ref(v___y_3258_);
lean_dec(v___y_3257_);
lean_dec_ref(v___y_3256_);
lean_dec(v___y_3255_);
lean_dec_ref(v___y_3254_);
lean_dec_ref(v_as_3250_);
return v_res_3263_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams___boxed(lean_object* v_x_3264_, lean_object* v_a_3265_, lean_object* v_a_3266_, lean_object* v_a_3267_, lean_object* v_a_3268_, lean_object* v_a_3269_, lean_object* v_a_3270_, lean_object* v_a_3271_){
_start:
{
lean_object* v_res_3272_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams(v_x_3264_, v_a_3265_, v_a_3266_, v_a_3267_, v_a_3268_, v_a_3269_, v_a_3270_);
v_res_3272_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3272_, 0, _res.v0);
}
lean_dec(v_a_3270_);
lean_dec_ref(v_a_3269_);
lean_dec(v_a_3268_);
lean_dec_ref(v_a_3267_);
lean_dec(v_a_3266_);
lean_dec_ref(v_a_3265_);
lean_dec_ref(v_x_3264_);
return v_res_3272_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams_spec__0(lean_object* v_as_3273_, size_t v_i_3274_, size_t v_stop_3275_, lean_object* v_b_3276_, lean_object* v___y_3277_, lean_object* v___y_3278_, lean_object* v___y_3279_, lean_object* v___y_3280_, lean_object* v___y_3281_, lean_object* v___y_3282_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams_spec__0___redArg(v_as_3273_, v_i_3274_, v_stop_3275_, v_b_3276_, v___y_3277_, v___y_3278_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams_spec__0___boxed(lean_object* v_as_3286_, lean_object* v_i_3287_, lean_object* v_stop_3288_, lean_object* v_b_3289_, lean_object* v___y_3290_, lean_object* v___y_3291_, lean_object* v___y_3292_, lean_object* v___y_3293_, lean_object* v___y_3294_, lean_object* v___y_3295_, lean_object* v___y_3296_){
_start:
{
size_t v_i_boxed_3297_; size_t v_stop_boxed_3298_; lean_object* v_res_3299_; 
v_i_boxed_3297_ = lean_unbox_usize(v_i_3287_);
lean_dec(v_i_3287_);
v_stop_boxed_3298_ = lean_unbox_usize(v_stop_3288_);
lean_dec(v_stop_3288_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams_spec__0(v_as_3286_, v_i_boxed_3297_, v_stop_boxed_3298_, v_b_3289_, v___y_3290_, v___y_3291_, v___y_3292_, v___y_3293_, v___y_3294_, v___y_3295_);
v_res_3299_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3299_, 0, _res.v0);
}
lean_dec(v___y_3295_);
lean_dec_ref(v___y_3294_);
lean_dec(v___y_3293_);
lean_dec_ref(v___y_3292_);
lean_dec(v___y_3291_);
lean_dec_ref(v___y_3290_);
lean_dec_ref(v_as_3286_);
return v_res_3299_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__0___redArg(lean_object* v_a_3300_, lean_object* v_b_3301_){
_start:
{
lean_object* v_array_3302_; lean_object* v_start_3303_; lean_object* v_stop_3304_; lean_object* v___x_3306_; uint8_t v_isShared_3307_; uint8_t v_isSharedCheck_3317_; 
v_array_3302_ = lean_ctor_get(v_a_3300_, 0);
v_start_3303_ = lean_ctor_get(v_a_3300_, 1);
v_stop_3304_ = lean_ctor_get(v_a_3300_, 2);
v_isSharedCheck_3317_ = !lean_is_exclusive(v_a_3300_);
if (v_isSharedCheck_3317_ == 0)
{
v___x_3306_ = v_a_3300_;
v_isShared_3307_ = v_isSharedCheck_3317_;
goto v_resetjp_3305_;
}
else
{
lean_inc(v_stop_3304_);
lean_inc(v_start_3303_);
lean_inc(v_array_3302_);
lean_dec(v_a_3300_);
v___x_3306_ = lean_box(0);
v_isShared_3307_ = v_isSharedCheck_3317_;
goto v_resetjp_3305_;
}
v_resetjp_3305_:
{
uint8_t v___x_3308_; 
v___x_3308_ = lean_nat_dec_lt(v_start_3303_, v_stop_3304_);
if (v___x_3308_ == 0)
{
lean_del_object(v___x_3306_);
lean_dec(v_stop_3304_);
lean_dec(v_start_3303_);
lean_dec_ref(v_array_3302_);
return v_b_3301_;
}
else
{
lean_object* v___x_3309_; lean_object* v___x_3310_; lean_object* v___x_3312_; 
v___x_3309_ = lean_unsigned_to_nat(1u);
v___x_3310_ = lean_nat_add(v_start_3303_, v___x_3309_);
lean_inc_ref(v_array_3302_);
if (v_isShared_3307_ == 0)
{
lean_ctor_set(v___x_3306_, 1, v___x_3310_);
v___x_3312_ = v___x_3306_;
goto v_reusejp_3311_;
}
else
{
lean_object* v_reuseFailAlloc_3316_; 
v_reuseFailAlloc_3316_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3316_, 0, v_array_3302_);
lean_ctor_set(v_reuseFailAlloc_3316_, 1, v___x_3310_);
lean_ctor_set(v_reuseFailAlloc_3316_, 2, v_stop_3304_);
v___x_3312_ = v_reuseFailAlloc_3316_;
goto v_reusejp_3311_;
}
v_reusejp_3311_:
{
lean_object* v___x_3313_; lean_object* v___x_3314_; 
v___x_3313_ = lean_array_fget(v_array_3302_, v_start_3303_);
lean_dec(v_start_3303_);
lean_dec_ref(v_array_3302_);
v___x_3314_ = lean_array_push(v_b_3301_, v___x_3313_);
v_a_3300_ = v___x_3312_;
v_b_3301_ = v___x_3314_;
goto _start;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__1___redArg(size_t v_sz_3318_, size_t v_i_3319_, lean_object* v_bs_3320_, lean_object* v___y_3321_, lean_object* v___y_3322_){
_start:
{
uint8_t v___x_3324_; 
v___x_3324_ = lean_usize_dec_lt(v_i_3319_, v_sz_3318_);
if (v___x_3324_ == 0)
{
uint8_t v_tag_3325_; 
v_tag_3325_ = 0;
struct lean_results_1 _res = {v_bs_3320_, v_tag_3325_};
return _res;
}
else
{
lean_object* v_v_3326_; lean_object* v___x_3327_; lean_object* v_bs_x27_3328_; lean_object* v___y_3329_; uint8_t v___y_3330_; 
v_v_3326_ = lean_array_uget(v_bs_3320_, v_i_3319_);
v___x_3327_ = lean_unsigned_to_nat(0u);
v_bs_x27_3328_ = lean_array_uset(v_bs_3320_, v_i_3319_, v___x_3327_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_UnreachableBranches_findArgValue___redArg(v_v_3326_, v___y_3321_, v___y_3322_);
v___y_3329_ = _res.v0;
v___y_3330_ = _res.v1;
}
lean_dec(v_v_3326_);
if (v___y_3330_ == 0)
{
size_t v___x_3331_; size_t v___x_3332_; lean_object* v___x_3333_; 
v___x_3331_ = ((size_t)1ULL);
v___x_3332_ = lean_usize_add(v_i_3319_, v___x_3331_);
v___x_3333_ = lean_array_uset(v_bs_x27_3328_, v_i_3319_, v___y_3329_);
v_i_3319_ = v___x_3332_;
v_bs_3320_ = v___x_3333_;
goto _start;
}
else
{
uint8_t v_tag_3336_; 
lean_dec_ref(v_bs_x27_3328_);
v_tag_3336_ = 1;
struct lean_results_1 _res = {v___y_3329_, v_tag_3336_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__1___redArg___boxed(lean_object* v_sz_3337_, lean_object* v_i_3338_, lean_object* v_bs_3339_, lean_object* v___y_3340_, lean_object* v___y_3341_, lean_object* v___y_3342_){
_start:
{
size_t v_sz_boxed_3343_; size_t v_i_boxed_3344_; lean_object* v_res_3345_; 
v_sz_boxed_3343_ = lean_unbox_usize(v_sz_3337_);
lean_dec(v_sz_3337_);
v_i_boxed_3344_ = lean_unbox_usize(v_i_3338_);
lean_dec(v_i_3338_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__1___redArg(v_sz_boxed_3343_, v_i_boxed_3344_, v_bs_3339_, v___y_3340_, v___y_3341_);
v_res_3345_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3345_, 0, _res.v0);
}
lean_dec(v___y_3341_);
lean_dec_ref(v___y_3340_);
return v_res_3345_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__7___redArg(lean_object* v_as_3346_, size_t v_i_3347_, size_t v_stop_3348_, lean_object* v_b_3349_, lean_object* v___y_3350_, lean_object* v___y_3351_, lean_object* v___y_3352_){
_start:
{
uint8_t v___x_3354_; 
v___x_3354_ = lean_usize_dec_eq(v_i_3347_, v_stop_3348_);
if (v___x_3354_ == 0)
{
lean_object* v___x_3355_; lean_object* v_fvarId_3356_; lean_object* v___x_3357_; lean_object* v___y_3358_; uint8_t v___y_3359_; 
v___x_3355_ = lean_array_uget_borrowed(v_as_3346_, v_i_3347_);
v_fvarId_3356_ = lean_ctor_get(v___x_3355_, 0);
v___x_3357_ = lean_box(1);
lean_inc(v_fvarId_3356_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment___redArg(v_fvarId_3356_, v___x_3357_, v___y_3350_, v___y_3351_, v___y_3352_);
v___y_3358_ = _res.v0;
v___y_3359_ = _res.v1;
}
if (v___y_3359_ == 0)
{
size_t v___x_3360_; size_t v___x_3361_; 
v___x_3360_ = ((size_t)1ULL);
v___x_3361_ = lean_usize_add(v_i_3347_, v___x_3360_);
v_i_3347_ = v___x_3361_;
v_b_3349_ = v___y_3358_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_3358_, v___y_3359_};
return _res;
}
}
else
{
uint8_t v_tag_3364_; 
v_tag_3364_ = 0;
struct lean_results_1 _res = {v_b_3349_, v_tag_3364_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__7___redArg___boxed(lean_object* v_as_3365_, lean_object* v_i_3366_, lean_object* v_stop_3367_, lean_object* v_b_3368_, lean_object* v___y_3369_, lean_object* v___y_3370_, lean_object* v___y_3371_, lean_object* v___y_3372_){
_start:
{
size_t v_i_boxed_3373_; size_t v_stop_boxed_3374_; lean_object* v_res_3375_; 
v_i_boxed_3373_ = lean_unbox_usize(v_i_3366_);
lean_dec(v_i_3366_);
v_stop_boxed_3374_ = lean_unbox_usize(v_stop_3367_);
lean_dec(v_stop_3367_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__7___redArg(v_as_3365_, v_i_boxed_3373_, v_stop_boxed_3374_, v_b_3368_, v___y_3369_, v___y_3370_, v___y_3371_);
v_res_3375_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3375_, 0, _res.v0);
}
lean_dec(v___y_3371_);
lean_dec(v___y_3370_);
lean_dec_ref(v___y_3369_);
lean_dec_ref(v_as_3365_);
return v_res_3375_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__6___redArg(lean_object* v_as_3376_, size_t v_i_3377_, size_t v_stop_3378_, lean_object* v_b_3379_, lean_object* v___y_3380_, lean_object* v___y_3381_, lean_object* v___y_3382_){
_start:
{
uint8_t v___x_3384_; 
v___x_3384_ = lean_usize_dec_eq(v_i_3377_, v_stop_3378_);
if (v___x_3384_ == 0)
{
lean_object* v___x_3385_; lean_object* v_fst_3386_; lean_object* v_snd_3387_; lean_object* v_fvarId_3388_; lean_object* v___y_3389_; uint8_t v___y_3390_; 
v___x_3385_ = lean_array_uget_borrowed(v_as_3376_, v_i_3377_);
v_fst_3386_ = lean_ctor_get(v___x_3385_, 0);
v_snd_3387_ = lean_ctor_get(v___x_3385_, 1);
v_fvarId_3388_ = lean_ctor_get(v_fst_3386_, 0);
lean_inc(v_snd_3387_);
lean_inc(v_fvarId_3388_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment___redArg(v_fvarId_3388_, v_snd_3387_, v___y_3380_, v___y_3381_, v___y_3382_);
v___y_3389_ = _res.v0;
v___y_3390_ = _res.v1;
}
if (v___y_3390_ == 0)
{
size_t v___x_3391_; size_t v___x_3392_; 
v___x_3391_ = ((size_t)1ULL);
v___x_3392_ = lean_usize_add(v_i_3377_, v___x_3391_);
v_i_3377_ = v___x_3392_;
v_b_3379_ = v___y_3389_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_3389_, v___y_3390_};
return _res;
}
}
else
{
uint8_t v_tag_3395_; 
v_tag_3395_ = 0;
struct lean_results_1 _res = {v_b_3379_, v_tag_3395_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__6___redArg___boxed(lean_object* v_as_3396_, lean_object* v_i_3397_, lean_object* v_stop_3398_, lean_object* v_b_3399_, lean_object* v___y_3400_, lean_object* v___y_3401_, lean_object* v___y_3402_, lean_object* v___y_3403_){
_start:
{
size_t v_i_boxed_3404_; size_t v_stop_boxed_3405_; lean_object* v_res_3406_; 
v_i_boxed_3404_ = lean_unbox_usize(v_i_3397_);
lean_dec(v_i_3397_);
v_stop_boxed_3405_ = lean_unbox_usize(v_stop_3398_);
lean_dec(v_stop_3398_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__6___redArg(v_as_3396_, v_i_boxed_3404_, v_stop_boxed_3405_, v_b_3399_, v___y_3400_, v___y_3401_, v___y_3402_);
v_res_3406_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3406_, 0, _res.v0);
}
lean_dec(v___y_3402_);
lean_dec(v___y_3401_);
lean_dec_ref(v___y_3400_);
lean_dec_ref(v_as_3396_);
return v_res_3406_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__2(lean_object* v_as_3409_, size_t v_i_3410_, size_t v_stop_3411_, lean_object* v_b_3412_, lean_object* v___y_3413_, lean_object* v___y_3414_, lean_object* v___y_3415_, lean_object* v___y_3416_, lean_object* v___y_3417_, lean_object* v___y_3418_){
_start:
{
uint8_t v___x_3420_; 
v___x_3420_ = lean_usize_dec_eq(v_i_3410_, v_stop_3411_);
if (v___x_3420_ == 0)
{
lean_object* v___x_3421_; lean_object* v___y_3422_; uint8_t v___y_3423_; 
v___x_3421_ = lean_array_uget_borrowed(v_as_3409_, v_i_3410_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_handleFunArg(v___x_3421_, v___y_3413_, v___y_3414_, v___y_3415_, v___y_3416_, v___y_3417_, v___y_3418_);
v___y_3422_ = _res.v0;
v___y_3423_ = _res.v1;
}
if (v___y_3423_ == 0)
{
size_t v___x_3424_; size_t v___x_3425_; 
v___x_3424_ = ((size_t)1ULL);
v___x_3425_ = lean_usize_add(v_i_3410_, v___x_3424_);
v_i_3410_ = v___x_3425_;
v_b_3412_ = v___y_3422_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_3422_, v___y_3423_};
return _res;
}
}
else
{
uint8_t v_tag_3428_; 
v_tag_3428_ = 0;
struct lean_results_1 _res = {v_b_3412_, v_tag_3428_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue(lean_object* v_letVal_3429_, lean_object* v_a_3430_, lean_object* v_a_3431_, lean_object* v_a_3432_, lean_object* v_a_3433_, lean_object* v_a_3434_, lean_object* v_a_3435_){
_start:
{
switch(lean_obj_tag(v_letVal_3429_))
{
case 0:
{
lean_object* v_value_3443_; lean_object* v___x_3444_; uint8_t v_tag_3445_; 
v_value_3443_ = lean_ctor_get(v_letVal_3429_, 0);
lean_inc_ref(v_value_3443_);
lean_dec_ref_known(v_letVal_3429_, 1);
v___x_3444_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_ofLCNFLit(v_value_3443_);
lean_dec_ref(v_value_3443_);
v_tag_3445_ = 0;
struct lean_results_1 _res = {v___x_3444_, v_tag_3445_};
return _res;
}
case 1:
{
lean_object* v___x_3446_; uint8_t v_tag_3447_; 
v___x_3446_ = lean_box(1);
v_tag_3447_ = 0;
struct lean_results_1 _res = {v___x_3446_, v_tag_3447_};
return _res;
}
case 2:
{
lean_object* v_idx_3448_; lean_object* v_struct_3449_; lean_object* v___x_3450_; lean_object* v_env_3451_; lean_object* v___y_3452_; uint8_t v___y_3453_; 
v_idx_3448_ = lean_ctor_get(v_letVal_3429_, 1);
lean_inc(v_idx_3448_);
v_struct_3449_ = lean_ctor_get(v_letVal_3429_, 2);
lean_inc(v_struct_3449_);
lean_dec_ref_known(v_letVal_3429_, 3);
v___x_3450_ = lean_st_ref_get(v_a_3435_);
v_env_3451_ = lean_ctor_get(v___x_3450_, 0);
lean_inc_ref(v_env_3451_);
lean_dec(v___x_3450_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_UnreachableBranches_findVarValue___redArg(v_struct_3449_, v_a_3430_, v_a_3431_);
v___y_3452_ = _res.v0;
v___y_3453_ = _res.v1;
}
lean_dec(v_struct_3449_);
if (v___y_3453_ == 0)
{
lean_object* v___x_3454_; uint8_t v_tag_3455_; 
v___x_3454_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_proj(v_env_3451_, v___y_3452_, v_idx_3448_);
lean_dec(v_idx_3448_);
lean_dec(v___y_3452_);
lean_dec_ref(v_env_3451_);
v_tag_3455_ = 0;
struct lean_results_1 _res = {v___x_3454_, v_tag_3455_};
return _res;
}
else
{
lean_dec_ref(v_env_3451_);
lean_dec(v_idx_3448_);
struct lean_results_1 _res = {v___y_3452_, v___y_3453_};
return _res;
}
}
case 3:
{
lean_object* v_declName_3456_; lean_object* v_args_3457_; lean_object* v___x_3458_; lean_object* v_env_3459_; lean_object* v___x_3460_; lean_object* v_numFields_3462_; lean_object* v_lower_3463_; lean_object* v_upper_3464_; lean_object* v___x_3479_; uint8_t v___x_3510_; 
v_declName_3456_ = lean_ctor_get(v_letVal_3429_, 0);
lean_inc(v_declName_3456_);
v_args_3457_ = lean_ctor_get(v_letVal_3429_, 2);
lean_inc_ref(v_args_3457_);
lean_dec_ref_known(v_letVal_3429_, 3);
v___x_3458_ = lean_st_ref_get(v_a_3435_);
v_env_3459_ = lean_ctor_get(v___x_3458_, 0);
lean_inc_ref(v_env_3459_);
lean_dec(v___x_3458_);
v___x_3460_ = lean_unsigned_to_nat(0u);
v___x_3479_ = lean_array_get_size(v_args_3457_);
v___x_3510_ = lean_nat_dec_lt(v___x_3460_, v___x_3479_);
if (v___x_3510_ == 0)
{
goto v___jp_3480_;
}
else
{
lean_object* v___x_3511_; size_t v___x_3512_; size_t v___x_3513_; lean_object* v___y_3514_; uint8_t v___y_3515_; 
v___x_3511_ = lean_box(0);
v___x_3512_ = ((size_t)0ULL);
v___x_3513_ = lean_usize_of_nat(v___x_3479_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__2(v_args_3457_, v___x_3512_, v___x_3513_, v___x_3511_, v_a_3430_, v_a_3431_, v_a_3432_, v_a_3433_, v_a_3434_, v_a_3435_);
v___y_3514_ = _res.v0;
v___y_3515_ = _res.v1;
}
if (v___y_3515_ == 0)
{
lean_dec(v___y_3514_);
goto v___jp_3480_;
}
else
{
uint8_t v_tag_3516_; 
lean_dec_ref(v_env_3459_);
lean_dec_ref(v_args_3457_);
lean_dec(v_declName_3456_);
v_tag_3516_ = 1;
struct lean_results_1 _res = {v___y_3514_, v_tag_3516_};
return _res;
}
}
v___jp_3461_:
{
lean_object* v___x_3465_; lean_object* v___x_3466_; lean_object* v___x_3467_; lean_object* v___x_3468_; uint8_t v___x_3469_; 
v___x_3465_ = l_Array_toSubarray___redArg(v_args_3457_, v_lower_3463_, v_upper_3464_);
v___x_3466_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue___closed__0));
v___x_3467_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__0___redArg(v___x_3465_, v___x_3466_);
v___x_3468_ = lean_array_get_size(v___x_3467_);
v___x_3469_ = lean_nat_dec_eq(v_numFields_3462_, v___x_3468_);
lean_dec(v_numFields_3462_);
if (v___x_3469_ == 0)
{
lean_object* v___x_3470_; uint8_t v_tag_3471_; 
lean_dec_ref(v___x_3467_);
lean_dec(v_declName_3456_);
v___x_3470_ = lean_box(1);
v_tag_3471_ = 0;
struct lean_results_1 _res = {v___x_3470_, v_tag_3471_};
return _res;
}
else
{
size_t v_sz_3472_; size_t v___x_3473_; lean_object* v___y_3474_; uint8_t v___y_3475_; 
v_sz_3472_ = lean_array_size(v___x_3467_);
v___x_3473_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__1___redArg(v_sz_3472_, v___x_3473_, v___x_3467_, v_a_3430_, v_a_3431_);
v___y_3474_ = _res.v0;
v___y_3475_ = _res.v1;
}
if (v___y_3475_ == 0)
{
lean_object* v___x_3476_; uint8_t v_tag_3477_; 
v___x_3476_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3476_, 0, v_declName_3456_);
lean_ctor_set(v___x_3476_, 1, v___y_3474_);
v_tag_3477_ = 0;
struct lean_results_1 _res = {v___x_3476_, v_tag_3477_};
return _res;
}
else
{
uint8_t v_tag_3478_; 
lean_dec(v_declName_3456_);
v_tag_3478_ = 1;
struct lean_results_1 _res = {v___y_3474_, v_tag_3478_};
return _res;
}
}
}
v___jp_3480_:
{
lean_object* v___y_3481_; uint8_t v___y_3482_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getPhase___redArg(v_a_3432_);
v___y_3481_ = _res.v0;
v___y_3482_ = _res.v1;
}
if (v___y_3482_ == 0)
{
uint8_t v___x_3483_; lean_object* v___y_3484_; uint8_t v___y_3485_; 
v___x_3483_ = lean_unbox(v___y_3481_);
lean_dec(v___y_3481_);
lean_inc(v_declName_3456_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getDeclAt_x3f(v_declName_3456_, v___x_3483_, v_a_3434_, v_a_3435_);
v___y_3484_ = _res.v0;
v___y_3485_ = _res.v1;
}
if (v___y_3485_ == 0)
{
if (lean_obj_tag(v___y_3484_) == 1)
{
lean_object* v_val_3486_; lean_object* v___x_3487_; uint8_t v___x_3488_; 
lean_dec_ref(v_args_3457_);
v_val_3486_ = lean_ctor_get(v___y_3484_, 0);
lean_inc(v_val_3486_);
lean_dec_ref_known(v___y_3484_, 1);
v___x_3487_ = l_Lean_Compiler_LCNF_Decl_getArity___redArg(v_val_3486_);
lean_dec(v_val_3486_);
v___x_3488_ = lean_nat_dec_eq(v___x_3487_, v___x_3479_);
lean_dec(v___x_3487_);
if (v___x_3488_ == 0)
{
lean_object* v___x_3489_; uint8_t v_tag_3490_; 
lean_dec_ref(v_env_3459_);
lean_dec(v_declName_3456_);
v___x_3489_ = lean_box(1);
v_tag_3490_ = 0;
struct lean_results_1 _res = {v___x_3489_, v_tag_3490_};
return _res;
}
else
{
lean_object* v___x_3491_; 
lean_inc(v_declName_3456_);
v___x_3491_ = l_Lean_Compiler_LCNF_UnreachableBranches_getFunctionSummary_x3f(v_env_3459_, v_declName_3456_);
lean_dec_ref(v_env_3459_);
if (!lean_is_scalar(v___x_3491_))
{
lean_object* v_val_3499_; uint8_t v_tag_3500_; 
lean_dec(v_declName_3456_);
v_val_3499_ = lean_ctor_get(v___x_3491_, 0);
lean_inc(v_val_3499_);
lean_dec_ref_known(v___x_3491_, 1);
v_tag_3500_ = 0;
struct lean_results_1 _res = {v_val_3499_, v_tag_3500_};
return _res;
}
else
{
lean_object* v___y_3492_; uint8_t v___y_3493_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_UnreachableBranches_findFunVal_x3f___redArg(v_declName_3456_, v_a_3430_, v_a_3431_);
v___y_3492_ = _res.v0;
v___y_3493_ = _res.v1;
}
lean_dec(v_declName_3456_);
if (v___y_3493_ == 0)
{
if (!lean_is_scalar(v___y_3492_))
{
lean_object* v_val_3496_; uint8_t v_tag_3497_; 
v_val_3496_ = lean_ctor_get(v___y_3492_, 0);
lean_inc(v_val_3496_);
lean_dec_ref_known(v___y_3492_, 1);
v_tag_3497_ = 0;
struct lean_results_1 _res = {v_val_3496_, v_tag_3497_};
return _res;
}
else
{
lean_object* v___x_3494_; uint8_t v_tag_3495_; 
v___x_3494_ = lean_box(1);
v_tag_3495_ = 0;
struct lean_results_1 _res = {v___x_3494_, v_tag_3495_};
return _res;
}
}
else
{
uint8_t v_tag_3498_; 
v_tag_3498_ = 1;
struct lean_results_1 _res = {v___y_3492_, v_tag_3498_};
return _res;
}
}
}
}
else
{
uint8_t v___x_3501_; lean_object* v___x_3502_; 
lean_dec(v___y_3484_);
v___x_3501_ = 0;
v___x_3502_ = l_Lean_Environment_find_x3f(v_env_3459_, v_declName_3456_, v___x_3501_);
lean_dec_ref(v_env_3459_);
if (lean_obj_tag(v___x_3502_) == 1)
{
lean_object* v_val_3503_; 
v_val_3503_ = lean_ctor_get(v___x_3502_, 0);
lean_inc(v_val_3503_);
lean_dec_ref_known(v___x_3502_, 1);
if (lean_obj_tag(v_val_3503_) == 6)
{
lean_object* v_val_3504_; lean_object* v_numParams_3505_; lean_object* v_numFields_3506_; uint8_t v___x_3507_; 
v_val_3504_ = lean_ctor_get(v_val_3503_, 0);
lean_inc_ref(v_val_3504_);
lean_dec_ref_known(v_val_3503_, 1);
v_numParams_3505_ = lean_ctor_get(v_val_3504_, 3);
lean_inc(v_numParams_3505_);
v_numFields_3506_ = lean_ctor_get(v_val_3504_, 4);
lean_inc(v_numFields_3506_);
lean_dec_ref(v_val_3504_);
v___x_3507_ = lean_nat_dec_le(v_numParams_3505_, v___x_3460_);
if (v___x_3507_ == 0)
{
v_numFields_3462_ = v_numFields_3506_;
v_lower_3463_ = v_numParams_3505_;
v_upper_3464_ = v___x_3479_;
goto v___jp_3461_;
}
else
{
lean_dec(v_numParams_3505_);
v_numFields_3462_ = v_numFields_3506_;
v_lower_3463_ = v___x_3460_;
v_upper_3464_ = v___x_3479_;
goto v___jp_3461_;
}
}
else
{
lean_dec(v_val_3503_);
lean_dec_ref(v_args_3457_);
lean_dec(v_declName_3456_);
goto v___jp_3437_;
}
}
else
{
lean_dec(v___x_3502_);
lean_dec_ref(v_args_3457_);
lean_dec(v_declName_3456_);
goto v___jp_3437_;
}
}
}
else
{
uint8_t v_tag_3508_; 
lean_dec_ref(v_env_3459_);
lean_dec_ref(v_args_3457_);
lean_dec(v_declName_3456_);
v_tag_3508_ = 1;
struct lean_results_1 _res = {v___y_3484_, v_tag_3508_};
return _res;
}
}
else
{
uint8_t v_tag_3509_; 
lean_dec_ref(v_env_3459_);
lean_dec_ref(v_args_3457_);
lean_dec(v_declName_3456_);
v_tag_3509_ = 1;
struct lean_results_1 _res = {v___y_3481_, v_tag_3509_};
return _res;
}
}
}
case 4:
{
lean_object* v_args_3517_; lean_object* v___x_3518_; lean_object* v___x_3519_; uint8_t v___x_3520_; 
v_args_3517_ = lean_ctor_get(v_letVal_3429_, 1);
lean_inc_ref(v_args_3517_);
lean_dec_ref_known(v_letVal_3429_, 2);
v___x_3518_ = lean_unsigned_to_nat(0u);
v___x_3519_ = lean_array_get_size(v_args_3517_);
v___x_3520_ = lean_nat_dec_lt(v___x_3518_, v___x_3519_);
if (v___x_3520_ == 0)
{
lean_dec_ref(v_args_3517_);
goto v___jp_3440_;
}
else
{
lean_object* v___x_3521_; size_t v___x_3522_; size_t v___x_3523_; lean_object* v___y_3524_; uint8_t v___y_3525_; 
v___x_3521_ = lean_box(0);
v___x_3522_ = ((size_t)0ULL);
v___x_3523_ = lean_usize_of_nat(v___x_3519_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__2(v_args_3517_, v___x_3522_, v___x_3523_, v___x_3521_, v_a_3430_, v_a_3431_, v_a_3432_, v_a_3433_, v_a_3434_, v_a_3435_);
v___y_3524_ = _res.v0;
v___y_3525_ = _res.v1;
}
lean_dec_ref(v_args_3517_);
if (v___y_3525_ == 0)
{
lean_dec(v___y_3524_);
goto v___jp_3440_;
}
else
{
uint8_t v_tag_3526_; 
v_tag_3526_ = 1;
struct lean_results_1 _res = {v___y_3524_, v_tag_3526_};
return _res;
}
}
}
default: LEAN_UNREACHABLE();
}
v___jp_3437_:
{
lean_object* v___x_3438_; uint8_t v_tag_3439_; 
v___x_3438_ = lean_box(1);
v_tag_3439_ = 0;
struct lean_results_1 _res = {v___x_3438_, v_tag_3439_};
return _res;
}
v___jp_3440_:
{
lean_object* v___x_3441_; uint8_t v_tag_3442_; 
v___x_3441_ = lean_box(1);
v_tag_3442_ = 0;
struct lean_results_1 _res = {v___x_3441_, v_tag_3442_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpFunCall(lean_object* v_funDecl_3527_, lean_object* v_args_3528_, lean_object* v_a_3529_, lean_object* v_a_3530_, lean_object* v_a_3531_, lean_object* v_a_3532_, lean_object* v_a_3533_, lean_object* v_a_3534_){
_start:
{
lean_object* v_params_3536_; lean_object* v_value_3537_; lean_object* v___y_3538_; uint8_t v___y_3539_; 
v_params_3536_ = lean_ctor_get(v_funDecl_3527_, 2);
lean_inc_ref(v_params_3536_);
v_value_3537_ = lean_ctor_get(v_funDecl_3527_, 4);
lean_inc_ref(v_value_3537_);
lean_dec_ref(v_funDecl_3527_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsAssignment(v_params_3536_, v_args_3528_, v_a_3529_, v_a_3530_, v_a_3531_, v_a_3532_, v_a_3533_, v_a_3534_);
v___y_3538_ = _res.v0;
v___y_3539_ = _res.v1;
}
if (v___y_3539_ == 0)
{
uint8_t v___x_3540_; 
v___x_3540_ = lean_unbox(v___y_3538_);
lean_dec(v___y_3538_);
if (v___x_3540_ == 0)
{
lean_object* v___x_3541_; uint8_t v_tag_3542_; 
lean_dec_ref(v_value_3537_);
v___x_3541_ = lean_box(0);
v_tag_3542_ = 0;
struct lean_results_1 _res = {v___x_3541_, v_tag_3542_};
return _res;
}
else
{
lean_object* v___y_3543_; uint8_t v___y_3544_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams(v_value_3537_, v_a_3529_, v_a_3530_, v_a_3531_, v_a_3532_, v_a_3533_, v_a_3534_);
v___y_3543_ = _res.v0;
v___y_3544_ = _res.v1;
}
if (v___y_3544_ == 0)
{
lean_dec(v___y_3543_);
return l_Lean_Compiler_LCNF_UnreachableBranches_interpCode(v_value_3537_, v_a_3529_, v_a_3530_, v_a_3531_, v_a_3532_, v_a_3533_, v_a_3534_);
}
else
{
lean_dec_ref(v_value_3537_);
struct lean_results_1 _res = {v___y_3543_, v___y_3544_};
return _res;
}
}
}
else
{
uint8_t v_tag_3547_; 
lean_dec_ref(v_value_3537_);
v_tag_3547_ = 1;
struct lean_results_1 _res = {v___y_3538_, v_tag_3547_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__8(lean_object* v_a_3548_, lean_object* v_as_3549_, size_t v_sz_3550_, size_t v_i_3551_, lean_object* v_b_3552_, lean_object* v___y_3553_, lean_object* v___y_3554_, lean_object* v___y_3555_, lean_object* v___y_3556_, lean_object* v___y_3557_, lean_object* v___y_3558_){
_start:
{
lean_object* v_a_3561_; uint8_t v___x_3566_; 
v___x_3566_ = lean_usize_dec_lt(v_i_3551_, v_sz_3550_);
if (v___x_3566_ == 0)
{
uint8_t v_tag_3567_; 
v_tag_3567_ = 0;
struct lean_results_1 _res = {v_b_3552_, v_tag_3567_};
return _res;
}
else
{
lean_object* v___x_3568_; lean_object* v_a_3569_; 
v___x_3568_ = lean_box(0);
v_a_3569_ = lean_array_uget_borrowed(v_as_3549_, v_i_3551_);
if (lean_obj_tag(v_a_3569_) == 0)
{
lean_object* v_ctorName_3570_; lean_object* v_params_3571_; lean_object* v_code_3572_; lean_object* v___y_3574_; lean_object* v___y_3575_; lean_object* v___y_3576_; lean_object* v___y_3577_; lean_object* v___y_3578_; lean_object* v___y_3579_; lean_object* v___x_3582_; 
v_ctorName_3570_ = lean_ctor_get(v_a_3569_, 0);
v_params_3571_ = lean_ctor_get(v_a_3569_, 1);
v_code_3572_ = lean_ctor_get(v_a_3569_, 2);
v___x_3582_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_getCtorArgs(v_a_3548_, v_ctorName_3570_);
if (lean_obj_tag(v___x_3582_) == 1)
{
lean_object* v_val_3583_; lean_object* v___x_3584_; lean_object* v___x_3585_; lean_object* v___x_3586_; uint8_t v___x_3587_; 
v_val_3583_ = lean_ctor_get(v___x_3582_, 0);
lean_inc(v_val_3583_);
lean_dec_ref_known(v___x_3582_, 1);
v___x_3584_ = l_Array_zip___redArg(v_params_3571_, v_val_3583_);
lean_dec(v_val_3583_);
v___x_3585_ = lean_unsigned_to_nat(0u);
v___x_3586_ = lean_array_get_size(v___x_3584_);
v___x_3587_ = lean_nat_dec_lt(v___x_3585_, v___x_3586_);
if (v___x_3587_ == 0)
{
lean_dec_ref(v___x_3584_);
v___y_3574_ = v___y_3553_;
v___y_3575_ = v___y_3554_;
v___y_3576_ = v___y_3555_;
v___y_3577_ = v___y_3556_;
v___y_3578_ = v___y_3557_;
v___y_3579_ = v___y_3558_;
goto v___jp_3573_;
}
else
{
size_t v___x_3588_; size_t v___x_3589_; lean_object* v___y_3590_; uint8_t v___y_3591_; 
v___x_3588_ = ((size_t)0ULL);
v___x_3589_ = lean_usize_of_nat(v___x_3586_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__6___redArg(v___x_3584_, v___x_3588_, v___x_3589_, v___x_3568_, v___y_3553_, v___y_3554_, v___y_3558_);
v___y_3590_ = _res.v0;
v___y_3591_ = _res.v1;
}
lean_dec_ref(v___x_3584_);
if (v___y_3591_ == 0)
{
lean_dec(v___y_3590_);
v___y_3574_ = v___y_3553_;
v___y_3575_ = v___y_3554_;
v___y_3576_ = v___y_3555_;
v___y_3577_ = v___y_3556_;
v___y_3578_ = v___y_3557_;
v___y_3579_ = v___y_3558_;
goto v___jp_3573_;
}
else
{
struct lean_results_1 _res = {v___y_3590_, v___y_3591_};
return _res;
}
}
}
else
{
lean_object* v___x_3592_; lean_object* v___x_3593_; uint8_t v___x_3594_; 
lean_dec(v___x_3582_);
v___x_3592_ = lean_unsigned_to_nat(0u);
v___x_3593_ = lean_array_get_size(v_params_3571_);
v___x_3594_ = lean_nat_dec_lt(v___x_3592_, v___x_3593_);
if (v___x_3594_ == 0)
{
v___y_3574_ = v___y_3553_;
v___y_3575_ = v___y_3554_;
v___y_3576_ = v___y_3555_;
v___y_3577_ = v___y_3556_;
v___y_3578_ = v___y_3557_;
v___y_3579_ = v___y_3558_;
goto v___jp_3573_;
}
else
{
size_t v___x_3595_; size_t v___x_3596_; lean_object* v___y_3597_; uint8_t v___y_3598_; 
v___x_3595_ = ((size_t)0ULL);
v___x_3596_ = lean_usize_of_nat(v___x_3593_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__7___redArg(v_params_3571_, v___x_3595_, v___x_3596_, v___x_3568_, v___y_3553_, v___y_3554_, v___y_3558_);
v___y_3597_ = _res.v0;
v___y_3598_ = _res.v1;
}
if (v___y_3598_ == 0)
{
lean_dec(v___y_3597_);
v___y_3574_ = v___y_3553_;
v___y_3575_ = v___y_3554_;
v___y_3576_ = v___y_3555_;
v___y_3577_ = v___y_3556_;
v___y_3578_ = v___y_3557_;
v___y_3579_ = v___y_3558_;
goto v___jp_3573_;
}
else
{
struct lean_results_1 _res = {v___y_3597_, v___y_3598_};
return _res;
}
}
}
v___jp_3573_:
{
lean_object* v___y_3580_; uint8_t v___y_3581_; 
lean_inc_ref(v_code_3572_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_UnreachableBranches_interpCode(v_code_3572_, v___y_3574_, v___y_3575_, v___y_3576_, v___y_3577_, v___y_3578_, v___y_3579_);
v___y_3580_ = _res.v0;
v___y_3581_ = _res.v1;
}
if (v___y_3581_ == 0)
{
lean_dec(v___y_3580_);
v_a_3561_ = v___x_3568_;
goto v___jp_3560_;
}
else
{
struct lean_results_1 _res = {v___y_3580_, v___y_3581_};
return _res;
}
}
}
else
{
lean_object* v_code_3599_; lean_object* v___y_3600_; uint8_t v___y_3601_; 
v_code_3599_ = lean_ctor_get(v_a_3569_, 0);
lean_inc_ref(v_code_3599_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_UnreachableBranches_interpCode(v_code_3599_, v___y_3553_, v___y_3554_, v___y_3555_, v___y_3556_, v___y_3557_, v___y_3558_);
v___y_3600_ = _res.v0;
v___y_3601_ = _res.v1;
}
if (v___y_3601_ == 0)
{
lean_dec(v___y_3600_);
v_a_3561_ = v___x_3568_;
goto v___jp_3560_;
}
else
{
struct lean_results_1 _res = {v___y_3600_, v___y_3601_};
return _res;
}
}
}
v___jp_3560_:
{
size_t v___x_3562_; size_t v___x_3563_; 
v___x_3562_ = ((size_t)1ULL);
v___x_3563_ = lean_usize_add(v_i_3551_, v___x_3562_);
v_i_3551_ = v___x_3563_;
v_b_3552_ = v_a_3561_;
goto _start;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_UnreachableBranches_interpCode(lean_object* v_x_3602_, lean_object* v_a_3603_, lean_object* v_a_3604_, lean_object* v_a_3605_, lean_object* v_a_3606_, lean_object* v_a_3607_, lean_object* v_a_3608_){
_start:
{
lean_object* v_decl_3611_; lean_object* v_k_3612_; lean_object* v___y_3613_; lean_object* v___y_3614_; lean_object* v___y_3615_; lean_object* v___y_3616_; lean_object* v___y_3617_; lean_object* v___y_3618_; 
switch(lean_ptr_tag(v_x_3602_))
{
case 0:
{
lean_object* v_decl_3624_; lean_object* v_k_3625_; lean_object* v_fvarId_3626_; lean_object* v_value_3627_; lean_object* v___y_3628_; uint8_t v___y_3629_; 
v_decl_3624_ = lean_ctor_get(v_x_3602_, 0);
lean_inc_ref(v_decl_3624_);
v_k_3625_ = lean_ctor_get(v_x_3602_, 1);
lean_inc_ref(v_k_3625_);
lean_dec_ref_known(v_x_3602_, 2);
v_fvarId_3626_ = lean_ctor_get(v_decl_3624_, 0);
lean_inc(v_fvarId_3626_);
v_value_3627_ = lean_ctor_get(v_decl_3624_, 3);
lean_inc_n(v_value_3627_, 2);
lean_dec_ref(v_decl_3624_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue(v_value_3627_, v_a_3603_, v_a_3604_, v_a_3605_, v_a_3606_, v_a_3607_, v_a_3608_);
v___y_3628_ = _res.v0;
v___y_3629_ = _res.v1;
}
if (v___y_3629_ == 0)
{
lean_object* v___y_3630_; uint8_t v___y_3631_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment___redArg(v_fvarId_3626_, v___y_3628_, v_a_3603_, v_a_3604_, v_a_3608_);
v___y_3630_ = _res.v0;
v___y_3631_ = _res.v1;
}
if (v___y_3631_ == 0)
{
lean_dec(v___y_3630_);
if (lean_obj_tag(v_value_3627_) == 4)
{
lean_object* v_fvarId_3632_; lean_object* v_args_3633_; uint8_t v___x_3634_; lean_object* v___y_3635_; uint8_t v___y_3636_; 
v_fvarId_3632_ = lean_ctor_get(v_value_3627_, 0);
lean_inc(v_fvarId_3632_);
v_args_3633_ = lean_ctor_get(v_value_3627_, 1);
lean_inc_ref(v_args_3633_);
lean_dec_ref_known(v_value_3627_, 2);
v___x_3634_ = 0;
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_findFunDecl_x3f___redArg(v___x_3634_, v_fvarId_3632_, v_a_3606_);
v___y_3635_ = _res.v0;
v___y_3636_ = _res.v1;
}
lean_dec(v_fvarId_3632_);
if (v___y_3636_ == 0)
{
if (lean_obj_tag(v___y_3635_) == 1)
{
lean_object* v_val_3637_; lean_object* v___y_3638_; uint8_t v___y_3639_; 
v_val_3637_ = lean_ctor_get(v___y_3635_, 0);
lean_inc(v_val_3637_);
lean_dec_ref_known(v___y_3635_, 1);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpFunCall(v_val_3637_, v_args_3633_, v_a_3603_, v_a_3604_, v_a_3605_, v_a_3606_, v_a_3607_, v_a_3608_);
v___y_3638_ = _res.v0;
v___y_3639_ = _res.v1;
}
if (v___y_3639_ == 0)
{
lean_dec(v___y_3638_);
v_x_3602_ = v_k_3625_;
goto _start;
}
else
{
lean_dec_ref(v_k_3625_);
struct lean_results_1 _res = {v___y_3638_, v___y_3639_};
return _res;
}
}
else
{
lean_dec(v___y_3635_);
lean_dec_ref(v_args_3633_);
v_x_3602_ = v_k_3625_;
goto _start;
}
}
else
{
uint8_t v_tag_3644_; 
lean_dec_ref(v_args_3633_);
lean_dec_ref(v_k_3625_);
v_tag_3644_ = 1;
struct lean_results_1 _res = {v___y_3635_, v_tag_3644_};
return _res;
}
}
else
{
lean_dec(v_value_3627_);
v_x_3602_ = v_k_3625_;
goto _start;
}
}
else
{
lean_dec(v_value_3627_);
lean_dec_ref(v_k_3625_);
struct lean_results_1 _res = {v___y_3630_, v___y_3631_};
return _res;
}
}
else
{
uint8_t v_tag_3647_; 
lean_dec(v_value_3627_);
lean_dec(v_fvarId_3626_);
lean_dec_ref(v_k_3625_);
v_tag_3647_ = 1;
struct lean_results_1 _res = {v___y_3628_, v_tag_3647_};
return _res;
}
}
case 3:
{
lean_object* v_fvarId_3648_; lean_object* v_args_3649_; uint8_t v___x_3650_; lean_object* v___y_3651_; uint8_t v___y_3652_; 
v_fvarId_3648_ = lean_ctor_get(v_x_3602_, 0);
lean_inc(v_fvarId_3648_);
v_args_3649_ = lean_ctor_get(v_x_3602_, 1);
lean_inc_ref(v_args_3649_);
lean_dec_ref_known(v_x_3602_, 2);
v___x_3650_ = 0;
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getFunDecl(v___x_3650_, v_fvarId_3648_, v_a_3605_, v_a_3606_, v_a_3607_, v_a_3608_);
v___y_3651_ = _res.v0;
v___y_3652_ = _res.v1;
}
if (v___y_3652_ == 0)
{
lean_object* v___x_3653_; lean_object* v___x_3654_; uint8_t v___x_3655_; 
v___x_3653_ = lean_unsigned_to_nat(0u);
v___x_3654_ = lean_array_get_size(v_args_3649_);
v___x_3655_ = lean_nat_dec_lt(v___x_3653_, v___x_3654_);
if (v___x_3655_ == 0)
{
return l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpFunCall(v___y_3651_, v_args_3649_, v_a_3603_, v_a_3604_, v_a_3605_, v_a_3606_, v_a_3607_, v_a_3608_);
}
else
{
lean_object* v___x_3658_; size_t v___x_3659_; size_t v___x_3660_; lean_object* v___y_3661_; uint8_t v___y_3662_; 
v___x_3658_ = lean_box(0);
v___x_3659_ = ((size_t)0ULL);
v___x_3660_ = lean_usize_of_nat(v___x_3654_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__2(v_args_3649_, v___x_3659_, v___x_3660_, v___x_3658_, v_a_3603_, v_a_3604_, v_a_3605_, v_a_3606_, v_a_3607_, v_a_3608_);
v___y_3661_ = _res.v0;
v___y_3662_ = _res.v1;
}
if (v___y_3662_ == 0)
{
lean_dec(v___y_3661_);
return l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpFunCall(v___y_3651_, v_args_3649_, v_a_3603_, v_a_3604_, v_a_3605_, v_a_3606_, v_a_3607_, v_a_3608_);
}
else
{
lean_dec(v___y_3651_);
lean_dec_ref(v_args_3649_);
struct lean_results_1 _res = {v___y_3661_, v___y_3662_};
return _res;
}
}
}
else
{
uint8_t v_tag_3665_; 
lean_dec_ref(v_args_3649_);
v_tag_3665_ = 1;
struct lean_results_1 _res = {v___y_3651_, v_tag_3665_};
return _res;
}
}
case 4:
{
lean_object* v_cases_3666_; lean_object* v_discr_3667_; lean_object* v_alts_3668_; lean_object* v___y_3669_; uint8_t v___y_3670_; 
v_cases_3666_ = lean_ctor_get(v_x_3602_, 0);
lean_inc_ref(v_cases_3666_);
lean_dec_ref_known(v_x_3602_, 1);
v_discr_3667_ = lean_ctor_get(v_cases_3666_, 2);
lean_inc(v_discr_3667_);
v_alts_3668_ = lean_ctor_get(v_cases_3666_, 3);
lean_inc_ref(v_alts_3668_);
lean_dec_ref(v_cases_3666_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_UnreachableBranches_findVarValue___redArg(v_discr_3667_, v_a_3603_, v_a_3604_);
v___y_3669_ = _res.v0;
v___y_3670_ = _res.v1;
}
lean_dec(v_discr_3667_);
if (v___y_3670_ == 0)
{
lean_object* v___x_3671_; size_t v_sz_3672_; size_t v___x_3673_; lean_object* v___y_3674_; uint8_t v___y_3675_; 
v___x_3671_ = lean_box(0);
v_sz_3672_ = lean_array_size(v_alts_3668_);
v___x_3673_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__8(v___y_3669_, v_alts_3668_, v_sz_3672_, v___x_3673_, v___x_3671_, v_a_3603_, v_a_3604_, v_a_3605_, v_a_3606_, v_a_3607_, v_a_3608_);
v___y_3674_ = _res.v0;
v___y_3675_ = _res.v1;
}
lean_dec_ref(v_alts_3668_);
lean_dec(v___y_3669_);
if (v___y_3675_ == 0)
{
uint8_t v_tag_3676_; 
lean_dec(v___y_3674_);
v_tag_3676_ = 0;
struct lean_results_1 _res = {v___x_3671_, v_tag_3676_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_3674_, v___y_3675_};
return _res;
}
}
else
{
uint8_t v_tag_3677_; 
lean_dec_ref(v_alts_3668_);
v_tag_3677_ = 1;
struct lean_results_1 _res = {v___y_3669_, v_tag_3677_};
return _res;
}
}
case 5:
{
lean_object* v_fvarId_3678_; lean_object* v___y_3679_; uint8_t v___y_3680_; 
v_fvarId_3678_ = lean_ctor_get(v_x_3602_, 0);
lean_inc(v_fvarId_3678_);
lean_dec_ref_known(v_x_3602_, 1);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_handleFunVar(v_fvarId_3678_, v_a_3603_, v_a_3604_, v_a_3605_, v_a_3606_, v_a_3607_, v_a_3608_);
v___y_3679_ = _res.v0;
v___y_3680_ = _res.v1;
}
if (v___y_3680_ == 0)
{
lean_object* v___y_3681_; uint8_t v___y_3682_; 
lean_dec(v___y_3679_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_UnreachableBranches_findVarValue___redArg(v_fvarId_3678_, v_a_3603_, v_a_3604_);
v___y_3681_ = _res.v0;
v___y_3682_ = _res.v1;
}
lean_dec(v_fvarId_3678_);
if (v___y_3682_ == 0)
{
return l_Lean_Compiler_LCNF_UnreachableBranches_updateCurrFnSummary___redArg(v___y_3681_, v_a_3603_, v_a_3604_, v_a_3608_);
}
else
{
uint8_t v_tag_3685_; 
v_tag_3685_ = 1;
struct lean_results_1 _res = {v___y_3681_, v_tag_3685_};
return _res;
}
}
else
{
lean_dec(v_fvarId_3678_);
struct lean_results_1 _res = {v___y_3679_, v___y_3680_};
return _res;
}
}
case 6:
{
lean_object* v___x_3686_; uint8_t v_tag_3687_; 
lean_dec_ref_known(v_x_3602_, 1);
v___x_3686_ = lean_box(0);
v_tag_3687_ = 0;
struct lean_results_1 _res = {v___x_3686_, v_tag_3687_};
return _res;
}
default: 
{
lean_object* v_decl_3688_; lean_object* v_k_3689_; 
v_decl_3688_ = lean_ctor_get(v_x_3602_, 0);
lean_inc_ref(v_decl_3688_);
v_k_3689_ = lean_ctor_get(v_x_3602_, 1);
lean_inc_ref(v_k_3689_);
lean_dec_ref(v_x_3602_);
v_decl_3611_ = v_decl_3688_;
v_k_3612_ = v_k_3689_;
v___y_3613_ = v_a_3603_;
v___y_3614_ = v_a_3604_;
v___y_3615_ = v_a_3605_;
v___y_3616_ = v_a_3606_;
v___y_3617_ = v_a_3607_;
v___y_3618_ = v_a_3608_;
goto v___jp_3610_;
}
}
v___jp_3610_:
{
lean_object* v_value_3619_; lean_object* v___y_3620_; uint8_t v___y_3621_; 
v_value_3619_ = lean_ctor_get(v_decl_3611_, 4);
lean_inc_ref(v_value_3619_);
lean_dec_ref(v_decl_3611_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_UnreachableBranches_interpCode(v_value_3619_, v___y_3613_, v___y_3614_, v___y_3615_, v___y_3616_, v___y_3617_, v___y_3618_);
v___y_3620_ = _res.v0;
v___y_3621_ = _res.v1;
}
if (v___y_3621_ == 0)
{
lean_dec(v___y_3620_);
v_x_3602_ = v_k_3612_;
v_a_3603_ = v___y_3613_;
v_a_3604_ = v___y_3614_;
v_a_3605_ = v___y_3615_;
v_a_3606_ = v___y_3616_;
v_a_3607_ = v___y_3617_;
v_a_3608_ = v___y_3618_;
goto _start;
}
else
{
lean_dec_ref(v_k_3612_);
struct lean_results_1 _res = {v___y_3620_, v___y_3621_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_handleFunVar(lean_object* v_var_3690_, lean_object* v_a_3691_, lean_object* v_a_3692_, lean_object* v_a_3693_, lean_object* v_a_3694_, lean_object* v_a_3695_, lean_object* v_a_3696_){
_start:
{
uint8_t v___x_3698_; lean_object* v___y_3699_; uint8_t v___y_3700_; 
v___x_3698_ = 0;
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_findFunDecl_x3f___redArg(v___x_3698_, v_var_3690_, v_a_3694_);
v___y_3699_ = _res.v0;
v___y_3700_ = _res.v1;
}
if (v___y_3700_ == 0)
{
if (lean_obj_tag(v___y_3699_) == 1)
{
lean_object* v_val_3701_; lean_object* v_params_3702_; lean_object* v_value_3703_; lean_object* v___y_3704_; uint8_t v___y_3705_; 
v_val_3701_ = lean_ctor_get(v___y_3699_, 0);
lean_inc(v_val_3701_);
lean_dec_ref_known(v___y_3699_, 1);
v_params_3702_ = lean_ctor_get(v_val_3701_, 2);
lean_inc_ref(v_params_3702_);
v_value_3703_ = lean_ctor_get(v_val_3701_, 4);
lean_inc_ref(v_value_3703_);
lean_dec(v_val_3701_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_UnreachableBranches_updateFunDeclParamsTop(v_params_3702_, v_a_3691_, v_a_3692_, v_a_3693_, v_a_3694_, v_a_3695_, v_a_3696_);
v___y_3704_ = _res.v0;
v___y_3705_ = _res.v1;
}
lean_dec_ref(v_params_3702_);
if (v___y_3705_ == 0)
{
uint8_t v___x_3706_; 
v___x_3706_ = lean_unbox(v___y_3704_);
lean_dec(v___y_3704_);
if (v___x_3706_ == 0)
{
lean_object* v___x_3707_; uint8_t v_tag_3708_; 
lean_dec_ref(v_value_3703_);
v___x_3707_ = lean_box(0);
v_tag_3708_ = 0;
struct lean_results_1 _res = {v___x_3707_, v_tag_3708_};
return _res;
}
else
{
lean_object* v___y_3709_; uint8_t v___y_3710_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_resetNestedFunDeclParams(v_value_3703_, v_a_3691_, v_a_3692_, v_a_3693_, v_a_3694_, v_a_3695_, v_a_3696_);
v___y_3709_ = _res.v0;
v___y_3710_ = _res.v1;
}
if (v___y_3710_ == 0)
{
lean_dec(v___y_3709_);
return l_Lean_Compiler_LCNF_UnreachableBranches_interpCode(v_value_3703_, v_a_3691_, v_a_3692_, v_a_3693_, v_a_3694_, v_a_3695_, v_a_3696_);
}
else
{
lean_dec_ref(v_value_3703_);
struct lean_results_1 _res = {v___y_3709_, v___y_3710_};
return _res;
}
}
}
else
{
uint8_t v_tag_3713_; 
lean_dec_ref(v_value_3703_);
v_tag_3713_ = 1;
struct lean_results_1 _res = {v___y_3704_, v_tag_3713_};
return _res;
}
}
else
{
lean_object* v___x_3714_; uint8_t v_tag_3715_; 
lean_dec(v___y_3699_);
v___x_3714_ = lean_box(0);
v_tag_3715_ = 0;
struct lean_results_1 _res = {v___x_3714_, v_tag_3715_};
return _res;
}
}
else
{
uint8_t v_tag_3716_; 
v_tag_3716_ = 1;
struct lean_results_1 _res = {v___y_3699_, v_tag_3716_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_handleFunArg(lean_object* v_arg_3717_, lean_object* v_a_3718_, lean_object* v_a_3719_, lean_object* v_a_3720_, lean_object* v_a_3721_, lean_object* v_a_3722_, lean_object* v_a_3723_){
_start:
{
if (lean_obj_tag(v_arg_3717_) == 1)
{
lean_object* v_fvarId_3725_; 
v_fvarId_3725_ = lean_ctor_get(v_arg_3717_, 0);
return l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_handleFunVar(v_fvarId_3725_, v_a_3718_, v_a_3719_, v_a_3720_, v_a_3721_, v_a_3722_, v_a_3723_);
}
else
{
lean_object* v___x_3728_; uint8_t v_tag_3729_; 
v___x_3728_ = lean_box(0);
v_tag_3729_ = 0;
struct lean_results_1 _res = {v___x_3728_, v_tag_3729_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_handleFunArg___boxed(lean_object* v_arg_3730_, lean_object* v_a_3731_, lean_object* v_a_3732_, lean_object* v_a_3733_, lean_object* v_a_3734_, lean_object* v_a_3735_, lean_object* v_a_3736_, lean_object* v_a_3737_){
_start:
{
lean_object* v_res_3738_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_handleFunArg(v_arg_3730_, v_a_3731_, v_a_3732_, v_a_3733_, v_a_3734_, v_a_3735_, v_a_3736_);
v_res_3738_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3738_, 0, _res.v0);
}
lean_dec(v_a_3736_);
lean_dec_ref(v_a_3735_);
lean_dec(v_a_3734_);
lean_dec_ref(v_a_3733_);
lean_dec(v_a_3732_);
lean_dec_ref(v_a_3731_);
lean_dec(v_arg_3730_);
return v_res_3738_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__2___boxed(lean_object* v_as_3739_, lean_object* v_i_3740_, lean_object* v_stop_3741_, lean_object* v_b_3742_, lean_object* v___y_3743_, lean_object* v___y_3744_, lean_object* v___y_3745_, lean_object* v___y_3746_, lean_object* v___y_3747_, lean_object* v___y_3748_, lean_object* v___y_3749_){
_start:
{
size_t v_i_boxed_3750_; size_t v_stop_boxed_3751_; lean_object* v_res_3752_; 
v_i_boxed_3750_ = lean_unbox_usize(v_i_3740_);
lean_dec(v_i_3740_);
v_stop_boxed_3751_ = lean_unbox_usize(v_stop_3741_);
lean_dec(v_stop_3741_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__2(v_as_3739_, v_i_boxed_3750_, v_stop_boxed_3751_, v_b_3742_, v___y_3743_, v___y_3744_, v___y_3745_, v___y_3746_, v___y_3747_, v___y_3748_);
v_res_3752_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3752_, 0, _res.v0);
}
lean_dec(v___y_3748_);
lean_dec_ref(v___y_3747_);
lean_dec(v___y_3746_);
lean_dec_ref(v___y_3745_);
lean_dec(v___y_3744_);
lean_dec_ref(v___y_3743_);
lean_dec_ref(v_as_3739_);
return v_res_3752_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpFunCall___boxed(lean_object* v_funDecl_3753_, lean_object* v_args_3754_, lean_object* v_a_3755_, lean_object* v_a_3756_, lean_object* v_a_3757_, lean_object* v_a_3758_, lean_object* v_a_3759_, lean_object* v_a_3760_, lean_object* v_a_3761_){
_start:
{
lean_object* v_res_3762_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpFunCall(v_funDecl_3753_, v_args_3754_, v_a_3755_, v_a_3756_, v_a_3757_, v_a_3758_, v_a_3759_, v_a_3760_);
v_res_3762_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3762_, 0, _res.v0);
}
lean_dec(v_a_3760_);
lean_dec_ref(v_a_3759_);
lean_dec(v_a_3758_);
lean_dec_ref(v_a_3757_);
lean_dec(v_a_3756_);
lean_dec_ref(v_a_3755_);
return v_res_3762_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_handleFunVar___boxed(lean_object* v_var_3763_, lean_object* v_a_3764_, lean_object* v_a_3765_, lean_object* v_a_3766_, lean_object* v_a_3767_, lean_object* v_a_3768_, lean_object* v_a_3769_, lean_object* v_a_3770_){
_start:
{
lean_object* v_res_3771_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_handleFunVar(v_var_3763_, v_a_3764_, v_a_3765_, v_a_3766_, v_a_3767_, v_a_3768_, v_a_3769_);
v_res_3771_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3771_, 0, _res.v0);
}
lean_dec(v_a_3769_);
lean_dec_ref(v_a_3768_);
lean_dec(v_a_3767_);
lean_dec_ref(v_a_3766_);
lean_dec(v_a_3765_);
lean_dec_ref(v_a_3764_);
lean_dec(v_var_3763_);
return v_res_3771_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__8___boxed(lean_object* v_a_3772_, lean_object* v_as_3773_, lean_object* v_sz_3774_, lean_object* v_i_3775_, lean_object* v_b_3776_, lean_object* v___y_3777_, lean_object* v___y_3778_, lean_object* v___y_3779_, lean_object* v___y_3780_, lean_object* v___y_3781_, lean_object* v___y_3782_, lean_object* v___y_3783_){
_start:
{
size_t v_sz_boxed_3784_; size_t v_i_boxed_3785_; lean_object* v_res_3786_; 
v_sz_boxed_3784_ = lean_unbox_usize(v_sz_3774_);
lean_dec(v_sz_3774_);
v_i_boxed_3785_ = lean_unbox_usize(v_i_3775_);
lean_dec(v_i_3775_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__8(v_a_3772_, v_as_3773_, v_sz_boxed_3784_, v_i_boxed_3785_, v_b_3776_, v___y_3777_, v___y_3778_, v___y_3779_, v___y_3780_, v___y_3781_, v___y_3782_);
v_res_3786_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3786_, 0, _res.v0);
}
lean_dec(v___y_3782_);
lean_dec_ref(v___y_3781_);
lean_dec(v___y_3780_);
lean_dec_ref(v___y_3779_);
lean_dec(v___y_3778_);
lean_dec_ref(v___y_3777_);
lean_dec_ref(v_as_3773_);
lean_dec(v_a_3772_);
return v_res_3786_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_interpCode___boxed(lean_object* v_x_3787_, lean_object* v_a_3788_, lean_object* v_a_3789_, lean_object* v_a_3790_, lean_object* v_a_3791_, lean_object* v_a_3792_, lean_object* v_a_3793_, lean_object* v_a_3794_){
_start:
{
lean_object* v_res_3795_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_UnreachableBranches_interpCode(v_x_3787_, v_a_3788_, v_a_3789_, v_a_3790_, v_a_3791_, v_a_3792_, v_a_3793_);
v_res_3795_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3795_, 0, _res.v0);
}
lean_dec(v_a_3793_);
lean_dec_ref(v_a_3792_);
lean_dec(v_a_3791_);
lean_dec_ref(v_a_3790_);
lean_dec(v_a_3789_);
lean_dec_ref(v_a_3788_);
return v_res_3795_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue___boxed(lean_object* v_letVal_3796_, lean_object* v_a_3797_, lean_object* v_a_3798_, lean_object* v_a_3799_, lean_object* v_a_3800_, lean_object* v_a_3801_, lean_object* v_a_3802_, lean_object* v_a_3803_){
_start:
{
lean_object* v_res_3804_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue(v_letVal_3796_, v_a_3797_, v_a_3798_, v_a_3799_, v_a_3800_, v_a_3801_, v_a_3802_);
v_res_3804_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3804_, 0, _res.v0);
}
lean_dec(v_a_3802_);
lean_dec_ref(v_a_3801_);
lean_dec(v_a_3800_);
lean_dec_ref(v_a_3799_);
lean_dec(v_a_3798_);
lean_dec_ref(v_a_3797_);
return v_res_3804_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__0(lean_object* v_inst_3805_, lean_object* v_R_3806_, lean_object* v_a_3807_, lean_object* v_b_3808_){
_start:
{
lean_object* v___x_3809_; 
v___x_3809_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__0___redArg(v_a_3807_, v_b_3808_);
return v___x_3809_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__1(size_t v_sz_3810_, size_t v_i_3811_, lean_object* v_bs_3812_, lean_object* v___y_3813_, lean_object* v___y_3814_, lean_object* v___y_3815_, lean_object* v___y_3816_, lean_object* v___y_3817_, lean_object* v___y_3818_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__1___redArg(v_sz_3810_, v_i_3811_, v_bs_3812_, v___y_3813_, v___y_3814_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__1___boxed(lean_object* v_sz_3822_, lean_object* v_i_3823_, lean_object* v_bs_3824_, lean_object* v___y_3825_, lean_object* v___y_3826_, lean_object* v___y_3827_, lean_object* v___y_3828_, lean_object* v___y_3829_, lean_object* v___y_3830_, lean_object* v___y_3831_){
_start:
{
size_t v_sz_boxed_3832_; size_t v_i_boxed_3833_; lean_object* v_res_3834_; 
v_sz_boxed_3832_ = lean_unbox_usize(v_sz_3822_);
lean_dec(v_sz_3822_);
v_i_boxed_3833_ = lean_unbox_usize(v_i_3823_);
lean_dec(v_i_3823_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_interpCode_interpLetValue_spec__1(v_sz_boxed_3832_, v_i_boxed_3833_, v_bs_3824_, v___y_3825_, v___y_3826_, v___y_3827_, v___y_3828_, v___y_3829_, v___y_3830_);
v_res_3834_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3834_, 0, _res.v0);
}
lean_dec(v___y_3830_);
lean_dec_ref(v___y_3829_);
lean_dec(v___y_3828_);
lean_dec_ref(v___y_3827_);
lean_dec(v___y_3826_);
lean_dec_ref(v___y_3825_);
return v_res_3834_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__6(lean_object* v_as_3835_, size_t v_i_3836_, size_t v_stop_3837_, lean_object* v_b_3838_, lean_object* v___y_3839_, lean_object* v___y_3840_, lean_object* v___y_3841_, lean_object* v___y_3842_, lean_object* v___y_3843_, lean_object* v___y_3844_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__6___redArg(v_as_3835_, v_i_3836_, v_stop_3837_, v_b_3838_, v___y_3839_, v___y_3840_, v___y_3844_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__6___boxed(lean_object* v_as_3848_, lean_object* v_i_3849_, lean_object* v_stop_3850_, lean_object* v_b_3851_, lean_object* v___y_3852_, lean_object* v___y_3853_, lean_object* v___y_3854_, lean_object* v___y_3855_, lean_object* v___y_3856_, lean_object* v___y_3857_, lean_object* v___y_3858_){
_start:
{
size_t v_i_boxed_3859_; size_t v_stop_boxed_3860_; lean_object* v_res_3861_; 
v_i_boxed_3859_ = lean_unbox_usize(v_i_3849_);
lean_dec(v_i_3849_);
v_stop_boxed_3860_ = lean_unbox_usize(v_stop_3850_);
lean_dec(v_stop_3850_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__6(v_as_3848_, v_i_boxed_3859_, v_stop_boxed_3860_, v_b_3851_, v___y_3852_, v___y_3853_, v___y_3854_, v___y_3855_, v___y_3856_, v___y_3857_);
v_res_3861_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3861_, 0, _res.v0);
}
lean_dec(v___y_3857_);
lean_dec_ref(v___y_3856_);
lean_dec(v___y_3855_);
lean_dec_ref(v___y_3854_);
lean_dec(v___y_3853_);
lean_dec_ref(v___y_3852_);
lean_dec_ref(v_as_3848_);
return v_res_3861_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__7(lean_object* v_as_3862_, size_t v_i_3863_, size_t v_stop_3864_, lean_object* v_b_3865_, lean_object* v___y_3866_, lean_object* v___y_3867_, lean_object* v___y_3868_, lean_object* v___y_3869_, lean_object* v___y_3870_, lean_object* v___y_3871_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__7___redArg(v_as_3862_, v_i_3863_, v_stop_3864_, v_b_3865_, v___y_3866_, v___y_3867_, v___y_3871_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__7___boxed(lean_object* v_as_3875_, lean_object* v_i_3876_, lean_object* v_stop_3877_, lean_object* v_b_3878_, lean_object* v___y_3879_, lean_object* v___y_3880_, lean_object* v___y_3881_, lean_object* v___y_3882_, lean_object* v___y_3883_, lean_object* v___y_3884_, lean_object* v___y_3885_){
_start:
{
size_t v_i_boxed_3886_; size_t v_stop_boxed_3887_; lean_object* v_res_3888_; 
v_i_boxed_3886_ = lean_unbox_usize(v_i_3876_);
lean_dec(v_i_3876_);
v_stop_boxed_3887_ = lean_unbox_usize(v_stop_3877_);
lean_dec(v_stop_3877_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__7(v_as_3875_, v_i_boxed_3886_, v_stop_boxed_3887_, v_b_3878_, v___y_3879_, v___y_3880_, v___y_3881_, v___y_3882_, v___y_3883_, v___y_3884_);
v_res_3888_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3888_, 0, _res.v0);
}
lean_dec(v___y_3884_);
lean_dec_ref(v___y_3883_);
lean_dec(v___y_3882_);
lean_dec_ref(v___y_3881_);
lean_dec(v___y_3880_);
lean_dec_ref(v___y_3879_);
lean_dec_ref(v_as_3875_);
return v_res_3888_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_3889_; lean_object* v___x_3890_; lean_object* v___x_3891_; 
v___x_3889_ = lean_unsigned_to_nat(32u);
v___x_3890_ = lean_mk_empty_array_with_capacity(v___x_3889_);
v___x_3891_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3891_, 0, v___x_3890_);
return v___x_3891_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0___redArg___closed__1(void){
_start:
{
size_t v___x_3892_; lean_object* v___x_3893_; lean_object* v___x_3894_; lean_object* v___x_3895_; lean_object* v___x_3896_; lean_object* v___x_3897_; 
v___x_3892_ = ((size_t)5ULL);
v___x_3893_ = lean_unsigned_to_nat(0u);
v___x_3894_ = lean_unsigned_to_nat(32u);
v___x_3895_ = lean_mk_empty_array_with_capacity(v___x_3894_);
v___x_3896_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0___redArg___closed__0, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0___redArg___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0___redArg___closed__0);
v___x_3897_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_3897_, 0, v___x_3896_);
lean_ctor_set(v___x_3897_, 1, v___x_3895_);
lean_ctor_set(v___x_3897_, 2, v___x_3893_);
lean_ctor_set(v___x_3897_, 3, v___x_3893_);
lean_ctor_set_usize(v___x_3897_, 4, v___x_3892_);
return v___x_3897_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0___redArg(lean_object* v___y_3898_){
_start:
{
lean_object* v___x_3900_; lean_object* v_traceState_3901_; lean_object* v_traces_3902_; lean_object* v___x_3903_; lean_object* v_traceState_3904_; lean_object* v_env_3905_; lean_object* v_nextMacroScope_3906_; lean_object* v_ngen_3907_; lean_object* v_auxDeclNGen_3908_; lean_object* v_cache_3909_; lean_object* v_recordedDeps_3910_; lean_object* v_messages_3911_; lean_object* v_infoState_3912_; lean_object* v_snapshotTasks_3913_; lean_object* v___x_3915_; uint8_t v_isShared_3916_; uint8_t v_isSharedCheck_3932_; 
v___x_3900_ = lean_st_ref_get(v___y_3898_);
v_traceState_3901_ = lean_ctor_get(v___x_3900_, 4);
lean_inc_ref(v_traceState_3901_);
lean_dec(v___x_3900_);
v_traces_3902_ = lean_ctor_get(v_traceState_3901_, 0);
lean_inc_ref(v_traces_3902_);
lean_dec_ref(v_traceState_3901_);
v___x_3903_ = lean_st_ref_take(v___y_3898_);
v_traceState_3904_ = lean_ctor_get(v___x_3903_, 4);
v_env_3905_ = lean_ctor_get(v___x_3903_, 0);
v_nextMacroScope_3906_ = lean_ctor_get(v___x_3903_, 1);
v_ngen_3907_ = lean_ctor_get(v___x_3903_, 2);
v_auxDeclNGen_3908_ = lean_ctor_get(v___x_3903_, 3);
v_cache_3909_ = lean_ctor_get(v___x_3903_, 5);
v_recordedDeps_3910_ = lean_ctor_get(v___x_3903_, 6);
v_messages_3911_ = lean_ctor_get(v___x_3903_, 7);
v_infoState_3912_ = lean_ctor_get(v___x_3903_, 8);
v_snapshotTasks_3913_ = lean_ctor_get(v___x_3903_, 9);
v_isSharedCheck_3932_ = !lean_is_exclusive(v___x_3903_);
if (v_isSharedCheck_3932_ == 0)
{
v___x_3915_ = v___x_3903_;
v_isShared_3916_ = v_isSharedCheck_3932_;
goto v_resetjp_3914_;
}
else
{
lean_inc(v_snapshotTasks_3913_);
lean_inc(v_infoState_3912_);
lean_inc(v_messages_3911_);
lean_inc(v_recordedDeps_3910_);
lean_inc(v_cache_3909_);
lean_inc(v_traceState_3904_);
lean_inc(v_auxDeclNGen_3908_);
lean_inc(v_ngen_3907_);
lean_inc(v_nextMacroScope_3906_);
lean_inc(v_env_3905_);
lean_dec(v___x_3903_);
v___x_3915_ = lean_box(0);
v_isShared_3916_ = v_isSharedCheck_3932_;
goto v_resetjp_3914_;
}
v_resetjp_3914_:
{
uint64_t v_tid_3917_; lean_object* v___x_3919_; uint8_t v_isShared_3920_; uint8_t v_isSharedCheck_3930_; 
v_tid_3917_ = lean_ctor_get_uint64(v_traceState_3904_, sizeof(void*)*1);
v_isSharedCheck_3930_ = !lean_is_exclusive(v_traceState_3904_);
if (v_isSharedCheck_3930_ == 0)
{
lean_object* v_unused_3931_; 
v_unused_3931_ = lean_ctor_get(v_traceState_3904_, 0);
lean_dec(v_unused_3931_);
v___x_3919_ = v_traceState_3904_;
v_isShared_3920_ = v_isSharedCheck_3930_;
goto v_resetjp_3918_;
}
else
{
lean_dec(v_traceState_3904_);
v___x_3919_ = lean_box(0);
v_isShared_3920_ = v_isSharedCheck_3930_;
goto v_resetjp_3918_;
}
v_resetjp_3918_:
{
lean_object* v___x_3921_; lean_object* v___x_3923_; 
v___x_3921_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0___redArg___closed__1);
if (v_isShared_3920_ == 0)
{
lean_ctor_set(v___x_3919_, 0, v___x_3921_);
v___x_3923_ = v___x_3919_;
goto v_reusejp_3922_;
}
else
{
lean_object* v_reuseFailAlloc_3929_; 
v_reuseFailAlloc_3929_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_3929_, 0, v___x_3921_);
lean_ctor_set_uint64(v_reuseFailAlloc_3929_, sizeof(void*)*1, v_tid_3917_);
v___x_3923_ = v_reuseFailAlloc_3929_;
goto v_reusejp_3922_;
}
v_reusejp_3922_:
{
lean_object* v___x_3925_; 
if (v_isShared_3916_ == 0)
{
lean_ctor_set(v___x_3915_, 4, v___x_3923_);
v___x_3925_ = v___x_3915_;
goto v_reusejp_3924_;
}
else
{
lean_object* v_reuseFailAlloc_3928_; 
v_reuseFailAlloc_3928_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3928_, 0, v_env_3905_);
lean_ctor_set(v_reuseFailAlloc_3928_, 1, v_nextMacroScope_3906_);
lean_ctor_set(v_reuseFailAlloc_3928_, 2, v_ngen_3907_);
lean_ctor_set(v_reuseFailAlloc_3928_, 3, v_auxDeclNGen_3908_);
lean_ctor_set(v_reuseFailAlloc_3928_, 4, v___x_3923_);
lean_ctor_set(v_reuseFailAlloc_3928_, 5, v_cache_3909_);
lean_ctor_set(v_reuseFailAlloc_3928_, 6, v_recordedDeps_3910_);
lean_ctor_set(v_reuseFailAlloc_3928_, 7, v_messages_3911_);
lean_ctor_set(v_reuseFailAlloc_3928_, 8, v_infoState_3912_);
lean_ctor_set(v_reuseFailAlloc_3928_, 9, v_snapshotTasks_3913_);
v___x_3925_ = v_reuseFailAlloc_3928_;
goto v_reusejp_3924_;
}
v_reusejp_3924_:
{
lean_object* v___x_3926_; uint8_t v_tag_3927_; 
v___x_3926_ = lean_st_ref_put(v___y_3898_, v___x_3925_);
v_tag_3927_ = 0;
struct lean_results_1 _res = {v_traces_3902_, v_tag_3927_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0___redArg___boxed(lean_object* v___y_3933_, lean_object* v___y_3934_){
_start:
{
lean_object* v_res_3935_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0___redArg(v___y_3933_);
v_res_3935_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3935_, 0, _res.v0);
}
lean_dec(v___y_3933_);
return v_res_3935_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0(lean_object* v___y_3936_, lean_object* v___y_3937_, lean_object* v___y_3938_, lean_object* v___y_3939_, lean_object* v___y_3940_, lean_object* v___y_3941_){
_start:
{
return l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0___redArg(v___y_3941_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0___boxed(lean_object* v___y_3945_, lean_object* v___y_3946_, lean_object* v___y_3947_, lean_object* v___y_3948_, lean_object* v___y_3949_, lean_object* v___y_3950_, lean_object* v___y_3951_){
_start:
{
lean_object* v_res_3952_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0(v___y_3945_, v___y_3946_, v___y_3947_, v___y_3948_, v___y_3949_, v___y_3950_);
v_res_3952_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3952_, 0, _res.v0);
}
lean_dec(v___y_3950_);
lean_dec_ref(v___y_3949_);
lean_dec(v___y_3948_);
lean_dec_ref(v___y_3947_);
lean_dec(v___y_3946_);
lean_dec_ref(v___y_3945_);
return v_res_3952_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__1(lean_object* v_opts_3953_, lean_object* v_opt_3954_){
_start:
{
lean_object* v_name_3955_; lean_object* v_defValue_3956_; lean_object* v_map_3957_; lean_object* v___x_3958_; 
v_name_3955_ = lean_ctor_get(v_opt_3954_, 0);
v_defValue_3956_ = lean_ctor_get(v_opt_3954_, 1);
v_map_3957_ = lean_ctor_get(v_opts_3953_, 0);
v___x_3958_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_3957_, v_name_3955_);
if (!lean_is_scalar(v___x_3958_))
{
lean_object* v_val_3960_; 
v_val_3960_ = lean_ctor_get(v___x_3958_, 0);
lean_inc(v_val_3960_);
lean_dec_ref_known(v___x_3958_, 1);
if (lean_obj_tag(v_val_3960_) == 1)
{
uint8_t v_v_3961_; 
v_v_3961_ = lean_ctor_get_uint8(v_val_3960_, 0);
lean_dec_ref_known(v_val_3960_, 0);
return v_v_3961_;
}
else
{
uint8_t v___x_3962_; 
lean_dec(v_val_3960_);
v___x_3962_ = lean_unbox(v_defValue_3956_);
return v___x_3962_;
}
}
else
{
uint8_t v___x_3959_; 
v___x_3959_ = lean_unbox(v_defValue_3956_);
return v___x_3959_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__1___boxed(lean_object* v_opts_3963_, lean_object* v_opt_3964_){
_start:
{
uint8_t v_res_3965_; lean_object* v_r_3966_; 
v_res_3965_ = l_Lean_Option_get___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__1(v_opts_3963_, v_opt_3964_);
lean_dec_ref(v_opt_3964_);
lean_dec_ref(v_opts_3963_);
v_r_3966_ = lean_box(v_res_3965_);
return v_r_3966_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_3968_; lean_object* v___x_3969_; 
v___x_3968_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___lam__0___closed__0));
v___x_3969_ = l_Lean_stringToMessageData(v___x_3968_);
return v___x_3969_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___lam__0(lean_object* v_name_3970_, lean_object* v_x_3971_, lean_object* v___y_3972_, lean_object* v___y_3973_, lean_object* v___y_3974_, lean_object* v___y_3975_, lean_object* v___y_3976_, lean_object* v___y_3977_){
_start:
{
lean_object* v___x_3979_; lean_object* v___x_3980_; lean_object* v___x_3981_; uint8_t v_tag_3982_; 
v___x_3979_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___lam__0___closed__1, &l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___lam__0___closed__1_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___lam__0___closed__1);
v___x_3980_ = l_Lean_MessageData_ofName(v_name_3970_);
v___x_3981_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3981_, 0, v___x_3979_);
lean_ctor_set(v___x_3981_, 1, v___x_3980_);
v_tag_3982_ = 0;
struct lean_results_1 _res = {v___x_3981_, v_tag_3982_};
return _res;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___lam__0___boxed(lean_object* v_name_3983_, lean_object* v_x_3984_, lean_object* v___y_3985_, lean_object* v___y_3986_, lean_object* v___y_3987_, lean_object* v___y_3988_, lean_object* v___y_3989_, lean_object* v___y_3990_, lean_object* v___y_3991_){
_start:
{
lean_object* v_res_3992_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___lam__0(v_name_3983_, v_x_3984_, v___y_3985_, v___y_3986_, v___y_3987_, v___y_3988_, v___y_3989_, v___y_3990_);
v_res_3992_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3992_, 0, _res.v0);
}
lean_dec(v___y_3990_);
lean_dec_ref(v___y_3989_);
lean_dec(v___y_3988_);
lean_dec_ref(v___y_3987_);
lean_dec(v___y_3986_);
lean_dec_ref(v___y_3985_);
lean_dec_ref(v_x_3984_);
return v_res_3992_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__5(lean_object* v_opts_3993_, lean_object* v_opt_3994_){
_start:
{
lean_object* v_name_3995_; lean_object* v_defValue_3996_; lean_object* v_map_3997_; lean_object* v___x_3998_; 
v_name_3995_ = lean_ctor_get(v_opt_3994_, 0);
v_defValue_3996_ = lean_ctor_get(v_opt_3994_, 1);
v_map_3997_ = lean_ctor_get(v_opts_3993_, 0);
v___x_3998_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_3997_, v_name_3995_);
if (!lean_is_scalar(v___x_3998_))
{
lean_object* v_val_3999_; 
v_val_3999_ = lean_ctor_get(v___x_3998_, 0);
lean_inc(v_val_3999_);
lean_dec_ref_known(v___x_3998_, 1);
if (lean_obj_tag(v_val_3999_) == 3)
{
lean_object* v_v_4000_; 
v_v_4000_ = lean_ctor_get(v_val_3999_, 0);
lean_inc(v_v_4000_);
lean_dec_ref_known(v_val_3999_, 1);
return v_v_4000_;
}
else
{
lean_dec(v_val_3999_);
lean_inc(v_defValue_3996_);
return v_defValue_3996_;
}
}
else
{
lean_inc(v_defValue_3996_);
return v_defValue_3996_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__5___boxed(lean_object* v_opts_4001_, lean_object* v_opt_4002_){
_start:
{
lean_object* v_res_4003_; 
v_res_4003_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__5(v_opts_4001_, v_opt_4002_);
lean_dec_ref(v_opt_4002_);
lean_dec_ref(v_opts_4001_);
return v_res_4003_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__4(lean_object* v_e_4004_){
_start:
{
if (lean_ptr_tag(v_e_4004_) == 0)
{
uint8_t v___x_4005_; 
v___x_4005_ = 2;
return v___x_4005_;
}
else
{
uint8_t v___x_4006_; 
v___x_4006_ = 0;
return v___x_4006_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__4___boxed(lean_object* v_e_4007_){
_start:
{
uint8_t v_res_4008_; lean_object* v_r_4009_; 
v_res_4008_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__4(v_e_4007_);
lean_dec_ref(v_e_4007_);
v_r_4009_ = lean_box(v_res_4008_);
return v_r_4009_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__3___redArg(lean_object* v_x_4010_){
_start:
{
if (lean_ptr_tag(v_x_4010_) == 0)
{
lean_object* v_a_4012_; uint8_t v_tag_4013_; 
v_a_4012_ = lean_ctor_get(v_x_4010_, 0);
v_tag_4013_ = 1;
lean_inc(v_a_4012_);
struct lean_results_1 _res = {v_a_4012_, v_tag_4013_};
return _res;
}
else
{
lean_object* v_a_4014_; uint8_t v_tag_4015_; 
v_a_4014_ = lean_ctor_get(v_x_4010_, 0);
v_tag_4015_ = 0;
lean_inc(v_a_4014_);
struct lean_results_1 _res = {v_a_4014_, v_tag_4015_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__3___redArg___boxed(lean_object* v_x_4016_, lean_object* v___y_4017_){
_start:
{
lean_object* v_res_4018_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__3___redArg(v_x_4016_);
v_res_4018_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4018_, 0, _res.v0);
}
lean_dec_ref(v_x_4016_);
return v_res_4018_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2_spec__3(size_t v_sz_4019_, size_t v_i_4020_, lean_object* v_bs_4021_){
_start:
{
uint8_t v___x_4022_; 
v___x_4022_ = lean_usize_dec_lt(v_i_4020_, v_sz_4019_);
if (v___x_4022_ == 0)
{
return v_bs_4021_;
}
else
{
lean_object* v_v_4023_; lean_object* v_msg_4024_; lean_object* v___x_4025_; lean_object* v_bs_x27_4026_; size_t v___x_4027_; size_t v___x_4028_; lean_object* v___x_4029_; 
v_v_4023_ = lean_array_uget_borrowed(v_bs_4021_, v_i_4020_);
v_msg_4024_ = lean_ctor_get(v_v_4023_, 1);
lean_inc_ref(v_msg_4024_);
v___x_4025_ = lean_unsigned_to_nat(0u);
v_bs_x27_4026_ = lean_array_uset(v_bs_4021_, v_i_4020_, v___x_4025_);
v___x_4027_ = ((size_t)1ULL);
v___x_4028_ = lean_usize_add(v_i_4020_, v___x_4027_);
v___x_4029_ = lean_array_uset(v_bs_x27_4026_, v_i_4020_, v_msg_4024_);
v_i_4020_ = v___x_4028_;
v_bs_4021_ = v___x_4029_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2_spec__3___boxed(lean_object* v_sz_4031_, lean_object* v_i_4032_, lean_object* v_bs_4033_){
_start:
{
size_t v_sz_boxed_4034_; size_t v_i_boxed_4035_; lean_object* v_res_4036_; 
v_sz_boxed_4034_ = lean_unbox_usize(v_sz_4031_);
lean_dec(v_sz_4031_);
v_i_boxed_4035_ = lean_unbox_usize(v_i_4032_);
lean_dec(v_i_4032_);
v_res_4036_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2_spec__3(v_sz_boxed_4034_, v_i_boxed_4035_, v_bs_4033_);
return v_res_4036_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_4037_; lean_object* v___x_4038_; 
v___x_4037_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__4___closed__0_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__4___closed__0_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__4___closed__0_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_);
v___x_4038_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4038_, 0, v___x_4037_);
return v___x_4038_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg___closed__1(void){
_start:
{
lean_object* v___x_4039_; lean_object* v___x_4040_; lean_object* v___x_4041_; 
v___x_4039_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg___closed__0, &l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg___closed__0);
v___x_4040_ = lean_unsigned_to_nat(0u);
v___x_4041_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_4041_, 0, v___x_4040_);
lean_ctor_set(v___x_4041_, 1, v___x_4040_);
lean_ctor_set(v___x_4041_, 2, v___x_4040_);
lean_ctor_set(v___x_4041_, 3, v___x_4040_);
lean_ctor_set(v___x_4041_, 4, v___x_4039_);
lean_ctor_set(v___x_4041_, 5, v___x_4039_);
lean_ctor_set(v___x_4041_, 6, v___x_4039_);
lean_ctor_set(v___x_4041_, 7, v___x_4039_);
lean_ctor_set(v___x_4041_, 8, v___x_4039_);
lean_ctor_set(v___x_4041_, 9, v___x_4039_);
lean_ctor_set(v___x_4041_, 10, v___x_4039_);
return v___x_4041_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg(lean_object* v_oldTraces_4042_, lean_object* v_data_4043_, lean_object* v_ref_4044_, lean_object* v_msg_4045_, lean_object* v___y_4046_, lean_object* v___y_4047_, lean_object* v___y_4048_, lean_object* v___y_4049_){
_start:
{
lean_object* v_toCold_4051_; lean_object* v_currRecDepth_4052_; lean_object* v_ref_4053_; uint16_t v_optionFlags_4054_; uint8_t v_suppressElabErrors_4055_; uint8_t v_checkDeprecated_4056_; uint8_t v_isRecordingDeps_4057_; lean_object* v_ref_4058_; lean_object* v___x_4059_; lean_object* v___x_4060_; lean_object* v_traceState_4061_; lean_object* v_traces_4062_; lean_object* v___x_4063_; size_t v_sz_4064_; size_t v___x_4065_; lean_object* v___x_4066_; lean_object* v_msg_4067_; lean_object* v___x_4068_; lean_object* v_env_4069_; lean_object* v___x_4070_; lean_object* v___y_4071_; uint8_t v___y_4072_; 
v_toCold_4051_ = lean_ctor_get(v___y_4048_, 0);
v_currRecDepth_4052_ = lean_ctor_get(v___y_4048_, 1);
v_ref_4053_ = lean_ctor_get(v___y_4048_, 2);
v_optionFlags_4054_ = lean_ctor_get_uint16(v___y_4048_, sizeof(void*)*3);
v_suppressElabErrors_4055_ = lean_ctor_get_uint8(v___y_4048_, sizeof(void*)*3 + 2);
v_checkDeprecated_4056_ = lean_ctor_get_uint8(v___y_4048_, sizeof(void*)*3 + 3);
v_isRecordingDeps_4057_ = lean_ctor_get_uint8(v___y_4048_, sizeof(void*)*3 + 4);
v_ref_4058_ = l_Lean_replaceRef(v_ref_4044_, v_ref_4053_);
lean_inc(v_currRecDepth_4052_);
lean_inc_ref(v_toCold_4051_);
v___x_4059_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_4059_, 0, v_toCold_4051_);
lean_ctor_set(v___x_4059_, 1, v_currRecDepth_4052_);
lean_ctor_set(v___x_4059_, 2, v_ref_4058_);
lean_ctor_set_uint16(v___x_4059_, sizeof(void*)*3, v_optionFlags_4054_);
lean_ctor_set_uint8(v___x_4059_, sizeof(void*)*3 + 2, v_suppressElabErrors_4055_);
lean_ctor_set_uint8(v___x_4059_, sizeof(void*)*3 + 3, v_checkDeprecated_4056_);
lean_ctor_set_uint8(v___x_4059_, sizeof(void*)*3 + 4, v_isRecordingDeps_4057_);
v___x_4060_ = lean_st_ref_get(v___y_4049_);
v_traceState_4061_ = lean_ctor_get(v___x_4060_, 4);
lean_inc_ref(v_traceState_4061_);
lean_dec(v___x_4060_);
v_traces_4062_ = lean_ctor_get(v_traceState_4061_, 0);
lean_inc_ref(v_traces_4062_);
lean_dec_ref(v_traceState_4061_);
v___x_4063_ = l_Lean_PersistentArray_toArray___redArg(v_traces_4062_);
lean_dec_ref(v_traces_4062_);
v_sz_4064_ = lean_array_size(v___x_4063_);
v___x_4065_ = ((size_t)0ULL);
v___x_4066_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2_spec__3(v_sz_4064_, v___x_4065_, v___x_4063_);
v_msg_4067_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_msg_4067_, 0, v_data_4043_);
lean_ctor_set(v_msg_4067_, 1, v_msg_4045_);
lean_ctor_set(v_msg_4067_, 2, v___x_4066_);
v___x_4068_ = lean_st_ref_get(v___y_4049_);
v_env_4069_ = lean_ctor_get(v___x_4068_, 0);
lean_inc_ref(v_env_4069_);
lean_dec(v___x_4068_);
v___x_4070_ = lean_st_ref_get(v___y_4047_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getPurity___redArg(v___y_4046_);
v___y_4071_ = _res.v0;
v___y_4072_ = _res.v1;
}
if (v___y_4072_ == 0)
{
lean_object* v_lctx_4073_; lean_object* v___x_4075_; uint8_t v_isShared_4076_; uint8_t v_isSharedCheck_4117_; 
v_lctx_4073_ = lean_ctor_get(v___x_4070_, 0);
v_isSharedCheck_4117_ = !lean_is_exclusive(v___x_4070_);
if (v_isSharedCheck_4117_ == 0)
{
lean_object* v_unused_4118_; 
v_unused_4118_ = lean_ctor_get(v___x_4070_, 1);
lean_dec(v_unused_4118_);
v___x_4075_ = v___x_4070_;
v_isShared_4076_ = v_isSharedCheck_4117_;
goto v_resetjp_4074_;
}
else
{
lean_inc(v_lctx_4073_);
lean_dec(v___x_4070_);
v___x_4075_ = lean_box(0);
v_isShared_4076_ = v_isSharedCheck_4117_;
goto v_resetjp_4074_;
}
v_resetjp_4074_:
{
uint8_t v___x_4077_; lean_object* v___x_4078_; lean_object* v___x_4079_; lean_object* v___x_4080_; lean_object* v___x_4081_; lean_object* v___x_4083_; 
v___x_4077_ = lean_unbox(v___y_4071_);
lean_dec(v___y_4071_);
v___x_4078_ = l_Lean_Compiler_LCNF_LCtx_toLocalContext(v_lctx_4073_, v___x_4077_);
lean_dec_ref(v_lctx_4073_);
v___x_4079_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___x_4059_);
lean_dec_ref_known(v___x_4059_, 3);
v___x_4080_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg___closed__1);
v___x_4081_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_4081_, 0, v_env_4069_);
lean_ctor_set(v___x_4081_, 1, v___x_4080_);
lean_ctor_set(v___x_4081_, 2, v___x_4078_);
lean_ctor_set(v___x_4081_, 3, v___x_4079_);
if (v_isShared_4076_ == 0)
{
lean_ctor_set_tag(v___x_4075_, 4);
lean_ctor_set(v___x_4075_, 1, v_msg_4067_);
lean_ctor_set(v___x_4075_, 0, v___x_4081_);
v___x_4083_ = v___x_4075_;
goto v_reusejp_4082_;
}
else
{
lean_object* v_reuseFailAlloc_4116_; 
v_reuseFailAlloc_4116_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4116_, 0, v___x_4081_);
lean_ctor_set(v_reuseFailAlloc_4116_, 1, v_msg_4067_);
v___x_4083_ = v_reuseFailAlloc_4116_;
goto v_reusejp_4082_;
}
v_reusejp_4082_:
{
lean_object* v___x_4084_; lean_object* v_traceState_4085_; lean_object* v_env_4086_; lean_object* v_nextMacroScope_4087_; lean_object* v_ngen_4088_; lean_object* v_auxDeclNGen_4089_; lean_object* v_cache_4090_; lean_object* v_recordedDeps_4091_; lean_object* v_messages_4092_; lean_object* v_infoState_4093_; lean_object* v_snapshotTasks_4094_; lean_object* v___x_4096_; uint8_t v_isShared_4097_; uint8_t v_isSharedCheck_4115_; 
v___x_4084_ = lean_st_ref_take(v___y_4049_);
v_traceState_4085_ = lean_ctor_get(v___x_4084_, 4);
v_env_4086_ = lean_ctor_get(v___x_4084_, 0);
v_nextMacroScope_4087_ = lean_ctor_get(v___x_4084_, 1);
v_ngen_4088_ = lean_ctor_get(v___x_4084_, 2);
v_auxDeclNGen_4089_ = lean_ctor_get(v___x_4084_, 3);
v_cache_4090_ = lean_ctor_get(v___x_4084_, 5);
v_recordedDeps_4091_ = lean_ctor_get(v___x_4084_, 6);
v_messages_4092_ = lean_ctor_get(v___x_4084_, 7);
v_infoState_4093_ = lean_ctor_get(v___x_4084_, 8);
v_snapshotTasks_4094_ = lean_ctor_get(v___x_4084_, 9);
v_isSharedCheck_4115_ = !lean_is_exclusive(v___x_4084_);
if (v_isSharedCheck_4115_ == 0)
{
v___x_4096_ = v___x_4084_;
v_isShared_4097_ = v_isSharedCheck_4115_;
goto v_resetjp_4095_;
}
else
{
lean_inc(v_snapshotTasks_4094_);
lean_inc(v_infoState_4093_);
lean_inc(v_messages_4092_);
lean_inc(v_recordedDeps_4091_);
lean_inc(v_cache_4090_);
lean_inc(v_traceState_4085_);
lean_inc(v_auxDeclNGen_4089_);
lean_inc(v_ngen_4088_);
lean_inc(v_nextMacroScope_4087_);
lean_inc(v_env_4086_);
lean_dec(v___x_4084_);
v___x_4096_ = lean_box(0);
v_isShared_4097_ = v_isSharedCheck_4115_;
goto v_resetjp_4095_;
}
v_resetjp_4095_:
{
uint64_t v_tid_4098_; lean_object* v___x_4100_; uint8_t v_isShared_4101_; uint8_t v_isSharedCheck_4113_; 
v_tid_4098_ = lean_ctor_get_uint64(v_traceState_4085_, sizeof(void*)*1);
v_isSharedCheck_4113_ = !lean_is_exclusive(v_traceState_4085_);
if (v_isSharedCheck_4113_ == 0)
{
lean_object* v_unused_4114_; 
v_unused_4114_ = lean_ctor_get(v_traceState_4085_, 0);
lean_dec(v_unused_4114_);
v___x_4100_ = v_traceState_4085_;
v_isShared_4101_ = v_isSharedCheck_4113_;
goto v_resetjp_4099_;
}
else
{
lean_dec(v_traceState_4085_);
v___x_4100_ = lean_box(0);
v_isShared_4101_ = v_isSharedCheck_4113_;
goto v_resetjp_4099_;
}
v_resetjp_4099_:
{
lean_object* v___x_4102_; lean_object* v___x_4103_; lean_object* v___x_4104_; lean_object* v___x_4106_; 
v___x_4102_ = lean_box(0);
v___x_4103_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4103_, 0, v_ref_4044_);
lean_ctor_set(v___x_4103_, 1, v___x_4083_);
v___x_4104_ = l_Lean_PersistentArray_push___redArg(v_oldTraces_4042_, v___x_4103_);
if (v_isShared_4101_ == 0)
{
lean_ctor_set(v___x_4100_, 0, v___x_4104_);
v___x_4106_ = v___x_4100_;
goto v_reusejp_4105_;
}
else
{
lean_object* v_reuseFailAlloc_4112_; 
v_reuseFailAlloc_4112_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_4112_, 0, v___x_4104_);
lean_ctor_set_uint64(v_reuseFailAlloc_4112_, sizeof(void*)*1, v_tid_4098_);
v___x_4106_ = v_reuseFailAlloc_4112_;
goto v_reusejp_4105_;
}
v_reusejp_4105_:
{
lean_object* v___x_4108_; 
if (v_isShared_4097_ == 0)
{
lean_ctor_set(v___x_4096_, 4, v___x_4106_);
v___x_4108_ = v___x_4096_;
goto v_reusejp_4107_;
}
else
{
lean_object* v_reuseFailAlloc_4111_; 
v_reuseFailAlloc_4111_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4111_, 0, v_env_4086_);
lean_ctor_set(v_reuseFailAlloc_4111_, 1, v_nextMacroScope_4087_);
lean_ctor_set(v_reuseFailAlloc_4111_, 2, v_ngen_4088_);
lean_ctor_set(v_reuseFailAlloc_4111_, 3, v_auxDeclNGen_4089_);
lean_ctor_set(v_reuseFailAlloc_4111_, 4, v___x_4106_);
lean_ctor_set(v_reuseFailAlloc_4111_, 5, v_cache_4090_);
lean_ctor_set(v_reuseFailAlloc_4111_, 6, v_recordedDeps_4091_);
lean_ctor_set(v_reuseFailAlloc_4111_, 7, v_messages_4092_);
lean_ctor_set(v_reuseFailAlloc_4111_, 8, v_infoState_4093_);
lean_ctor_set(v_reuseFailAlloc_4111_, 9, v_snapshotTasks_4094_);
v___x_4108_ = v_reuseFailAlloc_4111_;
goto v_reusejp_4107_;
}
v_reusejp_4107_:
{
lean_object* v___x_4109_; uint8_t v_tag_4110_; 
v___x_4109_ = lean_st_ref_put(v___y_4049_, v___x_4108_);
v_tag_4110_ = 0;
struct lean_results_1 _res = {v___x_4102_, v_tag_4110_};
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
uint8_t v_tag_4119_; 
lean_dec(v___x_4070_);
lean_dec_ref(v_env_4069_);
lean_dec_ref_known(v_msg_4067_, 3);
lean_dec_ref_known(v___x_4059_, 3);
lean_dec(v_ref_4044_);
lean_dec_ref(v_oldTraces_4042_);
v_tag_4119_ = 1;
struct lean_results_1 _res = {v___y_4071_, v_tag_4119_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg___boxed(lean_object* v_oldTraces_4120_, lean_object* v_data_4121_, lean_object* v_ref_4122_, lean_object* v_msg_4123_, lean_object* v___y_4124_, lean_object* v___y_4125_, lean_object* v___y_4126_, lean_object* v___y_4127_, lean_object* v___y_4128_){
_start:
{
lean_object* v_res_4129_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg(v_oldTraces_4120_, v_data_4121_, v_ref_4122_, v_msg_4123_, v___y_4124_, v___y_4125_, v___y_4126_, v___y_4127_);
v_res_4129_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4129_, 0, _res.v0);
}
lean_dec(v___y_4127_);
lean_dec_ref(v___y_4126_);
lean_dec(v___y_4125_);
lean_dec_ref(v___y_4124_);
return v_res_4129_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2___closed__1(void){
_start:
{
lean_object* v___x_4131_; lean_object* v___x_4132_; 
v___x_4131_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2___closed__0));
v___x_4132_ = l_Lean_stringToMessageData(v___x_4131_);
return v___x_4132_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2(lean_object* v_cls_4133_, uint8_t v_collapsed_4134_, lean_object* v_tag_4135_, lean_object* v_opts_4136_, uint8_t v_clsEnabled_4137_, lean_object* v_oldTraces_4138_, lean_object* v_msg_4139_, lean_object* v_resStartStop_4140_, lean_object* v___y_4141_, lean_object* v___y_4142_, lean_object* v___y_4143_, lean_object* v___y_4144_, lean_object* v___y_4145_, lean_object* v___y_4146_){
_start:
{
lean_object* v_fst_4148_; lean_object* v_snd_4149_; lean_object* v___y_4151_; lean_object* v___y_4152_; lean_object* v_data_4153_; lean_object* v_fst_4158_; lean_object* v_snd_4159_; lean_object* v___x_4160_; uint8_t v___x_4161_; lean_object* v___y_4163_; lean_object* v_a_4164_; uint8_t v___y_4179_; double v___y_4212_; 
v_fst_4148_ = lean_ctor_get(v_resStartStop_4140_, 0);
lean_inc(v_fst_4148_);
v_snd_4149_ = lean_ctor_get(v_resStartStop_4140_, 1);
lean_inc(v_snd_4149_);
lean_dec_ref(v_resStartStop_4140_);
v_fst_4158_ = lean_ctor_get(v_snd_4149_, 0);
lean_inc(v_fst_4158_);
v_snd_4159_ = lean_ctor_get(v_snd_4149_, 1);
lean_inc(v_snd_4159_);
lean_dec(v_snd_4149_);
v___x_4160_ = l_Lean_trace_profiler;
v___x_4161_ = l_Lean_Option_get___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__1(v_opts_4136_, v___x_4160_);
if (v___x_4161_ == 0)
{
v___y_4179_ = v___x_4161_;
goto v___jp_4178_;
}
else
{
lean_object* v___x_4217_; uint8_t v___x_4218_; 
v___x_4217_ = l_Lean_trace_profiler_useHeartbeats;
v___x_4218_ = l_Lean_Option_get___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__1(v_opts_4136_, v___x_4217_);
if (v___x_4218_ == 0)
{
lean_object* v___x_4219_; lean_object* v___x_4220_; double v___x_4221_; double v___x_4222_; double v___x_4223_; 
v___x_4219_ = l_Lean_trace_profiler_threshold;
v___x_4220_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__5(v_opts_4136_, v___x_4219_);
v___x_4221_ = lean_float_of_nat(v___x_4220_);
lean_dec(v___x_4220_);
v___x_4222_ = lean_float_of_bits(4652007308841189376ULL);
v___x_4223_ = lean_float_div(v___x_4221_, v___x_4222_);
v___y_4212_ = v___x_4223_;
goto v___jp_4211_;
}
else
{
lean_object* v___x_4224_; lean_object* v___x_4225_; double v___x_4226_; 
v___x_4224_ = l_Lean_trace_profiler_threshold;
v___x_4225_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__5(v_opts_4136_, v___x_4224_);
v___x_4226_ = lean_float_of_nat(v___x_4225_);
lean_dec(v___x_4225_);
v___y_4212_ = v___x_4226_;
goto v___jp_4211_;
}
}
v___jp_4150_:
{
lean_object* v___y_4154_; uint8_t v___y_4155_; 
lean_inc(v___y_4151_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg(v_oldTraces_4138_, v_data_4153_, v___y_4151_, v___y_4152_, v___y_4143_, v___y_4144_, v___y_4145_, v___y_4146_);
v___y_4154_ = _res.v0;
v___y_4155_ = _res.v1;
}
if (v___y_4155_ == 0)
{
lean_object* v___y_4156_; uint8_t v___y_4157_; 
lean_dec(v___y_4154_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__3___redArg(v_fst_4148_);
v___y_4156_ = _res.v0;
v___y_4157_ = _res.v1;
}
lean_dec(v_fst_4148_);
struct lean_results_1 _res = {v___y_4156_, v___y_4157_};
return _res;
}
else
{
lean_dec(v_fst_4148_);
struct lean_results_1 _res = {v___y_4154_, v___y_4155_};
return _res;
}
}
v___jp_4162_:
{
uint8_t v_result_4165_; lean_object* v___x_4166_; lean_object* v___x_4167_; double v___x_4168_; lean_object* v_data_4169_; 
v_result_4165_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__4(v_fst_4148_);
v___x_4166_ = lean_box(v_result_4165_);
v___x_4167_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4167_, 0, v___x_4166_);
v___x_4168_ = lean_float_of_bits(0ULL);
lean_inc_ref(v_tag_4135_);
lean_inc_ref(v___x_4167_);
lean_inc(v_cls_4133_);
v_data_4169_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_4169_, 0, v_cls_4133_);
lean_ctor_set(v_data_4169_, 1, v___x_4167_);
lean_ctor_set(v_data_4169_, 2, v_tag_4135_);
lean_ctor_set_float(v_data_4169_, sizeof(void*)*3, v___x_4168_);
lean_ctor_set_float(v_data_4169_, sizeof(void*)*3 + 8, v___x_4168_);
lean_ctor_set_uint8(v_data_4169_, sizeof(void*)*3 + 16, v_collapsed_4134_);
if (v___x_4161_ == 0)
{
lean_dec_ref_known(v___x_4167_, 1);
lean_dec(v_snd_4159_);
lean_dec(v_fst_4158_);
lean_dec_ref(v_tag_4135_);
lean_dec(v_cls_4133_);
v___y_4151_ = v___y_4163_;
v___y_4152_ = v_a_4164_;
v_data_4153_ = v_data_4169_;
goto v___jp_4150_;
}
else
{
lean_object* v_data_4170_; double v___x_4171_; double v___x_4172_; 
lean_dec_ref_known(v_data_4169_, 3);
v_data_4170_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_4170_, 0, v_cls_4133_);
lean_ctor_set(v_data_4170_, 1, v___x_4167_);
lean_ctor_set(v_data_4170_, 2, v_tag_4135_);
v___x_4171_ = lean_unbox_float(v_fst_4158_);
lean_dec(v_fst_4158_);
lean_ctor_set_float(v_data_4170_, sizeof(void*)*3, v___x_4171_);
v___x_4172_ = lean_unbox_float(v_snd_4159_);
lean_dec(v_snd_4159_);
lean_ctor_set_float(v_data_4170_, sizeof(void*)*3 + 8, v___x_4172_);
lean_ctor_set_uint8(v_data_4170_, sizeof(void*)*3 + 16, v_collapsed_4134_);
v___y_4151_ = v___y_4163_;
v___y_4152_ = v_a_4164_;
v_data_4153_ = v_data_4170_;
goto v___jp_4150_;
}
}
v___jp_4173_:
{
lean_object* v_ref_4174_; lean_object* v___x_4175_; 
v_ref_4174_ = lean_ctor_get(v___y_4145_, 2);
lean_inc(v___y_4146_);
lean_inc_ref(v___y_4145_);
lean_inc(v___y_4144_);
lean_inc_ref(v___y_4143_);
lean_inc(v___y_4142_);
lean_inc_ref(v___y_4141_);
lean_inc(v_fst_4148_);
v___x_4175_ = lean_apply_8(v_msg_4139_, v_fst_4148_, v___y_4141_, v___y_4142_, v___y_4143_, v___y_4144_, v___y_4145_, v___y_4146_, lean_box(0));
if (lean_ptr_tag(v___x_4175_) == 0)
{
lean_object* v_a_4176_; 
v_a_4176_ = lean_ctor_get(v___x_4175_, 0);
lean_inc(v_a_4176_);
lean_dec_ref_known(v___x_4175_, 1);
v___y_4163_ = v_ref_4174_;
v_a_4164_ = v_a_4176_;
goto v___jp_4162_;
}
else
{
lean_object* v___x_4177_; 
lean_dec_ref_known(v___x_4175_, 1);
v___x_4177_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2___closed__1);
v___y_4163_ = v_ref_4174_;
v_a_4164_ = v___x_4177_;
goto v___jp_4162_;
}
}
v___jp_4178_:
{
if (v_clsEnabled_4137_ == 0)
{
if (v___y_4179_ == 0)
{
lean_object* v___x_4180_; lean_object* v_traceState_4181_; lean_object* v_env_4182_; lean_object* v_nextMacroScope_4183_; lean_object* v_ngen_4184_; lean_object* v_auxDeclNGen_4185_; lean_object* v_cache_4186_; lean_object* v_recordedDeps_4187_; lean_object* v_messages_4188_; lean_object* v_infoState_4189_; lean_object* v_snapshotTasks_4190_; lean_object* v___x_4192_; uint8_t v_isShared_4193_; uint8_t v_isSharedCheck_4210_; 
lean_dec(v_snd_4159_);
lean_dec(v_fst_4158_);
lean_dec_ref(v_msg_4139_);
lean_dec_ref(v_tag_4135_);
lean_dec(v_cls_4133_);
v___x_4180_ = lean_st_ref_take(v___y_4146_);
v_traceState_4181_ = lean_ctor_get(v___x_4180_, 4);
v_env_4182_ = lean_ctor_get(v___x_4180_, 0);
v_nextMacroScope_4183_ = lean_ctor_get(v___x_4180_, 1);
v_ngen_4184_ = lean_ctor_get(v___x_4180_, 2);
v_auxDeclNGen_4185_ = lean_ctor_get(v___x_4180_, 3);
v_cache_4186_ = lean_ctor_get(v___x_4180_, 5);
v_recordedDeps_4187_ = lean_ctor_get(v___x_4180_, 6);
v_messages_4188_ = lean_ctor_get(v___x_4180_, 7);
v_infoState_4189_ = lean_ctor_get(v___x_4180_, 8);
v_snapshotTasks_4190_ = lean_ctor_get(v___x_4180_, 9);
v_isSharedCheck_4210_ = !lean_is_exclusive(v___x_4180_);
if (v_isSharedCheck_4210_ == 0)
{
v___x_4192_ = v___x_4180_;
v_isShared_4193_ = v_isSharedCheck_4210_;
goto v_resetjp_4191_;
}
else
{
lean_inc(v_snapshotTasks_4190_);
lean_inc(v_infoState_4189_);
lean_inc(v_messages_4188_);
lean_inc(v_recordedDeps_4187_);
lean_inc(v_cache_4186_);
lean_inc(v_traceState_4181_);
lean_inc(v_auxDeclNGen_4185_);
lean_inc(v_ngen_4184_);
lean_inc(v_nextMacroScope_4183_);
lean_inc(v_env_4182_);
lean_dec(v___x_4180_);
v___x_4192_ = lean_box(0);
v_isShared_4193_ = v_isSharedCheck_4210_;
goto v_resetjp_4191_;
}
v_resetjp_4191_:
{
uint64_t v_tid_4194_; lean_object* v_traces_4195_; lean_object* v___x_4197_; uint8_t v_isShared_4198_; uint8_t v_isSharedCheck_4209_; 
v_tid_4194_ = lean_ctor_get_uint64(v_traceState_4181_, sizeof(void*)*1);
v_traces_4195_ = lean_ctor_get(v_traceState_4181_, 0);
v_isSharedCheck_4209_ = !lean_is_exclusive(v_traceState_4181_);
if (v_isSharedCheck_4209_ == 0)
{
v___x_4197_ = v_traceState_4181_;
v_isShared_4198_ = v_isSharedCheck_4209_;
goto v_resetjp_4196_;
}
else
{
lean_inc(v_traces_4195_);
lean_dec(v_traceState_4181_);
v___x_4197_ = lean_box(0);
v_isShared_4198_ = v_isSharedCheck_4209_;
goto v_resetjp_4196_;
}
v_resetjp_4196_:
{
lean_object* v___x_4199_; lean_object* v___x_4201_; 
v___x_4199_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_4138_, v_traces_4195_);
lean_dec_ref(v_traces_4195_);
if (v_isShared_4198_ == 0)
{
lean_ctor_set(v___x_4197_, 0, v___x_4199_);
v___x_4201_ = v___x_4197_;
goto v_reusejp_4200_;
}
else
{
lean_object* v_reuseFailAlloc_4208_; 
v_reuseFailAlloc_4208_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_4208_, 0, v___x_4199_);
lean_ctor_set_uint64(v_reuseFailAlloc_4208_, sizeof(void*)*1, v_tid_4194_);
v___x_4201_ = v_reuseFailAlloc_4208_;
goto v_reusejp_4200_;
}
v_reusejp_4200_:
{
lean_object* v___x_4203_; 
if (v_isShared_4193_ == 0)
{
lean_ctor_set(v___x_4192_, 4, v___x_4201_);
v___x_4203_ = v___x_4192_;
goto v_reusejp_4202_;
}
else
{
lean_object* v_reuseFailAlloc_4207_; 
v_reuseFailAlloc_4207_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4207_, 0, v_env_4182_);
lean_ctor_set(v_reuseFailAlloc_4207_, 1, v_nextMacroScope_4183_);
lean_ctor_set(v_reuseFailAlloc_4207_, 2, v_ngen_4184_);
lean_ctor_set(v_reuseFailAlloc_4207_, 3, v_auxDeclNGen_4185_);
lean_ctor_set(v_reuseFailAlloc_4207_, 4, v___x_4201_);
lean_ctor_set(v_reuseFailAlloc_4207_, 5, v_cache_4186_);
lean_ctor_set(v_reuseFailAlloc_4207_, 6, v_recordedDeps_4187_);
lean_ctor_set(v_reuseFailAlloc_4207_, 7, v_messages_4188_);
lean_ctor_set(v_reuseFailAlloc_4207_, 8, v_infoState_4189_);
lean_ctor_set(v_reuseFailAlloc_4207_, 9, v_snapshotTasks_4190_);
v___x_4203_ = v_reuseFailAlloc_4207_;
goto v_reusejp_4202_;
}
v_reusejp_4202_:
{
lean_object* v___x_4204_; lean_object* v___y_4205_; uint8_t v___y_4206_; 
v___x_4204_ = lean_st_ref_put(v___y_4146_, v___x_4203_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__3___redArg(v_fst_4148_);
v___y_4205_ = _res.v0;
v___y_4206_ = _res.v1;
}
lean_dec(v_fst_4148_);
struct lean_results_1 _res = {v___y_4205_, v___y_4206_};
return _res;
}
}
}
}
}
else
{
goto v___jp_4173_;
}
}
else
{
goto v___jp_4173_;
}
}
v___jp_4211_:
{
double v___x_4213_; double v___x_4214_; double v___x_4215_; uint8_t v___x_4216_; 
v___x_4213_ = lean_unbox_float(v_snd_4159_);
v___x_4214_ = lean_unbox_float(v_fst_4158_);
v___x_4215_ = lean_float_sub(v___x_4213_, v___x_4214_);
v___x_4216_ = lean_float_decLt(v___y_4212_, v___x_4215_);
v___y_4179_ = v___x_4216_;
goto v___jp_4178_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2___boxed(lean_object* v_cls_4227_, lean_object* v_collapsed_4228_, lean_object* v_tag_4229_, lean_object* v_opts_4230_, lean_object* v_clsEnabled_4231_, lean_object* v_oldTraces_4232_, lean_object* v_msg_4233_, lean_object* v_resStartStop_4234_, lean_object* v___y_4235_, lean_object* v___y_4236_, lean_object* v___y_4237_, lean_object* v___y_4238_, lean_object* v___y_4239_, lean_object* v___y_4240_, lean_object* v___y_4241_){
_start:
{
uint8_t v_collapsed_boxed_4242_; uint8_t v_clsEnabled_boxed_4243_; lean_object* v_res_4244_; 
v_collapsed_boxed_4242_ = lean_unbox(v_collapsed_4228_);
v_clsEnabled_boxed_4243_ = lean_unbox(v_clsEnabled_4231_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2(v_cls_4227_, v_collapsed_boxed_4242_, v_tag_4229_, v_opts_4230_, v_clsEnabled_boxed_4243_, v_oldTraces_4232_, v_msg_4233_, v_resStartStop_4234_, v___y_4235_, v___y_4236_, v___y_4237_, v___y_4238_, v___y_4239_, v___y_4240_);
v_res_4244_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4244_, 0, _res.v0);
}
lean_dec(v___y_4240_);
lean_dec_ref(v___y_4239_);
lean_dec(v___y_4238_);
lean_dec_ref(v___y_4237_);
lean_dec(v___y_4236_);
lean_dec_ref(v___y_4235_);
lean_dec_ref(v_opts_4230_);
return v_res_4244_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__6(void){
_start:
{
lean_object* v___x_4256_; lean_object* v___x_4257_; lean_object* v___x_4258_; 
v___x_4256_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__2));
v___x_4257_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__5));
v___x_4258_ = l_Lean_Name_append(v___x_4257_, v___x_4256_);
return v___x_4258_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg(lean_object* v_upperBound_4259_, lean_object* v___x_4260_, lean_object* v_a_4261_, lean_object* v_b_4262_, lean_object* v___y_4263_, lean_object* v___y_4264_, lean_object* v___y_4265_, lean_object* v___y_4266_, lean_object* v___y_4267_, lean_object* v___y_4268_){
_start:
{
lean_object* v_a_4271_; uint8_t v___x_4276_; 
v___x_4276_ = lean_nat_dec_lt(v_a_4261_, v_upperBound_4259_);
if (v___x_4276_ == 0)
{
uint8_t v_tag_4277_; 
lean_dec(v_a_4261_);
v_tag_4277_ = 0;
struct lean_results_1 _res = {v_b_4262_, v_tag_4277_};
return _res;
}
else
{
lean_object* v___x_4278_; lean_object* v_toSignature_4279_; lean_object* v_value_4280_; lean_object* v_name_4281_; lean_object* v_params_4282_; uint8_t v_safe_4283_; lean_object* v___x_4284_; lean_object* v___x_4285_; 
lean_dec_ref(v_b_4262_);
v___x_4278_ = lean_array_fget_borrowed(v___x_4260_, v_a_4261_);
v_toSignature_4279_ = lean_ctor_get(v___x_4278_, 0);
v_value_4280_ = lean_ctor_get(v___x_4278_, 1);
v_name_4281_ = lean_ctor_get(v_toSignature_4279_, 0);
v_params_4282_ = lean_ctor_get(v_toSignature_4279_, 3);
v_safe_4283_ = lean_ctor_get_uint8(v_toSignature_4279_, sizeof(void*)*4);
v___x_4284_ = lean_box(0);
v___x_4285_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__0));
if (v_safe_4283_ == 0)
{
v_a_4271_ = v___x_4285_;
goto v___jp_4270_;
}
else
{
lean_object* v___f_4286_; lean_object* v___y_4287_; uint8_t v___y_4288_; 
lean_inc(v_name_4281_);
v___f_4286_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___lam__0___boxed), 9, 1);
lean_closure_set(v___f_4286_, 0, v_name_4281_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_UnreachableBranches_getFunVal___redArg(v_a_4261_, v___y_4264_);
v___y_4287_ = _res.v0;
v___y_4288_ = _res.v1;
}
if (v___y_4288_ == 0)
{
lean_object* v___y_4290_; lean_object* v_decls_4308_; lean_object* v___x_4309_; lean_object* v___x_4310_; lean_object* v___x_4311_; uint8_t v___y_4313_; lean_object* v___y_4314_; lean_object* v___y_4315_; lean_object* v___y_4316_; lean_object* v___y_4317_; lean_object* v___y_4318_; lean_object* v_a_4319_; uint8_t v___y_4332_; lean_object* v___y_4333_; lean_object* v___y_4334_; lean_object* v___y_4335_; lean_object* v___y_4336_; lean_object* v___y_4337_; lean_object* v_a_4338_; lean_object* v___y_4348_; uint8_t v___y_4349_; lean_object* v___y_4350_; lean_object* v___y_4351_; lean_object* v___y_4352_; uint8_t v___x_4385_; 
v_decls_4308_ = lean_ctor_get(v___y_4263_, 0);
v___x_4309_ = lean_unsigned_to_nat(0u);
v___x_4310_ = lean_array_get_size(v_params_4282_);
lean_inc(v_a_4261_);
lean_inc_ref(v_decls_4308_);
v___x_4311_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4311_, 0, v_decls_4308_);
lean_ctor_set(v___x_4311_, 1, v_a_4261_);
v___x_4385_ = lean_nat_dec_lt(v___x_4309_, v___x_4310_);
if (v___x_4385_ == 0)
{
goto v___jp_4368_;
}
else
{
size_t v___x_4386_; size_t v___x_4387_; lean_object* v___y_4388_; uint8_t v___y_4389_; 
v___x_4386_ = ((size_t)0ULL);
v___x_4387_ = lean_usize_of_nat(v___x_4310_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_interpCode_spec__7___redArg(v_params_4282_, v___x_4386_, v___x_4387_, v___x_4284_, v___x_4311_, v___y_4264_, v___y_4268_);
v___y_4388_ = _res.v0;
v___y_4389_ = _res.v1;
}
if (v___y_4389_ == 0)
{
lean_dec(v___y_4388_);
goto v___jp_4368_;
}
else
{
uint8_t v_tag_4390_; 
lean_dec_ref_known(v___x_4311_, 2);
lean_dec(v___y_4287_);
lean_dec_ref(v___f_4286_);
lean_dec(v_a_4261_);
v_tag_4390_ = 1;
struct lean_results_1 _res = {v___y_4388_, v_tag_4390_};
return _res;
}
}
v___jp_4289_:
{
if (lean_ptr_tag(v___y_4290_) == 0)
{
lean_object* v___x_4292_; uint8_t v_isShared_4293_; uint8_t v_isSharedCheck_4304_; 
v_isSharedCheck_4304_ = !lean_is_exclusive(v___y_4290_);
if (v_isSharedCheck_4304_ == 0)
{
lean_object* v_unused_4305_; 
v_unused_4305_ = lean_ctor_get(v___y_4290_, 0);
lean_dec(v_unused_4305_);
v___x_4292_ = v___y_4290_;
v_isShared_4293_ = v_isSharedCheck_4304_;
goto v_resetjp_4291_;
}
else
{
lean_dec(v___y_4290_);
v___x_4292_ = lean_box(0);
v_isShared_4293_ = v_isSharedCheck_4304_;
goto v_resetjp_4291_;
}
v_resetjp_4291_:
{
lean_object* v___y_4294_; uint8_t v___y_4295_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_UnreachableBranches_getFunVal___redArg(v_a_4261_, v___y_4264_);
v___y_4294_ = _res.v0;
v___y_4295_ = _res.v1;
}
if (v___y_4295_ == 0)
{
uint8_t v___x_4296_; 
v___x_4296_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_beq(v___y_4287_, v___y_4294_);
lean_dec(v___y_4294_);
lean_dec(v___y_4287_);
if (v___x_4296_ == 0)
{
lean_object* v___x_4297_; lean_object* v___x_4299_; 
lean_dec(v_a_4261_);
v___x_4297_ = lean_box(v___x_4276_);
if (v_isShared_4293_ == 0)
{
lean_ctor_set_tag(v___x_4292_, 1);
lean_ctor_set(v___x_4292_, 0, v___x_4297_);
v___x_4299_ = v___x_4292_;
goto v_reusejp_4298_;
}
else
{
lean_object* v_reuseFailAlloc_4302_; 
v_reuseFailAlloc_4302_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4302_, 0, v___x_4297_);
v___x_4299_ = v_reuseFailAlloc_4302_;
goto v_reusejp_4298_;
}
v_reusejp_4298_:
{
lean_object* v___x_4300_; uint8_t v_tag_4301_; 
v___x_4300_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4300_, 0, v___x_4299_);
lean_ctor_set(v___x_4300_, 1, v___x_4284_);
v_tag_4301_ = 0;
struct lean_results_1 _res = {v___x_4300_, v_tag_4301_};
return _res;
}
}
else
{
lean_del_object(v___x_4292_);
v_a_4271_ = v___x_4285_;
goto v___jp_4270_;
}
}
else
{
uint8_t v_tag_4303_; 
lean_del_object(v___x_4292_);
lean_dec(v___y_4287_);
lean_dec(v_a_4261_);
v_tag_4303_ = 1;
struct lean_results_1 _res = {v___y_4294_, v_tag_4303_};
return _res;
}
}
}
else
{
lean_object* v_a_4306_; uint8_t v_tag_4307_; 
lean_dec(v___y_4287_);
lean_dec(v_a_4261_);
v_a_4306_ = lean_ctor_get(v___y_4290_, 0);
lean_inc(v_a_4306_);
lean_dec_ref_known(v___y_4290_, 1);
v_tag_4307_ = 1;
struct lean_results_1 _res = {v_a_4306_, v_tag_4307_};
return _res;
}
}
v___jp_4312_:
{
lean_object* v___x_4320_; double v___x_4321_; double v___x_4322_; double v___x_4323_; double v___x_4324_; double v___x_4325_; lean_object* v___x_4326_; lean_object* v___x_4327_; lean_object* v___x_4328_; lean_object* v___x_4329_; lean_object* v___x_4330_; 
v___x_4320_ = lean_io_mono_nanos_now();
v___x_4321_ = lean_float_of_nat(v___y_4318_);
lean_dec(v___y_4318_);
v___x_4322_ = lean_float_of_bits(4741671816366391296ULL);
v___x_4323_ = lean_float_div(v___x_4321_, v___x_4322_);
v___x_4324_ = lean_float_of_nat(v___x_4320_);
lean_dec(v___x_4320_);
v___x_4325_ = lean_float_div(v___x_4324_, v___x_4322_);
v___x_4326_ = lean_box_float(v___x_4323_);
v___x_4327_ = lean_box_float(v___x_4325_);
v___x_4328_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4328_, 0, v___x_4326_);
lean_ctor_set(v___x_4328_, 1, v___x_4327_);
v___x_4329_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4329_, 0, v_a_4319_);
lean_ctor_set(v___x_4329_, 1, v___x_4328_);
lean_inc_ref(v___y_4317_);
lean_inc(v___y_4314_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2(v___y_4314_, v___x_4276_, v___y_4317_, v___y_4315_, v___y_4313_, v___y_4316_, v___f_4286_, v___x_4329_, v___x_4311_, v___y_4264_, v___y_4265_, v___y_4266_, v___y_4267_, v___y_4268_);
v___x_4330_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4330_, 0, _res.v0);
}
lean_dec_ref_known(v___x_4311_, 2);
v___y_4290_ = v___x_4330_;
goto v___jp_4289_;
}
v___jp_4331_:
{
lean_object* v___x_4339_; double v___x_4340_; double v___x_4341_; lean_object* v___x_4342_; lean_object* v___x_4343_; lean_object* v___x_4344_; lean_object* v___x_4345_; lean_object* v___x_4346_; 
v___x_4339_ = lean_io_get_num_heartbeats();
v___x_4340_ = lean_float_of_nat(v___y_4335_);
lean_dec(v___y_4335_);
v___x_4341_ = lean_float_of_nat(v___x_4339_);
lean_dec(v___x_4339_);
v___x_4342_ = lean_box_float(v___x_4340_);
v___x_4343_ = lean_box_float(v___x_4341_);
v___x_4344_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4344_, 0, v___x_4342_);
lean_ctor_set(v___x_4344_, 1, v___x_4343_);
v___x_4345_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4345_, 0, v_a_4338_);
lean_ctor_set(v___x_4345_, 1, v___x_4344_);
lean_inc_ref(v___y_4337_);
lean_inc(v___y_4333_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2(v___y_4333_, v___x_4276_, v___y_4337_, v___y_4334_, v___y_4332_, v___y_4336_, v___f_4286_, v___x_4345_, v___x_4311_, v___y_4264_, v___y_4265_, v___y_4266_, v___y_4267_, v___y_4268_);
v___x_4346_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4346_, 0, _res.v0);
}
lean_dec_ref_known(v___x_4311_, 2);
v___y_4290_ = v___x_4346_;
goto v___jp_4289_;
}
v___jp_4347_:
{
lean_object* v___y_4353_; uint8_t v___y_4354_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0___redArg(v___y_4268_);
v___y_4353_ = _res.v0;
v___y_4354_ = _res.v1;
}
if (v___y_4354_ == 0)
{
lean_object* v___x_4355_; uint8_t v___x_4356_; 
v___x_4355_ = l_Lean_trace_profiler_useHeartbeats;
v___x_4356_ = l_Lean_Option_get___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__1(v___y_4350_, v___x_4355_);
if (v___x_4356_ == 0)
{
lean_object* v___x_4357_; lean_object* v___y_4358_; uint8_t v___y_4359_; 
v___x_4357_ = lean_io_mono_nanos_now();
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_UnreachableBranches_interpCode(v___y_4351_, v___x_4311_, v___y_4264_, v___y_4265_, v___y_4266_, v___y_4267_, v___y_4268_);
v___y_4358_ = _res.v0;
v___y_4359_ = _res.v1;
}
if (v___y_4359_ == 0)
{
lean_object* v___x_4360_; 
v___x_4360_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4360_, 0, v___y_4358_);
v___y_4313_ = v___y_4349_;
v___y_4314_ = v___y_4348_;
v___y_4315_ = v___y_4350_;
v___y_4316_ = v___y_4353_;
v___y_4317_ = v___y_4352_;
v___y_4318_ = v___x_4357_;
v_a_4319_ = v___x_4360_;
goto v___jp_4312_;
}
else
{
lean_object* v___x_4361_; 
v___x_4361_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4361_, 0, v___y_4358_);
v___y_4313_ = v___y_4349_;
v___y_4314_ = v___y_4348_;
v___y_4315_ = v___y_4350_;
v___y_4316_ = v___y_4353_;
v___y_4317_ = v___y_4352_;
v___y_4318_ = v___x_4357_;
v_a_4319_ = v___x_4361_;
goto v___jp_4312_;
}
}
else
{
lean_object* v___x_4362_; lean_object* v___y_4363_; uint8_t v___y_4364_; 
v___x_4362_ = lean_io_get_num_heartbeats();
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_UnreachableBranches_interpCode(v___y_4351_, v___x_4311_, v___y_4264_, v___y_4265_, v___y_4266_, v___y_4267_, v___y_4268_);
v___y_4363_ = _res.v0;
v___y_4364_ = _res.v1;
}
if (v___y_4364_ == 0)
{
lean_object* v___x_4365_; 
v___x_4365_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4365_, 0, v___y_4363_);
v___y_4332_ = v___y_4349_;
v___y_4333_ = v___y_4348_;
v___y_4334_ = v___y_4350_;
v___y_4335_ = v___x_4362_;
v___y_4336_ = v___y_4353_;
v___y_4337_ = v___y_4352_;
v_a_4338_ = v___x_4365_;
goto v___jp_4331_;
}
else
{
lean_object* v___x_4366_; 
v___x_4366_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4366_, 0, v___y_4363_);
v___y_4332_ = v___y_4349_;
v___y_4333_ = v___y_4348_;
v___y_4334_ = v___y_4350_;
v___y_4335_ = v___x_4362_;
v___y_4336_ = v___y_4353_;
v___y_4337_ = v___y_4352_;
v_a_4338_ = v___x_4366_;
goto v___jp_4331_;
}
}
}
else
{
uint8_t v_tag_4367_; 
lean_dec_ref(v___y_4351_);
lean_dec_ref_known(v___x_4311_, 2);
lean_dec(v___y_4287_);
lean_dec_ref(v___f_4286_);
lean_dec(v_a_4261_);
v_tag_4367_ = 1;
struct lean_results_1 _res = {v___y_4353_, v_tag_4367_};
return _res;
}
}
v___jp_4368_:
{
if (lean_ptr_tag(v_value_4280_) == 0)
{
lean_object* v_toCold_4369_; lean_object* v_options_4370_; uint8_t v_hasTrace_4371_; 
v_toCold_4369_ = lean_ctor_get(v___y_4267_, 0);
v_options_4370_ = lean_ctor_get(v_toCold_4369_, 2);
v_hasTrace_4371_ = lean_ctor_get_uint8(v_options_4370_, sizeof(void*)*1);
if (v_hasTrace_4371_ == 0)
{
lean_object* v_code_4372_; lean_object* v___x_4373_; 
lean_dec_ref(v___f_4286_);
v_code_4372_ = lean_ctor_get(v_value_4280_, 0);
lean_inc_ref(v_code_4372_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_UnreachableBranches_interpCode(v_code_4372_, v___x_4311_, v___y_4264_, v___y_4265_, v___y_4266_, v___y_4267_, v___y_4268_);
v___x_4373_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4373_, 0, _res.v0);
}
lean_dec_ref_known(v___x_4311_, 2);
v___y_4290_ = v___x_4373_;
goto v___jp_4289_;
}
else
{
lean_object* v_code_4374_; lean_object* v_inheritedTraceOptions_4375_; lean_object* v___x_4376_; lean_object* v___x_4377_; lean_object* v___x_4378_; uint8_t v___x_4379_; 
v_code_4374_ = lean_ctor_get(v_value_4280_, 0);
v_inheritedTraceOptions_4375_ = lean_ctor_get(v_toCold_4369_, 11);
v___x_4376_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__2));
v___x_4377_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__3));
v___x_4378_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__6, &l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__6_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__6);
v___x_4379_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4375_, v_options_4370_, v___x_4378_);
if (v___x_4379_ == 0)
{
lean_object* v___x_4380_; uint8_t v___x_4381_; 
v___x_4380_ = l_Lean_trace_profiler;
v___x_4381_ = l_Lean_Option_get___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__1(v_options_4370_, v___x_4380_);
if (v___x_4381_ == 0)
{
lean_object* v___x_4382_; 
lean_dec_ref(v___f_4286_);
lean_inc_ref(v_code_4374_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_UnreachableBranches_interpCode(v_code_4374_, v___x_4311_, v___y_4264_, v___y_4265_, v___y_4266_, v___y_4267_, v___y_4268_);
v___x_4382_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4382_, 0, _res.v0);
}
lean_dec_ref_known(v___x_4311_, 2);
v___y_4290_ = v___x_4382_;
goto v___jp_4289_;
}
else
{
lean_inc_ref(v_code_4374_);
v___y_4348_ = v___x_4376_;
v___y_4349_ = v___x_4379_;
v___y_4350_ = v_options_4370_;
v___y_4351_ = v_code_4374_;
v___y_4352_ = v___x_4377_;
goto v___jp_4347_;
}
}
else
{
lean_inc_ref(v_code_4374_);
v___y_4348_ = v___x_4376_;
v___y_4349_ = v___x_4379_;
v___y_4350_ = v_options_4370_;
v___y_4351_ = v_code_4374_;
v___y_4352_ = v___x_4377_;
goto v___jp_4347_;
}
}
}
else
{
lean_object* v___x_4383_; lean_object* v___x_4384_; 
lean_dec_ref(v___f_4286_);
v___x_4383_ = lean_box(1);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_UnreachableBranches_updateCurrFnSummary___redArg(v___x_4383_, v___x_4311_, v___y_4264_, v___y_4268_);
v___x_4384_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4384_, 0, _res.v0);
}
lean_dec_ref_known(v___x_4311_, 2);
v___y_4290_ = v___x_4384_;
goto v___jp_4289_;
}
}
}
else
{
uint8_t v_tag_4391_; 
lean_dec_ref(v___f_4286_);
lean_dec(v_a_4261_);
v_tag_4391_ = 1;
struct lean_results_1 _res = {v___y_4287_, v_tag_4391_};
return _res;
}
}
}
v___jp_4270_:
{
lean_object* v___x_4272_; lean_object* v___x_4273_; 
v___x_4272_ = lean_unsigned_to_nat(1u);
v___x_4273_ = lean_nat_add(v_a_4261_, v___x_4272_);
lean_dec(v_a_4261_);
lean_inc_ref(v_a_4271_);
v_a_4261_ = v___x_4273_;
v_b_4262_ = v_a_4271_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___boxed(lean_object* v_upperBound_4392_, lean_object* v___x_4393_, lean_object* v_a_4394_, lean_object* v_b_4395_, lean_object* v___y_4396_, lean_object* v___y_4397_, lean_object* v___y_4398_, lean_object* v___y_4399_, lean_object* v___y_4400_, lean_object* v___y_4401_, lean_object* v___y_4402_){
_start:
{
lean_object* v_res_4403_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg(v_upperBound_4392_, v___x_4393_, v_a_4394_, v_b_4395_, v___y_4396_, v___y_4397_, v___y_4398_, v___y_4399_, v___y_4400_, v___y_4401_);
v_res_4403_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4403_, 0, _res.v0);
}
lean_dec(v___y_4401_);
lean_dec_ref(v___y_4400_);
lean_dec(v___y_4399_);
lean_dec_ref(v___y_4398_);
lean_dec(v___y_4397_);
lean_dec_ref(v___y_4396_);
lean_dec_ref(v___x_4393_);
lean_dec(v_upperBound_4392_);
return v_res_4403_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_UnreachableBranches_inferStep(lean_object* v_a_4404_, lean_object* v_a_4405_, lean_object* v_a_4406_, lean_object* v_a_4407_, lean_object* v_a_4408_, lean_object* v_a_4409_){
_start:
{
lean_object* v_decls_4411_; lean_object* v___x_4412_; lean_object* v___x_4413_; lean_object* v___x_4414_; lean_object* v___y_4415_; uint8_t v___y_4416_; 
v_decls_4411_ = lean_ctor_get(v_a_4404_, 0);
v___x_4412_ = lean_array_get_size(v_decls_4411_);
v___x_4413_ = lean_unsigned_to_nat(0u);
v___x_4414_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__0));
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg(v___x_4412_, v_decls_4411_, v___x_4413_, v___x_4414_, v_a_4404_, v_a_4405_, v_a_4406_, v_a_4407_, v_a_4408_, v_a_4409_);
v___y_4415_ = _res.v0;
v___y_4416_ = _res.v1;
}
if (v___y_4416_ == 0)
{
lean_object* v_fst_4417_; 
v_fst_4417_ = lean_ctor_get(v___y_4415_, 0);
lean_inc(v_fst_4417_);
lean_dec(v___y_4415_);
if (!lean_is_scalar(v_fst_4417_))
{
lean_object* v_val_4421_; uint8_t v_tag_4422_; 
v_val_4421_ = lean_ctor_get(v_fst_4417_, 0);
lean_inc(v_val_4421_);
lean_dec_ref_known(v_fst_4417_, 1);
v_tag_4422_ = 0;
struct lean_results_1 _res = {v_val_4421_, v_tag_4422_};
return _res;
}
else
{
uint8_t v___x_4418_; uint8_t v_tag_4419_; lean_object* v___x_4420_; 
v___x_4418_ = 0;
v_tag_4419_ = 0;
v___x_4420_ = lean_box(v___x_4418_);
struct lean_results_1 _res = {v___x_4420_, v_tag_4419_};
return _res;
}
}
else
{
uint8_t v_tag_4423_; 
v_tag_4423_ = 1;
struct lean_results_1 _res = {v___y_4415_, v_tag_4423_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_inferStep___boxed(lean_object* v_a_4424_, lean_object* v_a_4425_, lean_object* v_a_4426_, lean_object* v_a_4427_, lean_object* v_a_4428_, lean_object* v_a_4429_, lean_object* v_a_4430_){
_start:
{
lean_object* v_res_4431_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_UnreachableBranches_inferStep(v_a_4424_, v_a_4425_, v_a_4426_, v_a_4427_, v_a_4428_, v_a_4429_);
v_res_4431_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4431_, 0, _res.v0);
}
lean_dec(v_a_4429_);
lean_dec_ref(v_a_4428_);
lean_dec(v_a_4427_);
lean_dec_ref(v_a_4426_);
lean_dec(v_a_4425_);
lean_dec_ref(v_a_4424_);
return v_res_4431_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__3(lean_object* v_00_u03b1_4432_, lean_object* v_x_4433_, lean_object* v___y_4434_, lean_object* v___y_4435_, lean_object* v___y_4436_, lean_object* v___y_4437_, lean_object* v___y_4438_, lean_object* v___y_4439_){
_start:
{
return l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__3___redArg(v_x_4433_);
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__3___boxed(lean_object* v_00_u03b1_4443_, lean_object* v_x_4444_, lean_object* v___y_4445_, lean_object* v___y_4446_, lean_object* v___y_4447_, lean_object* v___y_4448_, lean_object* v___y_4449_, lean_object* v___y_4450_, lean_object* v___y_4451_){
_start:
{
lean_object* v_res_4452_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__3(v_00_u03b1_4443_, v_x_4444_, v___y_4445_, v___y_4446_, v___y_4447_, v___y_4448_, v___y_4449_, v___y_4450_);
v_res_4452_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4452_, 0, _res.v0);
}
lean_dec(v___y_4450_);
lean_dec_ref(v___y_4449_);
lean_dec(v___y_4448_);
lean_dec_ref(v___y_4447_);
lean_dec(v___y_4446_);
lean_dec_ref(v___y_4445_);
lean_dec_ref(v_x_4444_);
return v_res_4452_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3(lean_object* v_upperBound_4453_, lean_object* v___x_4454_, lean_object* v_inst_4455_, lean_object* v_R_4456_, lean_object* v_a_4457_, lean_object* v_b_4458_, lean_object* v_c_4459_, lean_object* v___y_4460_, lean_object* v___y_4461_, lean_object* v___y_4462_, lean_object* v___y_4463_, lean_object* v___y_4464_, lean_object* v___y_4465_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg(v_upperBound_4453_, v___x_4454_, v_a_4457_, v_b_4458_, v___y_4460_, v___y_4461_, v___y_4462_, v___y_4463_, v___y_4464_, v___y_4465_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___boxed(lean_object* v_upperBound_4469_, lean_object* v___x_4470_, lean_object* v_inst_4471_, lean_object* v_R_4472_, lean_object* v_a_4473_, lean_object* v_b_4474_, lean_object* v_c_4475_, lean_object* v___y_4476_, lean_object* v___y_4477_, lean_object* v___y_4478_, lean_object* v___y_4479_, lean_object* v___y_4480_, lean_object* v___y_4481_, lean_object* v___y_4482_){
_start:
{
lean_object* v_res_4483_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3(v_upperBound_4469_, v___x_4470_, v_inst_4471_, v_R_4472_, v_a_4473_, v_b_4474_, v_c_4475_, v___y_4476_, v___y_4477_, v___y_4478_, v___y_4479_, v___y_4480_, v___y_4481_);
v_res_4483_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4483_, 0, _res.v0);
}
lean_dec(v___y_4481_);
lean_dec_ref(v___y_4480_);
lean_dec(v___y_4479_);
lean_dec_ref(v___y_4478_);
lean_dec(v___y_4477_);
lean_dec_ref(v___y_4476_);
lean_dec_ref(v___x_4470_);
lean_dec(v_upperBound_4469_);
return v_res_4483_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2(lean_object* v_oldTraces_4484_, lean_object* v_data_4485_, lean_object* v_ref_4486_, lean_object* v_msg_4487_, lean_object* v___y_4488_, lean_object* v___y_4489_, lean_object* v___y_4490_, lean_object* v___y_4491_, lean_object* v___y_4492_, lean_object* v___y_4493_){
_start:
{
return l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg(v_oldTraces_4484_, v_data_4485_, v_ref_4486_, v_msg_4487_, v___y_4490_, v___y_4491_, v___y_4492_, v___y_4493_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___boxed(lean_object* v_oldTraces_4497_, lean_object* v_data_4498_, lean_object* v_ref_4499_, lean_object* v_msg_4500_, lean_object* v___y_4501_, lean_object* v___y_4502_, lean_object* v___y_4503_, lean_object* v___y_4504_, lean_object* v___y_4505_, lean_object* v___y_4506_, lean_object* v___y_4507_){
_start:
{
lean_object* v_res_4508_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2(v_oldTraces_4497_, v_data_4498_, v_ref_4499_, v_msg_4500_, v___y_4501_, v___y_4502_, v___y_4503_, v___y_4504_, v___y_4505_, v___y_4506_);
v_res_4508_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4508_, 0, _res.v0);
}
lean_dec(v___y_4506_);
lean_dec_ref(v___y_4505_);
lean_dec(v___y_4504_);
lean_dec_ref(v___y_4503_);
lean_dec(v___y_4502_);
lean_dec_ref(v___y_4501_);
return v_res_4508_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__1___redArg(lean_object* v_cls_4511_, lean_object* v_msg_4512_, lean_object* v___y_4513_, lean_object* v___y_4514_, lean_object* v___y_4515_, lean_object* v___y_4516_){
_start:
{
lean_object* v_ref_4518_; lean_object* v___x_4519_; lean_object* v_env_4520_; lean_object* v___x_4521_; lean_object* v___y_4522_; uint8_t v___y_4523_; 
v_ref_4518_ = lean_ctor_get(v___y_4515_, 2);
v___x_4519_ = lean_st_ref_get(v___y_4516_);
v_env_4520_ = lean_ctor_get(v___x_4519_, 0);
lean_inc_ref(v_env_4520_);
lean_dec(v___x_4519_);
v___x_4521_ = lean_st_ref_get(v___y_4514_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getPurity___redArg(v___y_4513_);
v___y_4522_ = _res.v0;
v___y_4523_ = _res.v1;
}
if (v___y_4523_ == 0)
{
lean_object* v_lctx_4524_; lean_object* v___x_4526_; uint8_t v_isShared_4527_; uint8_t v_isSharedCheck_4575_; 
v_lctx_4524_ = lean_ctor_get(v___x_4521_, 0);
v_isSharedCheck_4575_ = !lean_is_exclusive(v___x_4521_);
if (v_isSharedCheck_4575_ == 0)
{
lean_object* v_unused_4576_; 
v_unused_4576_ = lean_ctor_get(v___x_4521_, 1);
lean_dec(v_unused_4576_);
v___x_4526_ = v___x_4521_;
v_isShared_4527_ = v_isSharedCheck_4575_;
goto v_resetjp_4525_;
}
else
{
lean_inc(v_lctx_4524_);
lean_dec(v___x_4521_);
v___x_4526_ = lean_box(0);
v_isShared_4527_ = v_isSharedCheck_4575_;
goto v_resetjp_4525_;
}
v_resetjp_4525_:
{
uint8_t v___x_4528_; lean_object* v___x_4529_; lean_object* v___x_4530_; lean_object* v___x_4531_; lean_object* v___x_4532_; lean_object* v___x_4534_; 
v___x_4528_ = lean_unbox(v___y_4522_);
lean_dec(v___y_4522_);
v___x_4529_ = l_Lean_Compiler_LCNF_LCtx_toLocalContext(v_lctx_4524_, v___x_4528_);
lean_dec_ref(v_lctx_4524_);
v___x_4530_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_4515_);
v___x_4531_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg___closed__1);
v___x_4532_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_4532_, 0, v_env_4520_);
lean_ctor_set(v___x_4532_, 1, v___x_4531_);
lean_ctor_set(v___x_4532_, 2, v___x_4529_);
lean_ctor_set(v___x_4532_, 3, v___x_4530_);
if (v_isShared_4527_ == 0)
{
lean_ctor_set_tag(v___x_4526_, 4);
lean_ctor_set(v___x_4526_, 1, v_msg_4512_);
lean_ctor_set(v___x_4526_, 0, v___x_4532_);
v___x_4534_ = v___x_4526_;
goto v_reusejp_4533_;
}
else
{
lean_object* v_reuseFailAlloc_4574_; 
v_reuseFailAlloc_4574_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4574_, 0, v___x_4532_);
lean_ctor_set(v_reuseFailAlloc_4574_, 1, v_msg_4512_);
v___x_4534_ = v_reuseFailAlloc_4574_;
goto v_reusejp_4533_;
}
v_reusejp_4533_:
{
lean_object* v___x_4535_; lean_object* v_traceState_4536_; lean_object* v_env_4537_; lean_object* v_nextMacroScope_4538_; lean_object* v_ngen_4539_; lean_object* v_auxDeclNGen_4540_; lean_object* v_cache_4541_; lean_object* v_recordedDeps_4542_; lean_object* v_messages_4543_; lean_object* v_infoState_4544_; lean_object* v_snapshotTasks_4545_; lean_object* v___x_4547_; uint8_t v_isShared_4548_; uint8_t v_isSharedCheck_4573_; 
v___x_4535_ = lean_st_ref_take(v___y_4516_);
v_traceState_4536_ = lean_ctor_get(v___x_4535_, 4);
v_env_4537_ = lean_ctor_get(v___x_4535_, 0);
v_nextMacroScope_4538_ = lean_ctor_get(v___x_4535_, 1);
v_ngen_4539_ = lean_ctor_get(v___x_4535_, 2);
v_auxDeclNGen_4540_ = lean_ctor_get(v___x_4535_, 3);
v_cache_4541_ = lean_ctor_get(v___x_4535_, 5);
v_recordedDeps_4542_ = lean_ctor_get(v___x_4535_, 6);
v_messages_4543_ = lean_ctor_get(v___x_4535_, 7);
v_infoState_4544_ = lean_ctor_get(v___x_4535_, 8);
v_snapshotTasks_4545_ = lean_ctor_get(v___x_4535_, 9);
v_isSharedCheck_4573_ = !lean_is_exclusive(v___x_4535_);
if (v_isSharedCheck_4573_ == 0)
{
v___x_4547_ = v___x_4535_;
v_isShared_4548_ = v_isSharedCheck_4573_;
goto v_resetjp_4546_;
}
else
{
lean_inc(v_snapshotTasks_4545_);
lean_inc(v_infoState_4544_);
lean_inc(v_messages_4543_);
lean_inc(v_recordedDeps_4542_);
lean_inc(v_cache_4541_);
lean_inc(v_traceState_4536_);
lean_inc(v_auxDeclNGen_4540_);
lean_inc(v_ngen_4539_);
lean_inc(v_nextMacroScope_4538_);
lean_inc(v_env_4537_);
lean_dec(v___x_4535_);
v___x_4547_ = lean_box(0);
v_isShared_4548_ = v_isSharedCheck_4573_;
goto v_resetjp_4546_;
}
v_resetjp_4546_:
{
uint64_t v_tid_4549_; lean_object* v_traces_4550_; lean_object* v___x_4552_; uint8_t v_isShared_4553_; uint8_t v_isSharedCheck_4572_; 
v_tid_4549_ = lean_ctor_get_uint64(v_traceState_4536_, sizeof(void*)*1);
v_traces_4550_ = lean_ctor_get(v_traceState_4536_, 0);
v_isSharedCheck_4572_ = !lean_is_exclusive(v_traceState_4536_);
if (v_isSharedCheck_4572_ == 0)
{
v___x_4552_ = v_traceState_4536_;
v_isShared_4553_ = v_isSharedCheck_4572_;
goto v_resetjp_4551_;
}
else
{
lean_inc(v_traces_4550_);
lean_dec(v_traceState_4536_);
v___x_4552_ = lean_box(0);
v_isShared_4553_ = v_isSharedCheck_4572_;
goto v_resetjp_4551_;
}
v_resetjp_4551_:
{
lean_object* v___x_4554_; lean_object* v___x_4555_; double v___x_4556_; uint8_t v___x_4557_; lean_object* v___x_4558_; lean_object* v___x_4559_; lean_object* v___x_4560_; lean_object* v___x_4561_; lean_object* v___x_4562_; lean_object* v___x_4563_; lean_object* v___x_4565_; 
v___x_4554_ = lean_box(0);
v___x_4555_ = lean_box(0);
v___x_4556_ = lean_float_of_bits(0ULL);
v___x_4557_ = 0;
v___x_4558_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__3));
v___x_4559_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_4559_, 0, v_cls_4511_);
lean_ctor_set(v___x_4559_, 1, v___x_4555_);
lean_ctor_set(v___x_4559_, 2, v___x_4558_);
lean_ctor_set_float(v___x_4559_, sizeof(void*)*3, v___x_4556_);
lean_ctor_set_float(v___x_4559_, sizeof(void*)*3 + 8, v___x_4556_);
lean_ctor_set_uint8(v___x_4559_, sizeof(void*)*3 + 16, v___x_4557_);
v___x_4560_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__1___redArg___closed__0));
v___x_4561_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_4561_, 0, v___x_4559_);
lean_ctor_set(v___x_4561_, 1, v___x_4534_);
lean_ctor_set(v___x_4561_, 2, v___x_4560_);
lean_inc(v_ref_4518_);
v___x_4562_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4562_, 0, v_ref_4518_);
lean_ctor_set(v___x_4562_, 1, v___x_4561_);
v___x_4563_ = l_Lean_PersistentArray_push___redArg(v_traces_4550_, v___x_4562_);
if (v_isShared_4553_ == 0)
{
lean_ctor_set(v___x_4552_, 0, v___x_4563_);
v___x_4565_ = v___x_4552_;
goto v_reusejp_4564_;
}
else
{
lean_object* v_reuseFailAlloc_4571_; 
v_reuseFailAlloc_4571_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_4571_, 0, v___x_4563_);
lean_ctor_set_uint64(v_reuseFailAlloc_4571_, sizeof(void*)*1, v_tid_4549_);
v___x_4565_ = v_reuseFailAlloc_4571_;
goto v_reusejp_4564_;
}
v_reusejp_4564_:
{
lean_object* v___x_4567_; 
if (v_isShared_4548_ == 0)
{
lean_ctor_set(v___x_4547_, 4, v___x_4565_);
v___x_4567_ = v___x_4547_;
goto v_reusejp_4566_;
}
else
{
lean_object* v_reuseFailAlloc_4570_; 
v_reuseFailAlloc_4570_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4570_, 0, v_env_4537_);
lean_ctor_set(v_reuseFailAlloc_4570_, 1, v_nextMacroScope_4538_);
lean_ctor_set(v_reuseFailAlloc_4570_, 2, v_ngen_4539_);
lean_ctor_set(v_reuseFailAlloc_4570_, 3, v_auxDeclNGen_4540_);
lean_ctor_set(v_reuseFailAlloc_4570_, 4, v___x_4565_);
lean_ctor_set(v_reuseFailAlloc_4570_, 5, v_cache_4541_);
lean_ctor_set(v_reuseFailAlloc_4570_, 6, v_recordedDeps_4542_);
lean_ctor_set(v_reuseFailAlloc_4570_, 7, v_messages_4543_);
lean_ctor_set(v_reuseFailAlloc_4570_, 8, v_infoState_4544_);
lean_ctor_set(v_reuseFailAlloc_4570_, 9, v_snapshotTasks_4545_);
v___x_4567_ = v_reuseFailAlloc_4570_;
goto v_reusejp_4566_;
}
v_reusejp_4566_:
{
lean_object* v___x_4568_; uint8_t v_tag_4569_; 
v___x_4568_ = lean_st_ref_put(v___y_4516_, v___x_4567_);
v_tag_4569_ = 0;
struct lean_results_1 _res = {v___x_4554_, v_tag_4569_};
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
uint8_t v_tag_4577_; 
lean_dec(v___x_4521_);
lean_dec_ref(v_env_4520_);
lean_dec_ref(v_msg_4512_);
lean_dec(v_cls_4511_);
v_tag_4577_ = 1;
struct lean_results_1 _res = {v___y_4522_, v_tag_4577_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__1___redArg___boxed(lean_object* v_cls_4578_, lean_object* v_msg_4579_, lean_object* v___y_4580_, lean_object* v___y_4581_, lean_object* v___y_4582_, lean_object* v___y_4583_, lean_object* v___y_4584_){
_start:
{
lean_object* v_res_4585_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__1___redArg(v_cls_4578_, v_msg_4579_, v___y_4580_, v___y_4581_, v___y_4582_, v___y_4583_);
v_res_4585_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4585_, 0, _res.v0);
}
lean_dec(v___y_4583_);
lean_dec_ref(v___y_4582_);
lean_dec(v___y_4581_);
lean_dec_ref(v___y_4580_);
return v_res_4585_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__1(lean_object* v_cls_4586_, lean_object* v_msg_4587_, lean_object* v___y_4588_, lean_object* v___y_4589_, lean_object* v___y_4590_, lean_object* v___y_4591_, lean_object* v___y_4592_, lean_object* v___y_4593_){
_start:
{
return l_Lean_addTrace___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__1___redArg(v_cls_4586_, v_msg_4587_, v___y_4590_, v___y_4591_, v___y_4592_, v___y_4593_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__1___boxed(lean_object* v_cls_4597_, lean_object* v_msg_4598_, lean_object* v___y_4599_, lean_object* v___y_4600_, lean_object* v___y_4601_, lean_object* v___y_4602_, lean_object* v___y_4603_, lean_object* v___y_4604_, lean_object* v___y_4605_){
_start:
{
lean_object* v_res_4606_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__1(v_cls_4597_, v_msg_4598_, v___y_4599_, v___y_4600_, v___y_4601_, v___y_4602_, v___y_4603_, v___y_4604_);
v_res_4606_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4606_, 0, _res.v0);
}
lean_dec(v___y_4604_);
lean_dec_ref(v___y_4603_);
lean_dec(v___y_4602_);
lean_dec_ref(v___y_4601_);
lean_dec(v___y_4600_);
lean_dec_ref(v___y_4599_);
return v_res_4606_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__0___closed__0(void){
_start:
{
lean_object* v___x_4607_; lean_object* v___x_4608_; lean_object* v___x_4609_; 
v___x_4607_ = lean_box(0);
v___x_4608_ = lean_unsigned_to_nat(16u);
v___x_4609_ = lean_mk_array(v___x_4608_, v___x_4607_);
return v___x_4609_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__0___closed__1(void){
_start:
{
lean_object* v___x_4610_; lean_object* v___x_4611_; lean_object* v___x_4612_; 
v___x_4610_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__0___closed__0, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__0___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__0___closed__0);
v___x_4611_ = lean_unsigned_to_nat(0u);
v___x_4612_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4612_, 0, v___x_4611_);
lean_ctor_set(v___x_4612_, 1, v___x_4610_);
return v___x_4612_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__0(size_t v_sz_4613_, size_t v_i_4614_, lean_object* v_bs_4615_){
_start:
{
uint8_t v___x_4616_; 
v___x_4616_ = lean_usize_dec_lt(v_i_4614_, v_sz_4613_);
if (v___x_4616_ == 0)
{
return v_bs_4615_;
}
else
{
lean_object* v___x_4617_; lean_object* v_bs_x27_4618_; lean_object* v___x_4619_; size_t v___x_4620_; size_t v___x_4621_; lean_object* v___x_4622_; 
v___x_4617_ = lean_unsigned_to_nat(0u);
v_bs_x27_4618_ = lean_array_uset(v_bs_4615_, v_i_4614_, v___x_4617_);
v___x_4619_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__0___closed__1, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__0___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__0___closed__1);
v___x_4620_ = ((size_t)1ULL);
v___x_4621_ = lean_usize_add(v_i_4614_, v___x_4620_);
v___x_4622_ = lean_array_uset(v_bs_x27_4618_, v_i_4614_, v___x_4619_);
v_i_4614_ = v___x_4621_;
v_bs_4615_ = v___x_4622_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__0___boxed(lean_object* v_sz_4624_, lean_object* v_i_4625_, lean_object* v_bs_4626_){
_start:
{
size_t v_sz_boxed_4627_; size_t v_i_boxed_4628_; lean_object* v_res_4629_; 
v_sz_boxed_4627_ = lean_unbox_usize(v_sz_4624_);
lean_dec(v_sz_4624_);
v_i_boxed_4628_ = lean_unbox_usize(v_i_4625_);
lean_dec(v_i_4625_);
v_res_4629_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__0(v_sz_boxed_4627_, v_i_boxed_4628_, v_bs_4626_);
return v_res_4629_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_UnreachableBranches_inferMain___closed__1(void){
_start:
{
lean_object* v___x_4631_; lean_object* v___x_4632_; 
v___x_4631_ = ((lean_object*)(l_Lean_Compiler_LCNF_UnreachableBranches_inferMain___closed__0));
v___x_4632_ = l_Lean_stringToMessageData(v___x_4631_);
return v___x_4632_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_UnreachableBranches_inferMain___closed__3(void){
_start:
{
lean_object* v___x_4634_; lean_object* v___x_4635_; 
v___x_4634_ = ((lean_object*)(l_Lean_Compiler_LCNF_UnreachableBranches_inferMain___closed__2));
v___x_4635_ = l_Lean_stringToMessageData(v___x_4634_);
return v___x_4635_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_UnreachableBranches_inferMain(lean_object* v_n_4636_, lean_object* v_a_4637_, lean_object* v_a_4638_, lean_object* v_a_4639_, lean_object* v_a_4640_, lean_object* v_a_4641_, lean_object* v_a_4642_){
_start:
{
lean_object* v___x_4647_; lean_object* v_decls_4648_; lean_object* v_funVals_4649_; lean_object* v___x_4651_; uint8_t v_isShared_4652_; uint8_t v_isSharedCheck_4684_; 
v___x_4647_ = lean_st_ref_take(v_a_4638_);
v_decls_4648_ = lean_ctor_get(v_a_4637_, 0);
v_funVals_4649_ = lean_ctor_get(v___x_4647_, 1);
v_isSharedCheck_4684_ = !lean_is_exclusive(v___x_4647_);
if (v_isSharedCheck_4684_ == 0)
{
lean_object* v_unused_4685_; 
v_unused_4685_ = lean_ctor_get(v___x_4647_, 0);
lean_dec(v_unused_4685_);
v___x_4651_ = v___x_4647_;
v_isShared_4652_ = v_isSharedCheck_4684_;
goto v_resetjp_4650_;
}
else
{
lean_inc(v_funVals_4649_);
lean_dec(v___x_4647_);
v___x_4651_ = lean_box(0);
v_isShared_4652_ = v_isSharedCheck_4684_;
goto v_resetjp_4650_;
}
v___jp_4644_:
{
lean_object* v___x_4645_; uint8_t v_tag_4646_; 
v___x_4645_ = lean_box(0);
v_tag_4646_ = 0;
struct lean_results_1 _res = {v___x_4645_, v_tag_4646_};
return _res;
}
v_resetjp_4650_:
{
size_t v_sz_4653_; size_t v___x_4654_; lean_object* v___x_4655_; lean_object* v___x_4657_; 
v_sz_4653_ = lean_array_size(v_decls_4648_);
v___x_4654_ = ((size_t)0ULL);
lean_inc_ref(v_decls_4648_);
v___x_4655_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__0(v_sz_4653_, v___x_4654_, v_decls_4648_);
if (v_isShared_4652_ == 0)
{
lean_ctor_set(v___x_4651_, 0, v___x_4655_);
v___x_4657_ = v___x_4651_;
goto v_reusejp_4656_;
}
else
{
lean_object* v_reuseFailAlloc_4683_; 
v_reuseFailAlloc_4683_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4683_, 0, v___x_4655_);
lean_ctor_set(v_reuseFailAlloc_4683_, 1, v_funVals_4649_);
v___x_4657_ = v_reuseFailAlloc_4683_;
goto v_reusejp_4656_;
}
v_reusejp_4656_:
{
lean_object* v___x_4658_; lean_object* v___y_4659_; uint8_t v___y_4660_; 
v___x_4658_ = lean_st_ref_put(v_a_4638_, v___x_4657_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_UnreachableBranches_inferStep(v_a_4637_, v_a_4638_, v_a_4639_, v_a_4640_, v_a_4641_, v_a_4642_);
v___y_4659_ = _res.v0;
v___y_4660_ = _res.v1;
}
if (v___y_4660_ == 0)
{
uint8_t v___x_4661_; 
v___x_4661_ = lean_unbox(v___y_4659_);
lean_dec(v___y_4659_);
if (v___x_4661_ == 0)
{
lean_object* v_toCold_4662_; lean_object* v_options_4663_; uint8_t v_hasTrace_4664_; 
v_toCold_4662_ = lean_ctor_get(v_a_4641_, 0);
v_options_4663_ = lean_ctor_get(v_toCold_4662_, 2);
v_hasTrace_4664_ = lean_ctor_get_uint8(v_options_4663_, sizeof(void*)*1);
if (v_hasTrace_4664_ == 0)
{
lean_dec(v_n_4636_);
goto v___jp_4644_;
}
else
{
lean_object* v_inheritedTraceOptions_4665_; lean_object* v___x_4666_; lean_object* v___x_4667_; uint8_t v___x_4668_; 
v_inheritedTraceOptions_4665_ = lean_ctor_get(v_toCold_4662_, 11);
v___x_4666_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__2));
v___x_4667_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__6, &l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__6_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__6);
v___x_4668_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4665_, v_options_4663_, v___x_4667_);
if (v___x_4668_ == 0)
{
lean_dec(v_n_4636_);
goto v___jp_4644_;
}
else
{
lean_object* v___x_4669_; lean_object* v___x_4670_; lean_object* v___x_4671_; lean_object* v___x_4672_; lean_object* v___x_4673_; lean_object* v___x_4674_; lean_object* v___x_4675_; lean_object* v___y_4676_; uint8_t v___y_4677_; 
v___x_4669_ = lean_obj_once(&l_Lean_Compiler_LCNF_UnreachableBranches_inferMain___closed__1, &l_Lean_Compiler_LCNF_UnreachableBranches_inferMain___closed__1_once, _init_l_Lean_Compiler_LCNF_UnreachableBranches_inferMain___closed__1);
v___x_4670_ = l_Nat_reprFast(v_n_4636_);
lean_dec(v_n_4636_);
v___x_4671_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4671_, 0, v___x_4670_);
v___x_4672_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4672_, 0, v___x_4671_);
v___x_4673_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4673_, 0, v___x_4669_);
lean_ctor_set(v___x_4673_, 1, v___x_4672_);
v___x_4674_ = lean_obj_once(&l_Lean_Compiler_LCNF_UnreachableBranches_inferMain___closed__3, &l_Lean_Compiler_LCNF_UnreachableBranches_inferMain___closed__3_once, _init_l_Lean_Compiler_LCNF_UnreachableBranches_inferMain___closed__3);
v___x_4675_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4675_, 0, v___x_4673_);
lean_ctor_set(v___x_4675_, 1, v___x_4674_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__1___redArg(v___x_4666_, v___x_4675_, v_a_4639_, v_a_4640_, v_a_4641_, v_a_4642_);
v___y_4676_ = _res.v0;
v___y_4677_ = _res.v1;
}
if (v___y_4677_ == 0)
{
lean_dec(v___y_4676_);
goto v___jp_4644_;
}
else
{
struct lean_results_1 _res = {v___y_4676_, v___y_4677_};
return _res;
}
}
}
}
else
{
lean_object* v___x_4678_; lean_object* v___x_4679_; 
v___x_4678_ = lean_unsigned_to_nat(1u);
v___x_4679_ = lean_nat_add(v_n_4636_, v___x_4678_);
lean_dec(v_n_4636_);
v_n_4636_ = v___x_4679_;
goto _start;
}
}
else
{
uint8_t v_tag_4682_; 
lean_dec(v_n_4636_);
v_tag_4682_ = 1;
struct lean_results_1 _res = {v___y_4659_, v_tag_4682_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_inferMain___boxed(lean_object* v_n_4686_, lean_object* v_a_4687_, lean_object* v_a_4688_, lean_object* v_a_4689_, lean_object* v_a_4690_, lean_object* v_a_4691_, lean_object* v_a_4692_, lean_object* v_a_4693_){
_start:
{
lean_object* v_res_4694_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_UnreachableBranches_inferMain(v_n_4686_, v_a_4687_, v_a_4688_, v_a_4689_, v_a_4690_, v_a_4691_, v_a_4692_);
v_res_4694_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4694_, 0, _res.v0);
}
lean_dec(v_a_4692_);
lean_dec_ref(v_a_4691_);
lean_dec(v_a_4690_);
lean_dec_ref(v_a_4689_);
lean_dec(v_a_4688_);
lean_dec_ref(v_a_4687_);
return v_res_4694_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__0___closed__0(void){
_start:
{
lean_object* v___x_4695_; 
v___x_4695_ = l_Lean_Compiler_LCNF_instInhabitedCode_default__1___redArg();
return v___x_4695_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__0(lean_object* v_msg_4696_){
_start:
{
lean_object* v___x_4697_; lean_object* v___x_4698_; 
v___x_4697_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__0___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__0___closed__0);
v___x_4698_ = lean_panic_fn_borrowed(v___x_4697_, v_msg_4696_);
return v___x_4698_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__2(lean_object* v_cls_4699_, lean_object* v_msg_4700_, lean_object* v___y_4701_, lean_object* v___y_4702_, lean_object* v___y_4703_, lean_object* v___y_4704_){
_start:
{
lean_object* v_ref_4706_; lean_object* v___x_4707_; lean_object* v_env_4708_; lean_object* v___x_4709_; lean_object* v___y_4710_; uint8_t v___y_4711_; 
v_ref_4706_ = lean_ctor_get(v___y_4703_, 2);
v___x_4707_ = lean_st_ref_get(v___y_4704_);
v_env_4708_ = lean_ctor_get(v___x_4707_, 0);
lean_inc_ref(v_env_4708_);
lean_dec(v___x_4707_);
v___x_4709_ = lean_st_ref_get(v___y_4702_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getPurity___redArg(v___y_4701_);
v___y_4710_ = _res.v0;
v___y_4711_ = _res.v1;
}
if (v___y_4711_ == 0)
{
lean_object* v_lctx_4712_; lean_object* v___x_4714_; uint8_t v_isShared_4715_; uint8_t v_isSharedCheck_4763_; 
v_lctx_4712_ = lean_ctor_get(v___x_4709_, 0);
v_isSharedCheck_4763_ = !lean_is_exclusive(v___x_4709_);
if (v_isSharedCheck_4763_ == 0)
{
lean_object* v_unused_4764_; 
v_unused_4764_ = lean_ctor_get(v___x_4709_, 1);
lean_dec(v_unused_4764_);
v___x_4714_ = v___x_4709_;
v_isShared_4715_ = v_isSharedCheck_4763_;
goto v_resetjp_4713_;
}
else
{
lean_inc(v_lctx_4712_);
lean_dec(v___x_4709_);
v___x_4714_ = lean_box(0);
v_isShared_4715_ = v_isSharedCheck_4763_;
goto v_resetjp_4713_;
}
v_resetjp_4713_:
{
uint8_t v___x_4716_; lean_object* v___x_4717_; lean_object* v___x_4718_; lean_object* v___x_4719_; lean_object* v___x_4720_; lean_object* v___x_4722_; 
v___x_4716_ = lean_unbox(v___y_4710_);
lean_dec(v___y_4710_);
v___x_4717_ = l_Lean_Compiler_LCNF_LCtx_toLocalContext(v_lctx_4712_, v___x_4716_);
lean_dec_ref(v_lctx_4712_);
v___x_4718_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_4703_);
v___x_4719_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2_spec__2___redArg___closed__1);
v___x_4720_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_4720_, 0, v_env_4708_);
lean_ctor_set(v___x_4720_, 1, v___x_4719_);
lean_ctor_set(v___x_4720_, 2, v___x_4717_);
lean_ctor_set(v___x_4720_, 3, v___x_4718_);
if (v_isShared_4715_ == 0)
{
lean_ctor_set_tag(v___x_4714_, 4);
lean_ctor_set(v___x_4714_, 1, v_msg_4700_);
lean_ctor_set(v___x_4714_, 0, v___x_4720_);
v___x_4722_ = v___x_4714_;
goto v_reusejp_4721_;
}
else
{
lean_object* v_reuseFailAlloc_4762_; 
v_reuseFailAlloc_4762_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4762_, 0, v___x_4720_);
lean_ctor_set(v_reuseFailAlloc_4762_, 1, v_msg_4700_);
v___x_4722_ = v_reuseFailAlloc_4762_;
goto v_reusejp_4721_;
}
v_reusejp_4721_:
{
lean_object* v___x_4723_; lean_object* v_traceState_4724_; lean_object* v_env_4725_; lean_object* v_nextMacroScope_4726_; lean_object* v_ngen_4727_; lean_object* v_auxDeclNGen_4728_; lean_object* v_cache_4729_; lean_object* v_recordedDeps_4730_; lean_object* v_messages_4731_; lean_object* v_infoState_4732_; lean_object* v_snapshotTasks_4733_; lean_object* v___x_4735_; uint8_t v_isShared_4736_; uint8_t v_isSharedCheck_4761_; 
v___x_4723_ = lean_st_ref_take(v___y_4704_);
v_traceState_4724_ = lean_ctor_get(v___x_4723_, 4);
v_env_4725_ = lean_ctor_get(v___x_4723_, 0);
v_nextMacroScope_4726_ = lean_ctor_get(v___x_4723_, 1);
v_ngen_4727_ = lean_ctor_get(v___x_4723_, 2);
v_auxDeclNGen_4728_ = lean_ctor_get(v___x_4723_, 3);
v_cache_4729_ = lean_ctor_get(v___x_4723_, 5);
v_recordedDeps_4730_ = lean_ctor_get(v___x_4723_, 6);
v_messages_4731_ = lean_ctor_get(v___x_4723_, 7);
v_infoState_4732_ = lean_ctor_get(v___x_4723_, 8);
v_snapshotTasks_4733_ = lean_ctor_get(v___x_4723_, 9);
v_isSharedCheck_4761_ = !lean_is_exclusive(v___x_4723_);
if (v_isSharedCheck_4761_ == 0)
{
v___x_4735_ = v___x_4723_;
v_isShared_4736_ = v_isSharedCheck_4761_;
goto v_resetjp_4734_;
}
else
{
lean_inc(v_snapshotTasks_4733_);
lean_inc(v_infoState_4732_);
lean_inc(v_messages_4731_);
lean_inc(v_recordedDeps_4730_);
lean_inc(v_cache_4729_);
lean_inc(v_traceState_4724_);
lean_inc(v_auxDeclNGen_4728_);
lean_inc(v_ngen_4727_);
lean_inc(v_nextMacroScope_4726_);
lean_inc(v_env_4725_);
lean_dec(v___x_4723_);
v___x_4735_ = lean_box(0);
v_isShared_4736_ = v_isSharedCheck_4761_;
goto v_resetjp_4734_;
}
v_resetjp_4734_:
{
uint64_t v_tid_4737_; lean_object* v_traces_4738_; lean_object* v___x_4740_; uint8_t v_isShared_4741_; uint8_t v_isSharedCheck_4760_; 
v_tid_4737_ = lean_ctor_get_uint64(v_traceState_4724_, sizeof(void*)*1);
v_traces_4738_ = lean_ctor_get(v_traceState_4724_, 0);
v_isSharedCheck_4760_ = !lean_is_exclusive(v_traceState_4724_);
if (v_isSharedCheck_4760_ == 0)
{
v___x_4740_ = v_traceState_4724_;
v_isShared_4741_ = v_isSharedCheck_4760_;
goto v_resetjp_4739_;
}
else
{
lean_inc(v_traces_4738_);
lean_dec(v_traceState_4724_);
v___x_4740_ = lean_box(0);
v_isShared_4741_ = v_isSharedCheck_4760_;
goto v_resetjp_4739_;
}
v_resetjp_4739_:
{
lean_object* v___x_4742_; lean_object* v___x_4743_; double v___x_4744_; uint8_t v___x_4745_; lean_object* v___x_4746_; lean_object* v___x_4747_; lean_object* v___x_4748_; lean_object* v___x_4749_; lean_object* v___x_4750_; lean_object* v___x_4751_; lean_object* v___x_4753_; 
v___x_4742_ = lean_box(0);
v___x_4743_ = lean_box(0);
v___x_4744_ = lean_float_of_bits(0ULL);
v___x_4745_ = 0;
v___x_4746_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__3));
v___x_4747_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_4747_, 0, v_cls_4699_);
lean_ctor_set(v___x_4747_, 1, v___x_4743_);
lean_ctor_set(v___x_4747_, 2, v___x_4746_);
lean_ctor_set_float(v___x_4747_, sizeof(void*)*3, v___x_4744_);
lean_ctor_set_float(v___x_4747_, sizeof(void*)*3 + 8, v___x_4744_);
lean_ctor_set_uint8(v___x_4747_, sizeof(void*)*3 + 16, v___x_4745_);
v___x_4748_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__1___redArg___closed__0));
v___x_4749_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_4749_, 0, v___x_4747_);
lean_ctor_set(v___x_4749_, 1, v___x_4722_);
lean_ctor_set(v___x_4749_, 2, v___x_4748_);
lean_inc(v_ref_4706_);
v___x_4750_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4750_, 0, v_ref_4706_);
lean_ctor_set(v___x_4750_, 1, v___x_4749_);
v___x_4751_ = l_Lean_PersistentArray_push___redArg(v_traces_4738_, v___x_4750_);
if (v_isShared_4741_ == 0)
{
lean_ctor_set(v___x_4740_, 0, v___x_4751_);
v___x_4753_ = v___x_4740_;
goto v_reusejp_4752_;
}
else
{
lean_object* v_reuseFailAlloc_4759_; 
v_reuseFailAlloc_4759_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_4759_, 0, v___x_4751_);
lean_ctor_set_uint64(v_reuseFailAlloc_4759_, sizeof(void*)*1, v_tid_4737_);
v___x_4753_ = v_reuseFailAlloc_4759_;
goto v_reusejp_4752_;
}
v_reusejp_4752_:
{
lean_object* v___x_4755_; 
if (v_isShared_4736_ == 0)
{
lean_ctor_set(v___x_4735_, 4, v___x_4753_);
v___x_4755_ = v___x_4735_;
goto v_reusejp_4754_;
}
else
{
lean_object* v_reuseFailAlloc_4758_; 
v_reuseFailAlloc_4758_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4758_, 0, v_env_4725_);
lean_ctor_set(v_reuseFailAlloc_4758_, 1, v_nextMacroScope_4726_);
lean_ctor_set(v_reuseFailAlloc_4758_, 2, v_ngen_4727_);
lean_ctor_set(v_reuseFailAlloc_4758_, 3, v_auxDeclNGen_4728_);
lean_ctor_set(v_reuseFailAlloc_4758_, 4, v___x_4753_);
lean_ctor_set(v_reuseFailAlloc_4758_, 5, v_cache_4729_);
lean_ctor_set(v_reuseFailAlloc_4758_, 6, v_recordedDeps_4730_);
lean_ctor_set(v_reuseFailAlloc_4758_, 7, v_messages_4731_);
lean_ctor_set(v_reuseFailAlloc_4758_, 8, v_infoState_4732_);
lean_ctor_set(v_reuseFailAlloc_4758_, 9, v_snapshotTasks_4733_);
v___x_4755_ = v_reuseFailAlloc_4758_;
goto v_reusejp_4754_;
}
v_reusejp_4754_:
{
lean_object* v___x_4756_; uint8_t v_tag_4757_; 
v___x_4756_ = lean_st_ref_put(v___y_4704_, v___x_4755_);
v_tag_4757_ = 0;
struct lean_results_1 _res = {v___x_4742_, v_tag_4757_};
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
uint8_t v_tag_4765_; 
lean_dec(v___x_4709_);
lean_dec_ref(v_env_4708_);
lean_dec_ref(v_msg_4700_);
lean_dec(v_cls_4699_);
v_tag_4765_ = 1;
struct lean_results_1 _res = {v___y_4710_, v_tag_4765_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__2___boxed(lean_object* v_cls_4766_, lean_object* v_msg_4767_, lean_object* v___y_4768_, lean_object* v___y_4769_, lean_object* v___y_4770_, lean_object* v___y_4771_, lean_object* v___y_4772_){
_start:
{
lean_object* v_res_4773_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__2(v_cls_4766_, v_msg_4767_, v___y_4768_, v___y_4769_, v___y_4770_, v___y_4771_);
v_res_4773_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4773_, 0, _res.v0);
}
lean_dec(v___y_4771_);
lean_dec_ref(v___y_4770_);
lean_dec(v___y_4769_);
lean_dec_ref(v___y_4768_);
return v_res_4773_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__4___redArg(lean_object* v_as_4774_, size_t v_i_4775_, size_t v_stop_4776_, lean_object* v_b_4777_){
_start:
{
uint8_t v___x_4779_; 
v___x_4779_ = lean_usize_dec_eq(v_i_4775_, v_stop_4776_);
if (v___x_4779_ == 0)
{
lean_object* v_fst_4780_; lean_object* v_snd_4781_; lean_object* v___x_4782_; lean_object* v_snd_4783_; lean_object* v_fst_4784_; lean_object* v_fst_4785_; lean_object* v_snd_4786_; lean_object* v___x_4788_; uint8_t v_isShared_4789_; uint8_t v_isSharedCheck_4801_; 
v_fst_4780_ = lean_ctor_get(v_b_4777_, 0);
lean_inc(v_fst_4780_);
v_snd_4781_ = lean_ctor_get(v_b_4777_, 1);
lean_inc(v_snd_4781_);
lean_dec_ref(v_b_4777_);
v___x_4782_ = lean_array_uget_borrowed(v_as_4774_, v_i_4775_);
v_snd_4783_ = lean_ctor_get(v___x_4782_, 1);
lean_inc(v_snd_4783_);
v_fst_4784_ = lean_ctor_get(v___x_4782_, 0);
v_fst_4785_ = lean_ctor_get(v_snd_4783_, 0);
v_snd_4786_ = lean_ctor_get(v_snd_4783_, 1);
v_isSharedCheck_4801_ = !lean_is_exclusive(v_snd_4783_);
if (v_isSharedCheck_4801_ == 0)
{
v___x_4788_ = v_snd_4783_;
v_isShared_4789_ = v_isSharedCheck_4801_;
goto v_resetjp_4787_;
}
else
{
lean_inc(v_snd_4786_);
lean_inc(v_fst_4785_);
lean_dec(v_snd_4783_);
v___x_4788_ = lean_box(0);
v_isShared_4789_ = v_isSharedCheck_4801_;
goto v_resetjp_4787_;
}
v_resetjp_4787_:
{
lean_object* v_fvarId_4790_; lean_object* v___x_4791_; lean_object* v___x_4792_; lean_object* v___x_4793_; lean_object* v___x_4795_; 
v_fvarId_4790_ = lean_ctor_get(v_fst_4784_, 0);
v___x_4791_ = l_Lean_Compiler_LCNF_attachCodeDecls___redArg(v_fst_4785_, v_fst_4780_);
lean_dec(v_fst_4785_);
v___x_4792_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4792_, 0, v_snd_4786_);
lean_inc(v_fvarId_4790_);
v___x_4793_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_UnreachableBranches_updateVarAssignment_spec__0___redArg(v_snd_4781_, v_fvarId_4790_, v___x_4792_);
if (v_isShared_4789_ == 0)
{
lean_ctor_set(v___x_4788_, 1, v___x_4793_);
lean_ctor_set(v___x_4788_, 0, v___x_4791_);
v___x_4795_ = v___x_4788_;
goto v_reusejp_4794_;
}
else
{
lean_object* v_reuseFailAlloc_4800_; 
v_reuseFailAlloc_4800_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4800_, 0, v___x_4791_);
lean_ctor_set(v_reuseFailAlloc_4800_, 1, v___x_4793_);
v___x_4795_ = v_reuseFailAlloc_4800_;
goto v_reusejp_4794_;
}
v_reusejp_4794_:
{
size_t v___x_4796_; size_t v___x_4797_; 
v___x_4796_ = ((size_t)1ULL);
v___x_4797_ = lean_usize_add(v_i_4775_, v___x_4796_);
v_i_4775_ = v___x_4797_;
v_b_4777_ = v___x_4795_;
goto _start;
}
}
}
else
{
uint8_t v_tag_4802_; 
v_tag_4802_ = 0;
struct lean_results_1 _res = {v_b_4777_, v_tag_4802_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__4___redArg___boxed(lean_object* v_as_4803_, lean_object* v_i_4804_, lean_object* v_stop_4805_, lean_object* v_b_4806_, lean_object* v___y_4807_){
_start:
{
size_t v_i_boxed_4808_; size_t v_stop_boxed_4809_; lean_object* v_res_4810_; 
v_i_boxed_4808_ = lean_unbox_usize(v_i_4804_);
lean_dec(v_i_4804_);
v_stop_boxed_4809_ = lean_unbox_usize(v_stop_4805_);
lean_dec(v_stop_4805_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__4___redArg(v_as_4803_, v_i_boxed_4808_, v_stop_boxed_4809_, v_b_4806_);
v_res_4810_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4810_, 0, _res.v0);
}
lean_dec_ref(v_as_4803_);
return v_res_4810_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1_spec__1___redArg(lean_object* v_a_4811_, lean_object* v_x_4812_){
_start:
{
if (!lean_is_scalar(v_x_4812_))
{
lean_object* v_key_4814_; lean_object* v_value_4815_; lean_object* v_tail_4816_; uint8_t v___x_4817_; 
v_key_4814_ = lean_ctor_get(v_x_4812_, 0);
v_value_4815_ = lean_ctor_get(v_x_4812_, 1);
v_tail_4816_ = lean_ctor_get(v_x_4812_, 2);
v___x_4817_ = l_Lean_instBEqFVarId_beq(v_key_4814_, v_a_4811_);
if (v___x_4817_ == 0)
{
v_x_4812_ = v_tail_4816_;
goto _start;
}
else
{
lean_object* v___x_4819_; 
lean_inc(v_value_4815_);
v___x_4819_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4819_, 0, v_value_4815_);
return v___x_4819_;
}
}
else
{
lean_object* v___x_4813_; 
v___x_4813_ = lean_box(0);
return v___x_4813_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1_spec__1___redArg___boxed(lean_object* v_a_4820_, lean_object* v_x_4821_){
_start:
{
lean_object* v_res_4822_; 
v_res_4822_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1_spec__1___redArg(v_a_4820_, v_x_4821_);
lean_dec(v_x_4821_);
lean_dec(v_a_4820_);
return v_res_4822_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1___redArg(lean_object* v_m_4823_, lean_object* v_a_4824_){
_start:
{
lean_object* v_buckets_4825_; lean_object* v___x_4826_; uint64_t v___x_4827_; uint64_t v___x_4828_; uint64_t v___x_4829_; uint64_t v_fold_4830_; uint64_t v___x_4831_; uint64_t v___x_4832_; uint64_t v___x_4833_; size_t v___x_4834_; size_t v___x_4835_; size_t v___x_4836_; size_t v___x_4837_; size_t v___x_4838_; lean_object* v___x_4839_; lean_object* v___x_4840_; 
v_buckets_4825_ = lean_ctor_get(v_m_4823_, 1);
v___x_4826_ = lean_array_get_size(v_buckets_4825_);
v___x_4827_ = l_Lean_instHashableFVarId_hash(v_a_4824_);
v___x_4828_ = 32ULL;
v___x_4829_ = lean_uint64_shift_right(v___x_4827_, v___x_4828_);
v_fold_4830_ = lean_uint64_xor(v___x_4827_, v___x_4829_);
v___x_4831_ = 16ULL;
v___x_4832_ = lean_uint64_shift_right(v_fold_4830_, v___x_4831_);
v___x_4833_ = lean_uint64_xor(v_fold_4830_, v___x_4832_);
v___x_4834_ = lean_uint64_to_usize(v___x_4833_);
v___x_4835_ = lean_usize_of_nat(v___x_4826_);
v___x_4836_ = ((size_t)1ULL);
v___x_4837_ = lean_usize_sub(v___x_4835_, v___x_4836_);
v___x_4838_ = lean_usize_land(v___x_4834_, v___x_4837_);
v___x_4839_ = lean_array_uget_borrowed(v_buckets_4825_, v___x_4838_);
v___x_4840_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1_spec__1___redArg(v_a_4824_, v___x_4839_);
return v___x_4840_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1___redArg___boxed(lean_object* v_m_4841_, lean_object* v_a_4842_){
_start:
{
lean_object* v_res_4843_; 
v_res_4843_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1___redArg(v_m_4841_, v_a_4842_);
lean_dec(v_a_4842_);
lean_dec_ref(v_m_4841_);
return v_res_4843_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__3_spec__4(lean_object* v_assignment_4844_, lean_object* v_as_4845_, size_t v_i_4846_, size_t v_stop_4847_, lean_object* v_b_4848_, lean_object* v___y_4849_, lean_object* v___y_4850_, lean_object* v___y_4851_, lean_object* v___y_4852_){
_start:
{
lean_object* v_a_4855_; uint8_t v___x_4860_; 
v___x_4860_ = lean_usize_dec_eq(v_i_4846_, v_stop_4847_);
if (v___x_4860_ == 0)
{
lean_object* v___x_4861_; lean_object* v_fvarId_4862_; lean_object* v___x_4863_; 
v___x_4861_ = lean_array_uget_borrowed(v_as_4845_, v_i_4846_);
v_fvarId_4862_ = lean_ctor_get(v___x_4861_, 0);
v___x_4863_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1___redArg(v_assignment_4844_, v_fvarId_4862_);
if (lean_obj_tag(v___x_4863_) == 1)
{
lean_object* v_val_4864_; lean_object* v___y_4865_; uint8_t v___y_4866_; 
v_val_4864_ = lean_ctor_get(v___x_4863_, 0);
lean_inc(v_val_4864_);
lean_dec_ref_known(v___x_4863_, 1);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_UnreachableBranches_Value_getLiteral(v_val_4864_, v___y_4849_, v___y_4850_, v___y_4851_, v___y_4852_);
v___y_4865_ = _res.v0;
v___y_4866_ = _res.v1;
}
if (v___y_4866_ == 0)
{
if (lean_obj_tag(v___y_4865_) == 1)
{
lean_object* v_val_4867_; lean_object* v___x_4868_; lean_object* v___x_4869_; 
v_val_4867_ = lean_ctor_get(v___y_4865_, 0);
lean_inc(v_val_4867_);
lean_dec_ref_known(v___y_4865_, 1);
lean_inc(v___x_4861_);
v___x_4868_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4868_, 0, v___x_4861_);
lean_ctor_set(v___x_4868_, 1, v_val_4867_);
v___x_4869_ = lean_array_push(v_b_4848_, v___x_4868_);
v_a_4855_ = v___x_4869_;
goto v___jp_4854_;
}
else
{
lean_dec(v___y_4865_);
v_a_4855_ = v_b_4848_;
goto v___jp_4854_;
}
}
else
{
uint8_t v_tag_4870_; 
lean_dec_ref(v_b_4848_);
v_tag_4870_ = 1;
struct lean_results_1 _res = {v___y_4865_, v_tag_4870_};
return _res;
}
}
else
{
lean_dec(v___x_4863_);
v_a_4855_ = v_b_4848_;
goto v___jp_4854_;
}
}
else
{
uint8_t v_tag_4871_; 
v_tag_4871_ = 0;
struct lean_results_1 _res = {v_b_4848_, v_tag_4871_};
return _res;
}
v___jp_4854_:
{
size_t v___x_4856_; size_t v___x_4857_; 
v___x_4856_ = ((size_t)1ULL);
v___x_4857_ = lean_usize_add(v_i_4846_, v___x_4856_);
v_i_4846_ = v___x_4857_;
v_b_4848_ = v_a_4855_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__3_spec__4___boxed(lean_object* v_assignment_4872_, lean_object* v_as_4873_, lean_object* v_i_4874_, lean_object* v_stop_4875_, lean_object* v_b_4876_, lean_object* v___y_4877_, lean_object* v___y_4878_, lean_object* v___y_4879_, lean_object* v___y_4880_, lean_object* v___y_4881_){
_start:
{
size_t v_i_boxed_4882_; size_t v_stop_boxed_4883_; lean_object* v_res_4884_; 
v_i_boxed_4882_ = lean_unbox_usize(v_i_4874_);
lean_dec(v_i_4874_);
v_stop_boxed_4883_ = lean_unbox_usize(v_stop_4875_);
lean_dec(v_stop_4875_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__3_spec__4(v_assignment_4872_, v_as_4873_, v_i_boxed_4882_, v_stop_boxed_4883_, v_b_4876_, v___y_4877_, v___y_4878_, v___y_4879_, v___y_4880_);
v_res_4884_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4884_, 0, _res.v0);
}
lean_dec(v___y_4880_);
lean_dec_ref(v___y_4879_);
lean_dec(v___y_4878_);
lean_dec_ref(v___y_4877_);
lean_dec_ref(v_as_4873_);
lean_dec_ref(v_assignment_4872_);
return v_res_4884_;
}
}
LEAN_EXPORT struct lean_results_1 l_Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__3(lean_object* v_assignment_4887_, lean_object* v_as_4888_, lean_object* v_start_4889_, lean_object* v_stop_4890_, lean_object* v___y_4891_, lean_object* v___y_4892_, lean_object* v___y_4893_, lean_object* v___y_4894_){
_start:
{
lean_object* v___x_4896_; uint8_t v___x_4897_; 
v___x_4896_ = ((lean_object*)(l_Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__3___closed__0));
v___x_4897_ = lean_nat_dec_lt(v_start_4889_, v_stop_4890_);
if (v___x_4897_ == 0)
{
uint8_t v_tag_4898_; 
v_tag_4898_ = 0;
struct lean_results_1 _res = {v___x_4896_, v_tag_4898_};
return _res;
}
else
{
lean_object* v___x_4899_; uint8_t v___x_4900_; 
v___x_4899_ = lean_array_get_size(v_as_4888_);
v___x_4900_ = lean_nat_dec_le(v_stop_4890_, v___x_4899_);
if (v___x_4900_ == 0)
{
uint8_t v___x_4901_; 
v___x_4901_ = lean_nat_dec_lt(v_start_4889_, v___x_4899_);
if (v___x_4901_ == 0)
{
uint8_t v_tag_4902_; 
v_tag_4902_ = 0;
struct lean_results_1 _res = {v___x_4896_, v_tag_4902_};
return _res;
}
else
{
size_t v___x_4903_; size_t v___x_4904_; 
v___x_4903_ = lean_usize_of_nat(v_start_4889_);
v___x_4904_ = lean_usize_of_nat(v___x_4899_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__3_spec__4(v_assignment_4887_, v_as_4888_, v___x_4903_, v___x_4904_, v___x_4896_, v___y_4891_, v___y_4892_, v___y_4893_, v___y_4894_);
}
}
else
{
size_t v___x_4907_; size_t v___x_4908_; 
v___x_4907_ = lean_usize_of_nat(v_start_4889_);
v___x_4908_ = lean_usize_of_nat(v_stop_4890_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__3_spec__4(v_assignment_4887_, v_as_4888_, v___x_4907_, v___x_4908_, v___x_4896_, v___y_4891_, v___y_4892_, v___y_4893_, v___y_4894_);
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__3___boxed(lean_object* v_assignment_4911_, lean_object* v_as_4912_, lean_object* v_start_4913_, lean_object* v_stop_4914_, lean_object* v___y_4915_, lean_object* v___y_4916_, lean_object* v___y_4917_, lean_object* v___y_4918_, lean_object* v___y_4919_){
_start:
{
lean_object* v_res_4920_; 
{
struct lean_results_1 _res = l_Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__3(v_assignment_4911_, v_as_4912_, v_start_4913_, v_stop_4914_, v___y_4915_, v___y_4916_, v___y_4917_, v___y_4918_);
v_res_4920_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4920_, 0, _res.v0);
}
lean_dec(v___y_4918_);
lean_dec_ref(v___y_4917_);
lean_dec(v___y_4916_);
lean_dec_ref(v___y_4915_);
lean_dec(v_stop_4914_);
lean_dec(v_start_4913_);
lean_dec_ref(v_as_4912_);
lean_dec_ref(v_assignment_4911_);
return v_res_4920_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go___closed__2(void){
_start:
{
lean_object* v___x_4923_; lean_object* v___x_4924_; lean_object* v___x_4925_; lean_object* v___x_4926_; lean_object* v___x_4927_; lean_object* v___x_4928_; 
v___x_4923_ = ((lean_object*)(l_Lean_Compiler_LCNF_UnreachableBranches_Value_inductValOfCtor___closed__2));
v___x_4924_ = lean_unsigned_to_nat(9u);
v___x_4925_ = lean_unsigned_to_nat(675u);
v___x_4926_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go___closed__1));
v___x_4927_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go___closed__0));
v___x_4928_ = l_mkPanicMessageWithDecl(v___x_4927_, v___x_4926_, v___x_4925_, v___x_4924_, v___x_4923_);
return v___x_4928_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__5(lean_object* v_resultType_4931_, lean_object* v_discrVal_4932_, lean_object* v_discr_4933_, lean_object* v_assignment_4934_, lean_object* v_i_4935_, lean_object* v_as_4936_, lean_object* v___y_4937_, lean_object* v___y_4938_, lean_object* v___y_4939_, lean_object* v___y_4940_){
_start:
{
lean_object* v___x_4942_; uint8_t v___x_4943_; 
v___x_4942_ = lean_array_get_size(v_as_4936_);
v___x_4943_ = lean_nat_dec_lt(v_i_4935_, v___x_4942_);
if (v___x_4943_ == 0)
{
uint8_t v_tag_4944_; 
lean_dec(v_i_4935_);
lean_dec(v_discr_4933_);
lean_dec_ref(v_resultType_4931_);
v_tag_4944_ = 0;
struct lean_results_1 _res = {v_as_4936_, v_tag_4944_};
return _res;
}
else
{
lean_object* v_a_4945_; lean_object* v_a_4947_; 
v_a_4945_ = lean_array_fget_borrowed(v_as_4936_, v_i_4935_);
if (lean_obj_tag(v_a_4945_) == 0)
{
lean_object* v_ctorName_4960_; lean_object* v_params_4961_; lean_object* v_code_4962_; uint8_t v___x_4963_; lean_object* v___y_4965_; lean_object* v___y_4966_; uint8_t v___x_4972_; 
v_ctorName_4960_ = lean_ctor_get(v_a_4945_, 0);
v_params_4961_ = lean_ctor_get(v_a_4945_, 1);
v_code_4962_ = lean_ctor_get(v_a_4945_, 2);
v___x_4963_ = 0;
v___x_4972_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_containsCtor(v_discrVal_4932_, v_ctorName_4960_);
if (v___x_4972_ == 0)
{
lean_object* v_toCold_4973_; lean_object* v_options_4974_; uint8_t v_hasTrace_4975_; 
v_toCold_4973_ = lean_ctor_get(v___y_4939_, 0);
v_options_4974_ = lean_ctor_get(v_toCold_4973_, 2);
v_hasTrace_4975_ = lean_ctor_get_uint8(v_options_4974_, sizeof(void*)*1);
if (v_hasTrace_4975_ == 0)
{
lean_inc_ref(v_code_4962_);
v___y_4965_ = v___y_4938_;
v___y_4966_ = v_code_4962_;
goto v___jp_4964_;
}
else
{
lean_object* v_inheritedTraceOptions_4976_; lean_object* v_cls_4977_; lean_object* v___x_4978_; uint8_t v___x_4979_; 
v_inheritedTraceOptions_4976_ = lean_ctor_get(v_toCold_4973_, 11);
v_cls_4977_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__2));
v___x_4978_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__6, &l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__6_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__6);
v___x_4979_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4976_, v_options_4974_, v___x_4978_);
if (v___x_4979_ == 0)
{
lean_inc_ref(v_code_4962_);
v___y_4965_ = v___y_4938_;
v___y_4966_ = v_code_4962_;
goto v___jp_4964_;
}
else
{
lean_object* v___y_4980_; uint8_t v___y_4981_; 
lean_inc(v_discr_4933_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getBinderName(v_discr_4933_, v___y_4937_, v___y_4938_, v___y_4939_, v___y_4940_);
v___y_4980_ = _res.v0;
v___y_4981_ = _res.v1;
}
if (v___y_4981_ == 0)
{
lean_object* v___x_4982_; lean_object* v___x_4983_; lean_object* v___x_4984_; lean_object* v___x_4985_; lean_object* v___x_4986_; lean_object* v___x_4987_; lean_object* v___x_4988_; lean_object* v___x_4989_; lean_object* v___x_4990_; lean_object* v___y_4991_; uint8_t v___y_4992_; 
v___x_4982_ = ((lean_object*)(l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__5___closed__0));
v___x_4983_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___y_4980_, v___x_4979_);
v___x_4984_ = lean_string_append(v___x_4982_, v___x_4983_);
lean_dec_ref(v___x_4983_);
v___x_4985_ = ((lean_object*)(l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__5___closed__1));
v___x_4986_ = lean_string_append(v___x_4984_, v___x_4985_);
lean_inc(v_ctorName_4960_);
v___x_4987_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_ctorName_4960_, v___x_4979_);
v___x_4988_ = lean_string_append(v___x_4986_, v___x_4987_);
lean_dec_ref(v___x_4987_);
v___x_4989_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4989_, 0, v___x_4988_);
v___x_4990_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4990_, 0, v___x_4989_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__2(v_cls_4977_, v___x_4990_, v___y_4937_, v___y_4938_, v___y_4939_, v___y_4940_);
v___y_4991_ = _res.v0;
v___y_4992_ = _res.v1;
}
if (v___y_4992_ == 0)
{
lean_dec(v___y_4991_);
lean_inc_ref(v_code_4962_);
v___y_4965_ = v___y_4938_;
v___y_4966_ = v_code_4962_;
goto v___jp_4964_;
}
else
{
uint8_t v_tag_4993_; 
lean_dec_ref(v_as_4936_);
lean_dec(v_i_4935_);
lean_dec(v_discr_4933_);
lean_dec_ref(v_resultType_4931_);
v_tag_4993_ = 1;
struct lean_results_1 _res = {v___y_4991_, v_tag_4993_};
return _res;
}
}
else
{
uint8_t v_tag_4994_; 
lean_dec_ref(v_as_4936_);
lean_dec(v_i_4935_);
lean_dec(v_discr_4933_);
lean_dec_ref(v_resultType_4931_);
v_tag_4994_ = 1;
struct lean_results_1 _res = {v___y_4980_, v_tag_4994_};
return _res;
}
}
}
}
else
{
lean_object* v___x_4995_; lean_object* v___x_4996_; lean_object* v___y_4997_; uint8_t v___y_4998_; 
v___x_4995_ = lean_unsigned_to_nat(0u);
v___x_4996_ = lean_array_get_size(v_params_4961_);
{
struct lean_results_1 _res = l_Array_filterMapM___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__3(v_assignment_4934_, v_params_4961_, v___x_4995_, v___x_4996_, v___y_4937_, v___y_4938_, v___y_4939_, v___y_4940_);
v___y_4997_ = _res.v0;
v___y_4998_ = _res.v1;
}
if (v___y_4998_ == 0)
{
lean_object* v___x_4999_; uint8_t v___x_5000_; lean_object* v_fst_5002_; lean_object* v_snd_5003_; 
v___x_4999_ = lean_array_get_size(v___y_4997_);
v___x_5000_ = lean_nat_dec_eq(v___x_4999_, v___x_4995_);
if (v___x_5000_ == 0)
{
lean_object* v___y_5008_; uint8_t v___y_5009_; 
lean_inc_ref(v_code_4962_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go(v_assignment_4934_, v_code_4962_, v___y_4937_, v___y_4938_, v___y_4939_, v___y_4940_);
v___y_5008_ = _res.v0;
v___y_5009_ = _res.v1;
}
if (v___y_5009_ == 0)
{
lean_object* v___x_5010_; uint8_t v___x_5011_; 
v___x_5010_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__0___closed__1, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__0___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__0___closed__1);
v___x_5011_ = lean_nat_dec_lt(v___x_4995_, v___x_4999_);
if (v___x_5011_ == 0)
{
lean_dec(v___y_4997_);
v_fst_5002_ = v___y_5008_;
v_snd_5003_ = v___x_5010_;
goto v___jp_5001_;
}
else
{
lean_object* v___x_5012_; size_t v___x_5013_; size_t v___x_5014_; lean_object* v___y_5015_; uint8_t v___y_5016_; 
v___x_5012_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5012_, 0, v___y_5008_);
lean_ctor_set(v___x_5012_, 1, v___x_5010_);
v___x_5013_ = ((size_t)0ULL);
v___x_5014_ = lean_usize_of_nat(v___x_4999_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__4___redArg(v___y_4997_, v___x_5013_, v___x_5014_, v___x_5012_);
v___y_5015_ = _res.v0;
v___y_5016_ = _res.v1;
}
lean_dec(v___y_4997_);
if (v___y_5016_ == 0)
{
lean_object* v_fst_5017_; lean_object* v_snd_5018_; 
v_fst_5017_ = lean_ctor_get(v___y_5015_, 0);
lean_inc(v_fst_5017_);
v_snd_5018_ = lean_ctor_get(v___y_5015_, 1);
lean_inc(v_snd_5018_);
lean_dec(v___y_5015_);
v_fst_5002_ = v_fst_5017_;
v_snd_5003_ = v_snd_5018_;
goto v___jp_5001_;
}
else
{
uint8_t v_tag_5019_; 
lean_dec_ref(v_as_4936_);
lean_dec(v_i_4935_);
lean_dec(v_discr_4933_);
lean_dec_ref(v_resultType_4931_);
v_tag_5019_ = 1;
struct lean_results_1 _res = {v___y_5015_, v_tag_5019_};
return _res;
}
}
}
else
{
uint8_t v_tag_5020_; 
lean_dec(v___y_4997_);
lean_dec_ref(v_as_4936_);
lean_dec(v_i_4935_);
lean_dec(v_discr_4933_);
lean_dec_ref(v_resultType_4931_);
v_tag_5020_ = 1;
struct lean_results_1 _res = {v___y_5008_, v_tag_5020_};
return _res;
}
}
else
{
lean_object* v___y_5021_; uint8_t v___y_5022_; 
lean_dec(v___y_4997_);
lean_inc_ref(v_code_4962_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go(v_assignment_4934_, v_code_4962_, v___y_4937_, v___y_4938_, v___y_4939_, v___y_4940_);
v___y_5021_ = _res.v0;
v___y_5022_ = _res.v1;
}
if (v___y_5022_ == 0)
{
lean_object* v___x_5023_; 
lean_inc_ref(v_a_4945_);
v___x_5023_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_a_4945_, v___y_5021_);
v_a_4947_ = v___x_5023_;
goto v___jp_4946_;
}
else
{
uint8_t v_tag_5024_; 
lean_dec_ref(v_as_4936_);
lean_dec(v_i_4935_);
lean_dec(v_discr_4933_);
lean_dec_ref(v_resultType_4931_);
v_tag_5024_ = 1;
struct lean_results_1 _res = {v___y_5021_, v_tag_5024_};
return _res;
}
}
v___jp_5001_:
{
lean_object* v___y_5004_; uint8_t v___y_5005_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_replaceFVars(v___x_4963_, v_fst_5002_, v_snd_5003_, v___x_5000_, v___y_4937_, v___y_4938_, v___y_4939_, v___y_4940_);
v___y_5004_ = _res.v0;
v___y_5005_ = _res.v1;
}
lean_dec_ref(v_snd_5003_);
if (v___y_5005_ == 0)
{
lean_object* v___x_5006_; 
lean_inc_ref(v_a_4945_);
v___x_5006_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_a_4945_, v___y_5004_);
v_a_4947_ = v___x_5006_;
goto v___jp_4946_;
}
else
{
uint8_t v_tag_5007_; 
lean_dec_ref(v_as_4936_);
lean_dec(v_i_4935_);
lean_dec(v_discr_4933_);
lean_dec_ref(v_resultType_4931_);
v_tag_5007_ = 1;
struct lean_results_1 _res = {v___y_5004_, v_tag_5007_};
return _res;
}
}
}
else
{
uint8_t v_tag_5025_; 
lean_dec_ref(v_as_4936_);
lean_dec(v_i_4935_);
lean_dec(v_discr_4933_);
lean_dec_ref(v_resultType_4931_);
v_tag_5025_ = 1;
struct lean_results_1 _res = {v___y_4997_, v_tag_5025_};
return _res;
}
}
v___jp_4964_:
{
lean_object* v___y_4967_; uint8_t v___y_4968_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_eraseCode___redArg(v___x_4963_, v___y_4966_, v___y_4965_);
v___y_4967_ = _res.v0;
v___y_4968_ = _res.v1;
}
lean_dec_ref(v___y_4966_);
if (v___y_4968_ == 0)
{
lean_object* v___x_4969_; lean_object* v___x_4970_; 
lean_dec(v___y_4967_);
lean_inc_ref(v_resultType_4931_);
v___x_4969_ = lean_alloc_ctor(6, 1, 0);
lean_ctor_set(v___x_4969_, 0, v_resultType_4931_);
lean_inc_ref(v_a_4945_);
v___x_4970_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_a_4945_, v___x_4969_);
v_a_4947_ = v___x_4970_;
goto v___jp_4946_;
}
else
{
uint8_t v_tag_4971_; 
lean_dec_ref(v_as_4936_);
lean_dec(v_i_4935_);
lean_dec(v_discr_4933_);
lean_dec_ref(v_resultType_4931_);
v_tag_4971_ = 1;
struct lean_results_1 _res = {v___y_4967_, v_tag_4971_};
return _res;
}
}
}
else
{
lean_object* v_code_5026_; lean_object* v___y_5027_; uint8_t v___y_5028_; 
v_code_5026_ = lean_ctor_get(v_a_4945_, 0);
lean_inc_ref(v_code_5026_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go(v_assignment_4934_, v_code_5026_, v___y_4937_, v___y_4938_, v___y_4939_, v___y_4940_);
v___y_5027_ = _res.v0;
v___y_5028_ = _res.v1;
}
if (v___y_5028_ == 0)
{
lean_object* v___x_5029_; 
lean_inc_ref(v_a_4945_);
v___x_5029_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_a_4945_, v___y_5027_);
v_a_4947_ = v___x_5029_;
goto v___jp_4946_;
}
else
{
uint8_t v_tag_5030_; 
lean_dec_ref(v_as_4936_);
lean_dec(v_i_4935_);
lean_dec(v_discr_4933_);
lean_dec_ref(v_resultType_4931_);
v_tag_5030_ = 1;
struct lean_results_1 _res = {v___y_5027_, v_tag_5030_};
return _res;
}
}
v___jp_4946_:
{
size_t v___x_4948_; size_t v___x_4949_; uint8_t v___x_4950_; 
v___x_4948_ = lean_ptr_addr(v_a_4945_);
v___x_4949_ = lean_ptr_addr(v_a_4947_);
v___x_4950_ = lean_usize_dec_eq(v___x_4948_, v___x_4949_);
if (v___x_4950_ == 0)
{
lean_object* v___x_4951_; lean_object* v___x_4952_; lean_object* v___x_4953_; 
v___x_4951_ = lean_unsigned_to_nat(1u);
v___x_4952_ = lean_nat_add(v_i_4935_, v___x_4951_);
v___x_4953_ = lean_array_fset(v_as_4936_, v_i_4935_, v_a_4947_);
lean_dec(v_i_4935_);
v_i_4935_ = v___x_4952_;
v_as_4936_ = v___x_4953_;
goto _start;
}
else
{
lean_object* v___x_4956_; lean_object* v___x_4957_; 
lean_dec_ref(v_a_4947_);
v___x_4956_ = lean_unsigned_to_nat(1u);
v___x_4957_ = lean_nat_add(v_i_4935_, v___x_4956_);
lean_dec(v_i_4935_);
v_i_4935_ = v___x_4957_;
goto _start;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go(lean_object* v_assignment_5031_, lean_object* v_code_5032_, lean_object* v_a_5033_, lean_object* v_a_5034_, lean_object* v_a_5035_, lean_object* v_a_5036_){
_start:
{
lean_object* v_decl_5039_; lean_object* v_k_5040_; lean_object* v___y_5041_; lean_object* v___y_5042_; lean_object* v___y_5043_; lean_object* v___y_5044_; 
switch(lean_ptr_tag(v_code_5032_))
{
case 0:
{
lean_object* v_decl_5117_; lean_object* v_k_5118_; lean_object* v___y_5119_; uint8_t v___y_5120_; 
v_decl_5117_ = lean_ctor_get(v_code_5032_, 0);
v_k_5118_ = lean_ctor_get(v_code_5032_, 1);
lean_inc_ref(v_k_5118_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go(v_assignment_5031_, v_k_5118_, v_a_5033_, v_a_5034_, v_a_5035_, v_a_5036_);
v___y_5119_ = _res.v0;
v___y_5120_ = _res.v1;
}
if (v___y_5120_ == 0)
{
size_t v___x_5121_; size_t v___x_5122_; uint8_t v___x_5123_; 
v___x_5121_ = lean_ptr_addr(v_k_5118_);
v___x_5122_ = lean_ptr_addr(v___y_5119_);
v___x_5123_ = lean_usize_dec_eq(v___x_5121_, v___x_5122_);
if (v___x_5123_ == 0)
{
lean_object* v___x_5125_; uint8_t v_isShared_5126_; uint8_t v_isSharedCheck_5131_; 
lean_inc_ref(v_decl_5117_);
v_isSharedCheck_5131_ = !lean_is_exclusive(v_code_5032_);
if (v_isSharedCheck_5131_ == 0)
{
lean_object* v_unused_5132_; lean_object* v_unused_5133_; 
v_unused_5132_ = lean_ctor_get(v_code_5032_, 1);
lean_dec(v_unused_5132_);
v_unused_5133_ = lean_ctor_get(v_code_5032_, 0);
lean_dec(v_unused_5133_);
v___x_5125_ = v_code_5032_;
v_isShared_5126_ = v_isSharedCheck_5131_;
goto v_resetjp_5124_;
}
else
{
lean_dec(v_code_5032_);
v___x_5125_ = lean_box(0);
v_isShared_5126_ = v_isSharedCheck_5131_;
goto v_resetjp_5124_;
}
v_resetjp_5124_:
{
lean_object* v___x_5128_; 
if (v_isShared_5126_ == 0)
{
lean_ctor_set(v___x_5125_, 1, v___y_5119_);
v___x_5128_ = v___x_5125_;
goto v_reusejp_5127_;
}
else
{
lean_object* v_reuseFailAlloc_5130_; 
v_reuseFailAlloc_5130_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5130_, 0, v_decl_5117_);
lean_ctor_set(v_reuseFailAlloc_5130_, 1, v___y_5119_);
v___x_5128_ = v_reuseFailAlloc_5130_;
goto v_reusejp_5127_;
}
v_reusejp_5127_:
{
uint8_t v_tag_5129_; 
v_tag_5129_ = 0;
struct lean_results_1 _res = {v___x_5128_, v_tag_5129_};
return _res;
}
}
}
else
{
size_t v___x_5134_; size_t v___x_5135_; uint8_t v___x_5136_; 
v___x_5134_ = lean_ptr_addr(v_decl_5117_);
v___x_5135_ = lean_ptr_addr(v_decl_5117_);
v___x_5136_ = lean_usize_dec_eq(v___x_5134_, v___x_5135_);
if (v___x_5136_ == 0)
{
lean_object* v___x_5138_; uint8_t v_isShared_5139_; uint8_t v_isSharedCheck_5144_; 
lean_inc_ref(v_decl_5117_);
v_isSharedCheck_5144_ = !lean_is_exclusive(v_code_5032_);
if (v_isSharedCheck_5144_ == 0)
{
lean_object* v_unused_5145_; lean_object* v_unused_5146_; 
v_unused_5145_ = lean_ctor_get(v_code_5032_, 1);
lean_dec(v_unused_5145_);
v_unused_5146_ = lean_ctor_get(v_code_5032_, 0);
lean_dec(v_unused_5146_);
v___x_5138_ = v_code_5032_;
v_isShared_5139_ = v_isSharedCheck_5144_;
goto v_resetjp_5137_;
}
else
{
lean_dec(v_code_5032_);
v___x_5138_ = lean_box(0);
v_isShared_5139_ = v_isSharedCheck_5144_;
goto v_resetjp_5137_;
}
v_resetjp_5137_:
{
lean_object* v___x_5141_; 
if (v_isShared_5139_ == 0)
{
lean_ctor_set(v___x_5138_, 1, v___y_5119_);
v___x_5141_ = v___x_5138_;
goto v_reusejp_5140_;
}
else
{
lean_object* v_reuseFailAlloc_5143_; 
v_reuseFailAlloc_5143_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5143_, 0, v_decl_5117_);
lean_ctor_set(v_reuseFailAlloc_5143_, 1, v___y_5119_);
v___x_5141_ = v_reuseFailAlloc_5143_;
goto v_reusejp_5140_;
}
v_reusejp_5140_:
{
uint8_t v_tag_5142_; 
v_tag_5142_ = 0;
struct lean_results_1 _res = {v___x_5141_, v_tag_5142_};
return _res;
}
}
}
else
{
uint8_t v_tag_5147_; 
lean_dec(v___y_5119_);
v_tag_5147_ = 0;
struct lean_results_1 _res = {v_code_5032_, v_tag_5147_};
return _res;
}
}
}
else
{
lean_dec_ref_known(v_code_5032_, 2);
struct lean_results_1 _res = {v___y_5119_, v___y_5120_};
return _res;
}
}
case 1:
{
lean_object* v_decl_5148_; lean_object* v_k_5149_; 
v_decl_5148_ = lean_ctor_get(v_code_5032_, 0);
v_k_5149_ = lean_ctor_get(v_code_5032_, 1);
lean_inc_ref(v_k_5149_);
lean_inc_ref(v_decl_5148_);
v_decl_5039_ = v_decl_5148_;
v_k_5040_ = v_k_5149_;
v___y_5041_ = v_a_5033_;
v___y_5042_ = v_a_5034_;
v___y_5043_ = v_a_5035_;
v___y_5044_ = v_a_5036_;
goto v___jp_5038_;
}
case 2:
{
lean_object* v_decl_5150_; lean_object* v_k_5151_; 
v_decl_5150_ = lean_ctor_get(v_code_5032_, 0);
v_k_5151_ = lean_ctor_get(v_code_5032_, 1);
lean_inc_ref(v_k_5151_);
lean_inc_ref(v_decl_5150_);
v_decl_5039_ = v_decl_5150_;
v_k_5040_ = v_k_5151_;
v___y_5041_ = v_a_5033_;
v___y_5042_ = v_a_5034_;
v___y_5043_ = v_a_5035_;
v___y_5044_ = v_a_5036_;
goto v___jp_5038_;
}
case 4:
{
lean_object* v_cases_5152_; lean_object* v_typeName_5153_; lean_object* v_resultType_5154_; lean_object* v_discr_5155_; lean_object* v_alts_5156_; lean_object* v___x_5158_; uint8_t v_isShared_5159_; uint8_t v_isSharedCheck_5182_; 
v_cases_5152_ = lean_ctor_get(v_code_5032_, 0);
lean_inc_ref(v_cases_5152_);
v_typeName_5153_ = lean_ctor_get(v_cases_5152_, 0);
v_resultType_5154_ = lean_ctor_get(v_cases_5152_, 1);
v_discr_5155_ = lean_ctor_get(v_cases_5152_, 2);
v_alts_5156_ = lean_ctor_get(v_cases_5152_, 3);
v_isSharedCheck_5182_ = !lean_is_exclusive(v_cases_5152_);
if (v_isSharedCheck_5182_ == 0)
{
v___x_5158_ = v_cases_5152_;
v_isShared_5159_ = v_isSharedCheck_5182_;
goto v_resetjp_5157_;
}
else
{
lean_inc(v_alts_5156_);
lean_inc(v_discr_5155_);
lean_inc(v_resultType_5154_);
lean_inc(v_typeName_5153_);
lean_dec(v_cases_5152_);
v___x_5158_ = lean_box(0);
v_isShared_5159_ = v_isSharedCheck_5182_;
goto v_resetjp_5157_;
}
v_resetjp_5157_:
{
lean_object* v___x_5160_; lean_object* v_discrVal_5161_; lean_object* v___x_5162_; lean_object* v___y_5163_; uint8_t v___y_5164_; 
v___x_5160_ = lean_box(0);
v_discrVal_5161_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Compiler_LCNF_UnreachableBranches_findVarValue_spec__0___redArg(v_assignment_5031_, v_discr_5155_, v___x_5160_);
v___x_5162_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_alts_5156_);
lean_inc(v_discr_5155_);
lean_inc_ref(v_resultType_5154_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__5(v_resultType_5154_, v_discrVal_5161_, v_discr_5155_, v_assignment_5031_, v___x_5162_, v_alts_5156_, v_a_5033_, v_a_5034_, v_a_5035_, v_a_5036_);
v___y_5163_ = _res.v0;
v___y_5164_ = _res.v1;
}
lean_dec(v_discrVal_5161_);
if (v___y_5164_ == 0)
{
size_t v___x_5165_; size_t v___x_5166_; uint8_t v___x_5167_; 
v___x_5165_ = lean_ptr_addr(v_alts_5156_);
lean_dec_ref(v_alts_5156_);
v___x_5166_ = lean_ptr_addr(v___y_5163_);
v___x_5167_ = lean_usize_dec_eq(v___x_5165_, v___x_5166_);
if (v___x_5167_ == 0)
{
lean_object* v___x_5169_; uint8_t v_isShared_5170_; uint8_t v_isSharedCheck_5178_; 
v_isSharedCheck_5178_ = !lean_is_exclusive(v_code_5032_);
if (v_isSharedCheck_5178_ == 0)
{
lean_object* v_unused_5179_; 
v_unused_5179_ = lean_ctor_get(v_code_5032_, 0);
lean_dec(v_unused_5179_);
v___x_5169_ = v_code_5032_;
v_isShared_5170_ = v_isSharedCheck_5178_;
goto v_resetjp_5168_;
}
else
{
lean_dec(v_code_5032_);
v___x_5169_ = lean_box(0);
v_isShared_5170_ = v_isSharedCheck_5178_;
goto v_resetjp_5168_;
}
v_resetjp_5168_:
{
lean_object* v___x_5172_; 
if (v_isShared_5159_ == 0)
{
lean_ctor_set(v___x_5158_, 3, v___y_5163_);
v___x_5172_ = v___x_5158_;
goto v_reusejp_5171_;
}
else
{
lean_object* v_reuseFailAlloc_5177_; 
v_reuseFailAlloc_5177_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_5177_, 0, v_typeName_5153_);
lean_ctor_set(v_reuseFailAlloc_5177_, 1, v_resultType_5154_);
lean_ctor_set(v_reuseFailAlloc_5177_, 2, v_discr_5155_);
lean_ctor_set(v_reuseFailAlloc_5177_, 3, v___y_5163_);
v___x_5172_ = v_reuseFailAlloc_5177_;
goto v_reusejp_5171_;
}
v_reusejp_5171_:
{
lean_object* v___x_5174_; 
if (v_isShared_5170_ == 0)
{
lean_ctor_set(v___x_5169_, 0, v___x_5172_);
v___x_5174_ = v___x_5169_;
goto v_reusejp_5173_;
}
else
{
lean_object* v_reuseFailAlloc_5176_; 
v_reuseFailAlloc_5176_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5176_, 0, v___x_5172_);
v___x_5174_ = v_reuseFailAlloc_5176_;
goto v_reusejp_5173_;
}
v_reusejp_5173_:
{
uint8_t v_tag_5175_; 
v_tag_5175_ = 0;
struct lean_results_1 _res = {v___x_5174_, v_tag_5175_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_5180_; 
lean_dec(v___y_5163_);
lean_del_object(v___x_5158_);
lean_dec(v_discr_5155_);
lean_dec_ref(v_resultType_5154_);
lean_dec(v_typeName_5153_);
v_tag_5180_ = 0;
struct lean_results_1 _res = {v_code_5032_, v_tag_5180_};
return _res;
}
}
else
{
uint8_t v_tag_5181_; 
lean_del_object(v___x_5158_);
lean_dec_ref(v_alts_5156_);
lean_dec(v_discr_5155_);
lean_dec_ref(v_resultType_5154_);
lean_dec(v_typeName_5153_);
lean_dec_ref_known(v_code_5032_, 1);
v_tag_5181_ = 1;
struct lean_results_1 _res = {v___y_5163_, v_tag_5181_};
return _res;
}
}
}
default: 
{
uint8_t v_tag_5183_; 
v_tag_5183_ = 0;
struct lean_results_1 _res = {v_code_5032_, v_tag_5183_};
return _res;
}
}
v___jp_5038_:
{
lean_object* v_params_5045_; lean_object* v_type_5046_; lean_object* v_value_5047_; uint8_t v___x_5048_; lean_object* v___y_5049_; uint8_t v___y_5050_; 
v_params_5045_ = lean_ctor_get(v_decl_5039_, 2);
lean_inc_ref(v_params_5045_);
v_type_5046_ = lean_ctor_get(v_decl_5039_, 3);
lean_inc_ref(v_type_5046_);
v_value_5047_ = lean_ctor_get(v_decl_5039_, 4);
v___x_5048_ = 0;
lean_inc_ref(v_value_5047_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go(v_assignment_5031_, v_value_5047_, v___y_5041_, v___y_5042_, v___y_5043_, v___y_5044_);
v___y_5049_ = _res.v0;
v___y_5050_ = _res.v1;
}
if (v___y_5050_ == 0)
{
lean_object* v___y_5051_; uint8_t v___y_5052_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v___x_5048_, v_decl_5039_, v_type_5046_, v_params_5045_, v___y_5049_, v___y_5042_);
v___y_5051_ = _res.v0;
v___y_5052_ = _res.v1;
}
if (v___y_5052_ == 0)
{
lean_object* v___y_5053_; uint8_t v___y_5054_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go(v_assignment_5031_, v_k_5040_, v___y_5041_, v___y_5042_, v___y_5043_, v___y_5044_);
v___y_5053_ = _res.v0;
v___y_5054_ = _res.v1;
}
if (v___y_5054_ == 0)
{
switch(lean_ptr_tag(v_code_5032_))
{
case 1:
{
lean_object* v_decl_5055_; lean_object* v_k_5056_; size_t v___x_5057_; size_t v___x_5058_; uint8_t v___x_5059_; 
v_decl_5055_ = lean_ctor_get(v_code_5032_, 0);
v_k_5056_ = lean_ctor_get(v_code_5032_, 1);
v___x_5057_ = lean_ptr_addr(v_k_5056_);
v___x_5058_ = lean_ptr_addr(v___y_5053_);
v___x_5059_ = lean_usize_dec_eq(v___x_5057_, v___x_5058_);
if (v___x_5059_ == 0)
{
lean_object* v___x_5061_; uint8_t v_isShared_5062_; uint8_t v_isSharedCheck_5067_; 
v_isSharedCheck_5067_ = !lean_is_exclusive(v_code_5032_);
if (v_isSharedCheck_5067_ == 0)
{
lean_object* v_unused_5068_; lean_object* v_unused_5069_; 
v_unused_5068_ = lean_ctor_get(v_code_5032_, 1);
lean_dec(v_unused_5068_);
v_unused_5069_ = lean_ctor_get(v_code_5032_, 0);
lean_dec(v_unused_5069_);
v___x_5061_ = v_code_5032_;
v_isShared_5062_ = v_isSharedCheck_5067_;
goto v_resetjp_5060_;
}
else
{
lean_dec(v_code_5032_);
v___x_5061_ = lean_box(0);
v_isShared_5062_ = v_isSharedCheck_5067_;
goto v_resetjp_5060_;
}
v_resetjp_5060_:
{
lean_object* v___x_5064_; 
if (v_isShared_5062_ == 0)
{
lean_ctor_set(v___x_5061_, 1, v___y_5053_);
lean_ctor_set(v___x_5061_, 0, v___y_5051_);
v___x_5064_ = v___x_5061_;
goto v_reusejp_5063_;
}
else
{
lean_object* v_reuseFailAlloc_5066_; 
v_reuseFailAlloc_5066_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5066_, 0, v___y_5051_);
lean_ctor_set(v_reuseFailAlloc_5066_, 1, v___y_5053_);
v___x_5064_ = v_reuseFailAlloc_5066_;
goto v_reusejp_5063_;
}
v_reusejp_5063_:
{
uint8_t v_tag_5065_; 
v_tag_5065_ = 0;
struct lean_results_1 _res = {v___x_5064_, v_tag_5065_};
return _res;
}
}
}
else
{
size_t v___x_5070_; size_t v___x_5071_; uint8_t v___x_5072_; 
v___x_5070_ = lean_ptr_addr(v_decl_5055_);
v___x_5071_ = lean_ptr_addr(v___y_5051_);
v___x_5072_ = lean_usize_dec_eq(v___x_5070_, v___x_5071_);
if (v___x_5072_ == 0)
{
lean_object* v___x_5074_; uint8_t v_isShared_5075_; uint8_t v_isSharedCheck_5080_; 
v_isSharedCheck_5080_ = !lean_is_exclusive(v_code_5032_);
if (v_isSharedCheck_5080_ == 0)
{
lean_object* v_unused_5081_; lean_object* v_unused_5082_; 
v_unused_5081_ = lean_ctor_get(v_code_5032_, 1);
lean_dec(v_unused_5081_);
v_unused_5082_ = lean_ctor_get(v_code_5032_, 0);
lean_dec(v_unused_5082_);
v___x_5074_ = v_code_5032_;
v_isShared_5075_ = v_isSharedCheck_5080_;
goto v_resetjp_5073_;
}
else
{
lean_dec(v_code_5032_);
v___x_5074_ = lean_box(0);
v_isShared_5075_ = v_isSharedCheck_5080_;
goto v_resetjp_5073_;
}
v_resetjp_5073_:
{
lean_object* v___x_5077_; 
if (v_isShared_5075_ == 0)
{
lean_ctor_set(v___x_5074_, 1, v___y_5053_);
lean_ctor_set(v___x_5074_, 0, v___y_5051_);
v___x_5077_ = v___x_5074_;
goto v_reusejp_5076_;
}
else
{
lean_object* v_reuseFailAlloc_5079_; 
v_reuseFailAlloc_5079_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5079_, 0, v___y_5051_);
lean_ctor_set(v_reuseFailAlloc_5079_, 1, v___y_5053_);
v___x_5077_ = v_reuseFailAlloc_5079_;
goto v_reusejp_5076_;
}
v_reusejp_5076_:
{
uint8_t v_tag_5078_; 
v_tag_5078_ = 0;
struct lean_results_1 _res = {v___x_5077_, v_tag_5078_};
return _res;
}
}
}
else
{
uint8_t v_tag_5083_; 
lean_dec(v___y_5053_);
lean_dec(v___y_5051_);
v_tag_5083_ = 0;
struct lean_results_1 _res = {v_code_5032_, v_tag_5083_};
return _res;
}
}
}
case 2:
{
lean_object* v_decl_5084_; lean_object* v_k_5085_; size_t v___x_5086_; size_t v___x_5087_; uint8_t v___x_5088_; 
v_decl_5084_ = lean_ctor_get(v_code_5032_, 0);
v_k_5085_ = lean_ctor_get(v_code_5032_, 1);
v___x_5086_ = lean_ptr_addr(v_k_5085_);
v___x_5087_ = lean_ptr_addr(v___y_5053_);
v___x_5088_ = lean_usize_dec_eq(v___x_5086_, v___x_5087_);
if (v___x_5088_ == 0)
{
lean_object* v___x_5090_; uint8_t v_isShared_5091_; uint8_t v_isSharedCheck_5096_; 
v_isSharedCheck_5096_ = !lean_is_exclusive(v_code_5032_);
if (v_isSharedCheck_5096_ == 0)
{
lean_object* v_unused_5097_; lean_object* v_unused_5098_; 
v_unused_5097_ = lean_ctor_get(v_code_5032_, 1);
lean_dec(v_unused_5097_);
v_unused_5098_ = lean_ctor_get(v_code_5032_, 0);
lean_dec(v_unused_5098_);
v___x_5090_ = v_code_5032_;
v_isShared_5091_ = v_isSharedCheck_5096_;
goto v_resetjp_5089_;
}
else
{
lean_dec(v_code_5032_);
v___x_5090_ = lean_box(0);
v_isShared_5091_ = v_isSharedCheck_5096_;
goto v_resetjp_5089_;
}
v_resetjp_5089_:
{
lean_object* v___x_5093_; 
if (v_isShared_5091_ == 0)
{
lean_ctor_set(v___x_5090_, 1, v___y_5053_);
lean_ctor_set(v___x_5090_, 0, v___y_5051_);
v___x_5093_ = v___x_5090_;
goto v_reusejp_5092_;
}
else
{
lean_object* v_reuseFailAlloc_5095_; 
v_reuseFailAlloc_5095_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5095_, 0, v___y_5051_);
lean_ctor_set(v_reuseFailAlloc_5095_, 1, v___y_5053_);
v___x_5093_ = v_reuseFailAlloc_5095_;
goto v_reusejp_5092_;
}
v_reusejp_5092_:
{
uint8_t v_tag_5094_; 
v_tag_5094_ = 0;
struct lean_results_1 _res = {v___x_5093_, v_tag_5094_};
return _res;
}
}
}
else
{
size_t v___x_5099_; size_t v___x_5100_; uint8_t v___x_5101_; 
v___x_5099_ = lean_ptr_addr(v_decl_5084_);
v___x_5100_ = lean_ptr_addr(v___y_5051_);
v___x_5101_ = lean_usize_dec_eq(v___x_5099_, v___x_5100_);
if (v___x_5101_ == 0)
{
lean_object* v___x_5103_; uint8_t v_isShared_5104_; uint8_t v_isSharedCheck_5109_; 
v_isSharedCheck_5109_ = !lean_is_exclusive(v_code_5032_);
if (v_isSharedCheck_5109_ == 0)
{
lean_object* v_unused_5110_; lean_object* v_unused_5111_; 
v_unused_5110_ = lean_ctor_get(v_code_5032_, 1);
lean_dec(v_unused_5110_);
v_unused_5111_ = lean_ctor_get(v_code_5032_, 0);
lean_dec(v_unused_5111_);
v___x_5103_ = v_code_5032_;
v_isShared_5104_ = v_isSharedCheck_5109_;
goto v_resetjp_5102_;
}
else
{
lean_dec(v_code_5032_);
v___x_5103_ = lean_box(0);
v_isShared_5104_ = v_isSharedCheck_5109_;
goto v_resetjp_5102_;
}
v_resetjp_5102_:
{
lean_object* v___x_5106_; 
if (v_isShared_5104_ == 0)
{
lean_ctor_set(v___x_5103_, 1, v___y_5053_);
lean_ctor_set(v___x_5103_, 0, v___y_5051_);
v___x_5106_ = v___x_5103_;
goto v_reusejp_5105_;
}
else
{
lean_object* v_reuseFailAlloc_5108_; 
v_reuseFailAlloc_5108_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5108_, 0, v___y_5051_);
lean_ctor_set(v_reuseFailAlloc_5108_, 1, v___y_5053_);
v___x_5106_ = v_reuseFailAlloc_5108_;
goto v_reusejp_5105_;
}
v_reusejp_5105_:
{
uint8_t v_tag_5107_; 
v_tag_5107_ = 0;
struct lean_results_1 _res = {v___x_5106_, v_tag_5107_};
return _res;
}
}
}
else
{
uint8_t v_tag_5112_; 
lean_dec(v___y_5053_);
lean_dec(v___y_5051_);
v_tag_5112_ = 0;
struct lean_results_1 _res = {v_code_5032_, v_tag_5112_};
return _res;
}
}
}
default: 
{
lean_object* v___x_5113_; lean_object* v___x_5114_; uint8_t v_tag_5115_; 
lean_dec(v___y_5053_);
lean_dec(v___y_5051_);
lean_dec_ref(v_code_5032_);
v___x_5113_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go___closed__2, &l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go___closed__2_once, _init_l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go___closed__2);
v___x_5114_ = l_panic___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__0(v___x_5113_);
v_tag_5115_ = 0;
struct lean_results_1 _res = {v___x_5114_, v_tag_5115_};
return _res;
}
}
}
else
{
lean_dec(v___y_5051_);
lean_dec_ref(v_code_5032_);
struct lean_results_1 _res = {v___y_5053_, v___y_5054_};
return _res;
}
}
else
{
uint8_t v_tag_5116_; 
lean_dec_ref(v_k_5040_);
lean_dec_ref(v_code_5032_);
v_tag_5116_ = 1;
struct lean_results_1 _res = {v___y_5051_, v_tag_5116_};
return _res;
}
}
else
{
lean_dec_ref(v_type_5046_);
lean_dec_ref(v_params_5045_);
lean_dec_ref(v_k_5040_);
lean_dec_ref(v_decl_5039_);
lean_dec_ref(v_code_5032_);
struct lean_results_1 _res = {v___y_5049_, v___y_5050_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go___boxed(lean_object* v_assignment_5184_, lean_object* v_code_5185_, lean_object* v_a_5186_, lean_object* v_a_5187_, lean_object* v_a_5188_, lean_object* v_a_5189_, lean_object* v_a_5190_){
_start:
{
lean_object* v_res_5191_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go(v_assignment_5184_, v_code_5185_, v_a_5186_, v_a_5187_, v_a_5188_, v_a_5189_);
v_res_5191_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5191_, 0, _res.v0);
}
lean_dec(v_a_5189_);
lean_dec_ref(v_a_5188_);
lean_dec(v_a_5187_);
lean_dec_ref(v_a_5186_);
lean_dec_ref(v_assignment_5184_);
return v_res_5191_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__5___boxed(lean_object* v_resultType_5192_, lean_object* v_discrVal_5193_, lean_object* v_discr_5194_, lean_object* v_assignment_5195_, lean_object* v_i_5196_, lean_object* v_as_5197_, lean_object* v___y_5198_, lean_object* v___y_5199_, lean_object* v___y_5200_, lean_object* v___y_5201_, lean_object* v___y_5202_){
_start:
{
lean_object* v_res_5203_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__5(v_resultType_5192_, v_discrVal_5193_, v_discr_5194_, v_assignment_5195_, v_i_5196_, v_as_5197_, v___y_5198_, v___y_5199_, v___y_5200_, v___y_5201_);
v_res_5203_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5203_, 0, _res.v0);
}
lean_dec(v___y_5201_);
lean_dec_ref(v___y_5200_);
lean_dec(v___y_5199_);
lean_dec_ref(v___y_5198_);
lean_dec_ref(v_assignment_5195_);
lean_dec(v_discrVal_5193_);
return v_res_5203_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1(lean_object* v_00_u03b2_5204_, lean_object* v_m_5205_, lean_object* v_a_5206_){
_start:
{
lean_object* v___x_5207_; 
v___x_5207_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1___redArg(v_m_5205_, v_a_5206_);
return v___x_5207_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1___boxed(lean_object* v_00_u03b2_5208_, lean_object* v_m_5209_, lean_object* v_a_5210_){
_start:
{
lean_object* v_res_5211_; 
v_res_5211_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1(v_00_u03b2_5208_, v_m_5209_, v_a_5210_);
lean_dec(v_a_5210_);
lean_dec_ref(v_m_5209_);
return v_res_5211_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__4(lean_object* v_as_5212_, size_t v_i_5213_, size_t v_stop_5214_, lean_object* v_b_5215_, lean_object* v___y_5216_, lean_object* v___y_5217_, lean_object* v___y_5218_, lean_object* v___y_5219_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__4___redArg(v_as_5212_, v_i_5213_, v_stop_5214_, v_b_5215_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__4___boxed(lean_object* v_as_5223_, lean_object* v_i_5224_, lean_object* v_stop_5225_, lean_object* v_b_5226_, lean_object* v___y_5227_, lean_object* v___y_5228_, lean_object* v___y_5229_, lean_object* v___y_5230_, lean_object* v___y_5231_){
_start:
{
size_t v_i_boxed_5232_; size_t v_stop_boxed_5233_; lean_object* v_res_5234_; 
v_i_boxed_5232_ = lean_unbox_usize(v_i_5224_);
lean_dec(v_i_5224_);
v_stop_boxed_5233_ = lean_unbox_usize(v_stop_5225_);
lean_dec(v_stop_5225_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__4(v_as_5223_, v_i_boxed_5232_, v_stop_boxed_5233_, v_b_5226_, v___y_5227_, v___y_5228_, v___y_5229_, v___y_5230_);
v_res_5234_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5234_, 0, _res.v0);
}
lean_dec(v___y_5230_);
lean_dec_ref(v___y_5229_);
lean_dec(v___y_5228_);
lean_dec_ref(v___y_5227_);
lean_dec_ref(v_as_5223_);
return v_res_5234_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1_spec__1(lean_object* v_00_u03b2_5235_, lean_object* v_a_5236_, lean_object* v_x_5237_){
_start:
{
lean_object* v___x_5238_; 
v___x_5238_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1_spec__1___redArg(v_a_5236_, v_x_5237_);
return v___x_5238_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1_spec__1___boxed(lean_object* v_00_u03b2_5239_, lean_object* v_a_5240_, lean_object* v_x_5241_){
_start:
{
lean_object* v_res_5242_; 
v_res_5242_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__1_spec__1(v_00_u03b2_5239_, v_a_5240_, v_x_5241_);
lean_dec(v_x_5241_);
lean_dec(v_a_5240_);
return v_res_5242_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__0___redArg(lean_object* v_f_5243_, lean_object* v_v_5244_, lean_object* v___y_5245_, lean_object* v___y_5246_, lean_object* v___y_5247_, lean_object* v___y_5248_){
_start:
{
if (lean_ptr_tag(v_v_5244_) == 0)
{
lean_object* v_code_5250_; lean_object* v___x_5252_; uint8_t v_isShared_5253_; uint8_t v_isSharedCheck_5262_; 
v_code_5250_ = lean_ctor_get(v_v_5244_, 0);
v_isSharedCheck_5262_ = !lean_is_exclusive(v_v_5244_);
if (v_isSharedCheck_5262_ == 0)
{
v___x_5252_ = v_v_5244_;
v_isShared_5253_ = v_isSharedCheck_5262_;
goto v_resetjp_5251_;
}
else
{
lean_inc(v_code_5250_);
lean_dec(v_v_5244_);
v___x_5252_ = lean_box(0);
v_isShared_5253_ = v_isSharedCheck_5262_;
goto v_resetjp_5251_;
}
v_resetjp_5251_:
{
lean_object* v___x_5254_; 
lean_inc(v___y_5248_);
lean_inc_ref(v___y_5247_);
lean_inc(v___y_5246_);
lean_inc_ref(v___y_5245_);
v___x_5254_ = lean_apply_6(v_f_5243_, v_code_5250_, v___y_5245_, v___y_5246_, v___y_5247_, v___y_5248_, lean_box(0));
if (lean_ptr_tag(v___x_5254_) == 0)
{
lean_object* v_a_5255_; lean_object* v___x_5257_; 
v_a_5255_ = lean_ctor_get(v___x_5254_, 0);
lean_inc(v_a_5255_);
lean_dec_ref_known(v___x_5254_, 1);
if (v_isShared_5253_ == 0)
{
lean_ctor_set(v___x_5252_, 0, v_a_5255_);
v___x_5257_ = v___x_5252_;
goto v_reusejp_5256_;
}
else
{
lean_object* v_reuseFailAlloc_5259_; 
v_reuseFailAlloc_5259_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5259_, 0, v_a_5255_);
v___x_5257_ = v_reuseFailAlloc_5259_;
goto v_reusejp_5256_;
}
v_reusejp_5256_:
{
uint8_t v_tag_5258_; 
v_tag_5258_ = 0;
struct lean_results_1 _res = {v___x_5257_, v_tag_5258_};
return _res;
}
}
else
{
lean_object* v_a_5260_; uint8_t v_tag_5261_; 
lean_del_object(v___x_5252_);
v_a_5260_ = lean_ctor_get(v___x_5254_, 0);
lean_inc(v_a_5260_);
lean_dec_ref_known(v___x_5254_, 1);
v_tag_5261_ = 1;
struct lean_results_1 _res = {v_a_5260_, v_tag_5261_};
return _res;
}
}
}
else
{
uint8_t v_tag_5263_; 
lean_dec_ref(v_f_5243_);
v_tag_5263_ = 0;
struct lean_results_1 _res = {v_v_5244_, v_tag_5263_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__0___redArg___boxed(lean_object* v_f_5264_, lean_object* v_v_5265_, lean_object* v___y_5266_, lean_object* v___y_5267_, lean_object* v___y_5268_, lean_object* v___y_5269_, lean_object* v___y_5270_){
_start:
{
lean_object* v_res_5271_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__0___redArg(v_f_5264_, v_v_5265_, v___y_5266_, v___y_5267_, v___y_5268_, v___y_5269_);
v_res_5271_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5271_, 0, _res.v0);
}
lean_dec(v___y_5269_);
lean_dec_ref(v___y_5268_);
lean_dec(v___y_5267_);
lean_dec_ref(v___y_5266_);
return v_res_5271_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__0(uint8_t v_pu_5272_, lean_object* v_f_5273_, lean_object* v_v_5274_, lean_object* v___y_5275_, lean_object* v___y_5276_, lean_object* v___y_5277_, lean_object* v___y_5278_){
_start:
{
return l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__0___redArg(v_f_5273_, v_v_5274_, v___y_5275_, v___y_5276_, v___y_5277_, v___y_5278_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__0___boxed(lean_object* v_pu_5282_, lean_object* v_f_5283_, lean_object* v_v_5284_, lean_object* v___y_5285_, lean_object* v___y_5286_, lean_object* v___y_5287_, lean_object* v___y_5288_, lean_object* v___y_5289_){
_start:
{
uint8_t v_pu_boxed_5290_; lean_object* v_res_5291_; 
v_pu_boxed_5290_ = lean_unbox(v_pu_5282_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__0(v_pu_boxed_5290_, v_f_5283_, v_v_5284_, v___y_5285_, v___y_5286_, v___y_5287_, v___y_5288_);
v_res_5291_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5291_, 0, _res.v0);
}
lean_dec(v___y_5288_);
lean_dec_ref(v___y_5287_);
lean_dec(v___y_5286_);
lean_dec_ref(v___y_5285_);
return v_res_5291_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__3(lean_object* v_x_5292_, lean_object* v_x_5293_){
_start:
{
if (!lean_is_scalar(v_x_5293_))
{
lean_object* v_key_5294_; lean_object* v_value_5295_; lean_object* v_tail_5296_; lean_object* v___x_5297_; lean_object* v___x_5298_; 
v_key_5294_ = lean_ctor_get(v_x_5293_, 0);
v_value_5295_ = lean_ctor_get(v_x_5293_, 1);
v_tail_5296_ = lean_ctor_get(v_x_5293_, 2);
lean_inc(v_value_5295_);
lean_inc(v_key_5294_);
v___x_5297_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5297_, 0, v_key_5294_);
lean_ctor_set(v___x_5297_, 1, v_value_5295_);
v___x_5298_ = lean_array_push(v_x_5292_, v___x_5297_);
v_x_5292_ = v___x_5298_;
v_x_5293_ = v_tail_5296_;
goto _start;
}
else
{
return v_x_5292_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__3___boxed(lean_object* v_x_5300_, lean_object* v_x_5301_){
_start:
{
lean_object* v_res_5302_; 
v_res_5302_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__3(v_x_5300_, v_x_5301_);
lean_dec(v_x_5301_);
return v_res_5302_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__4(lean_object* v_as_5303_, size_t v_i_5304_, size_t v_stop_5305_, lean_object* v_b_5306_){
_start:
{
uint8_t v___x_5307_; 
v___x_5307_ = lean_usize_dec_eq(v_i_5304_, v_stop_5305_);
if (v___x_5307_ == 0)
{
lean_object* v___x_5308_; lean_object* v___x_5309_; size_t v___x_5310_; size_t v___x_5311_; 
v___x_5308_ = lean_array_uget_borrowed(v_as_5303_, v_i_5304_);
v___x_5309_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__3(v_b_5306_, v___x_5308_);
v___x_5310_ = ((size_t)1ULL);
v___x_5311_ = lean_usize_add(v_i_5304_, v___x_5310_);
v_i_5304_ = v___x_5311_;
v_b_5306_ = v___x_5309_;
goto _start;
}
else
{
return v_b_5306_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__4___boxed(lean_object* v_as_5313_, lean_object* v_i_5314_, lean_object* v_stop_5315_, lean_object* v_b_5316_){
_start:
{
size_t v_i_boxed_5317_; size_t v_stop_boxed_5318_; lean_object* v_res_5319_; 
v_i_boxed_5317_ = lean_unbox_usize(v_i_5314_);
lean_dec(v_i_5314_);
v_stop_boxed_5318_ = lean_unbox_usize(v_stop_5315_);
lean_dec(v_stop_5315_);
v_res_5319_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__4(v_as_5313_, v_i_boxed_5317_, v_stop_boxed_5318_, v_b_5316_);
lean_dec_ref(v_as_5313_);
return v_res_5319_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__1(uint8_t v_a_5320_, size_t v_sz_5321_, size_t v_i_5322_, lean_object* v_bs_5323_, lean_object* v___y_5324_, lean_object* v___y_5325_, lean_object* v___y_5326_, lean_object* v___y_5327_){
_start:
{
uint8_t v___x_5329_; 
v___x_5329_ = lean_usize_dec_lt(v_i_5322_, v_sz_5321_);
if (v___x_5329_ == 0)
{
uint8_t v_tag_5330_; 
v_tag_5330_ = 0;
struct lean_results_1 _res = {v_bs_5323_, v_tag_5330_};
return _res;
}
else
{
lean_object* v_v_5331_; lean_object* v_fst_5332_; lean_object* v_snd_5333_; lean_object* v___x_5335_; uint8_t v_isShared_5336_; uint8_t v_isSharedCheck_5351_; 
v_v_5331_ = lean_array_uget(v_bs_5323_, v_i_5322_);
v_fst_5332_ = lean_ctor_get(v_v_5331_, 0);
v_snd_5333_ = lean_ctor_get(v_v_5331_, 1);
v_isSharedCheck_5351_ = !lean_is_exclusive(v_v_5331_);
if (v_isSharedCheck_5351_ == 0)
{
v___x_5335_ = v_v_5331_;
v_isShared_5336_ = v_isSharedCheck_5351_;
goto v_resetjp_5334_;
}
else
{
lean_inc(v_snd_5333_);
lean_inc(v_fst_5332_);
lean_dec(v_v_5331_);
v___x_5335_ = lean_box(0);
v_isShared_5336_ = v_isSharedCheck_5351_;
goto v_resetjp_5334_;
}
v_resetjp_5334_:
{
lean_object* v___x_5337_; lean_object* v_bs_x27_5338_; lean_object* v___y_5339_; uint8_t v___y_5340_; 
v___x_5337_ = lean_unsigned_to_nat(0u);
v_bs_x27_5338_ = lean_array_uset(v_bs_5323_, v_i_5322_, v___x_5337_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getBinderName(v_fst_5332_, v___y_5324_, v___y_5325_, v___y_5326_, v___y_5327_);
v___y_5339_ = _res.v0;
v___y_5340_ = _res.v1;
}
if (v___y_5340_ == 0)
{
lean_object* v___x_5341_; lean_object* v___x_5343_; 
v___x_5341_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___y_5339_, v_a_5320_);
if (v_isShared_5336_ == 0)
{
lean_ctor_set(v___x_5335_, 0, v___x_5341_);
v___x_5343_ = v___x_5335_;
goto v_reusejp_5342_;
}
else
{
lean_object* v_reuseFailAlloc_5349_; 
v_reuseFailAlloc_5349_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5349_, 0, v___x_5341_);
lean_ctor_set(v_reuseFailAlloc_5349_, 1, v_snd_5333_);
v___x_5343_ = v_reuseFailAlloc_5349_;
goto v_reusejp_5342_;
}
v_reusejp_5342_:
{
size_t v___x_5344_; size_t v___x_5345_; lean_object* v___x_5346_; 
v___x_5344_ = ((size_t)1ULL);
v___x_5345_ = lean_usize_add(v_i_5322_, v___x_5344_);
v___x_5346_ = lean_array_uset(v_bs_x27_5338_, v_i_5322_, v___x_5343_);
v_i_5322_ = v___x_5345_;
v_bs_5323_ = v___x_5346_;
goto _start;
}
}
else
{
uint8_t v_tag_5350_; 
lean_dec_ref(v_bs_x27_5338_);
lean_del_object(v___x_5335_);
lean_dec(v_snd_5333_);
v_tag_5350_ = 1;
struct lean_results_1 _res = {v___y_5339_, v_tag_5350_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__1___boxed(lean_object* v_a_5352_, lean_object* v_sz_5353_, lean_object* v_i_5354_, lean_object* v_bs_5355_, lean_object* v___y_5356_, lean_object* v___y_5357_, lean_object* v___y_5358_, lean_object* v___y_5359_, lean_object* v___y_5360_){
_start:
{
uint8_t v_a_1909__boxed_5361_; size_t v_sz_boxed_5362_; size_t v_i_boxed_5363_; lean_object* v_res_5364_; 
v_a_1909__boxed_5361_ = lean_unbox(v_a_5352_);
v_sz_boxed_5362_ = lean_unbox_usize(v_sz_5353_);
lean_dec(v_sz_5353_);
v_i_boxed_5363_ = lean_unbox_usize(v_i_5354_);
lean_dec(v_i_5354_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__1(v_a_1909__boxed_5361_, v_sz_boxed_5362_, v_i_boxed_5363_, v_bs_5355_, v___y_5356_, v___y_5357_, v___y_5358_, v___y_5359_);
v_res_5364_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5364_, 0, _res.v0);
}
lean_dec(v___y_5359_);
lean_dec_ref(v___y_5358_);
lean_dec(v___y_5357_);
lean_dec_ref(v___y_5356_);
return v_res_5364_;
}
}
LEAN_EXPORT lean_object* l_Prod_repr___at___00Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2_spec__2___redArg(lean_object* v_x_5365_){
_start:
{
lean_object* v_fst_5366_; lean_object* v_snd_5367_; lean_object* v___x_5369_; uint8_t v_isShared_5370_; uint8_t v_isSharedCheck_5390_; 
v_fst_5366_ = lean_ctor_get(v_x_5365_, 0);
v_snd_5367_ = lean_ctor_get(v_x_5365_, 1);
v_isSharedCheck_5390_ = !lean_is_exclusive(v_x_5365_);
if (v_isSharedCheck_5390_ == 0)
{
v___x_5369_ = v_x_5365_;
v_isShared_5370_ = v_isSharedCheck_5390_;
goto v_resetjp_5368_;
}
else
{
lean_inc(v_snd_5367_);
lean_inc(v_fst_5366_);
lean_dec(v_x_5365_);
v___x_5369_ = lean_box(0);
v_isShared_5370_ = v_isSharedCheck_5390_;
goto v_resetjp_5368_;
}
v_resetjp_5368_:
{
lean_object* v___x_5371_; lean_object* v___x_5372_; lean_object* v___x_5373_; lean_object* v___x_5375_; 
v___x_5371_ = l_String_quote(v_fst_5366_);
v___x_5372_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_5372_, 0, v___x_5371_);
v___x_5373_ = lean_box(0);
if (v_isShared_5370_ == 0)
{
lean_ctor_set_tag(v___x_5369_, 1);
lean_ctor_set(v___x_5369_, 1, v___x_5373_);
lean_ctor_set(v___x_5369_, 0, v___x_5372_);
v___x_5375_ = v___x_5369_;
goto v_reusejp_5374_;
}
else
{
lean_object* v_reuseFailAlloc_5389_; 
v_reuseFailAlloc_5389_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5389_, 0, v___x_5372_);
lean_ctor_set(v_reuseFailAlloc_5389_, 1, v___x_5373_);
v___x_5375_ = v_reuseFailAlloc_5389_;
goto v_reusejp_5374_;
}
v_reusejp_5374_:
{
lean_object* v___x_5376_; lean_object* v___x_5377_; lean_object* v___x_5378_; lean_object* v___x_5379_; lean_object* v___x_5380_; lean_object* v___x_5381_; lean_object* v___x_5382_; lean_object* v___x_5383_; lean_object* v___x_5384_; lean_object* v___x_5385_; lean_object* v___x_5386_; uint8_t v___x_5387_; lean_object* v___x_5388_; 
v___x_5376_ = l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat(v_snd_5367_);
v___x_5377_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5377_, 0, v___x_5376_);
lean_ctor_set(v___x_5377_, 1, v___x_5375_);
v___x_5378_ = l_List_reverse___redArg(v___x_5377_);
v___x_5379_ = ((lean_object*)(l_List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0___redArg___closed__5));
v___x_5380_ = l_Std_Format_joinSep___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat_spec__3(v___x_5378_, v___x_5379_);
v___x_5381_ = lean_obj_once(&l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__7, &l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__7_once, _init_l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__7);
v___x_5382_ = ((lean_object*)(l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__8));
v___x_5383_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5383_, 0, v___x_5382_);
lean_ctor_set(v___x_5383_, 1, v___x_5380_);
v___x_5384_ = ((lean_object*)(l_Lean_Compiler_LCNF_UnreachableBranches_Value_toFormat___closed__9));
v___x_5385_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5385_, 0, v___x_5383_);
lean_ctor_set(v___x_5385_, 1, v___x_5384_);
v___x_5386_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5386_, 0, v___x_5381_);
lean_ctor_set(v___x_5386_, 1, v___x_5385_);
v___x_5387_ = 0;
v___x_5388_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5388_, 0, v___x_5386_);
lean_ctor_set_uint8(v___x_5388_, sizeof(void*)*1, v___x_5387_);
return v___x_5388_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2_spec__3_spec__4_spec__7(lean_object* v_x_5391_, lean_object* v_x_5392_, lean_object* v_x_5393_){
_start:
{
if (!lean_is_scalar(v_x_5393_))
{
lean_object* v_head_5394_; lean_object* v_tail_5395_; lean_object* v___x_5397_; uint8_t v_isShared_5398_; uint8_t v_isSharedCheck_5405_; 
v_head_5394_ = lean_ctor_get(v_x_5393_, 0);
v_tail_5395_ = lean_ctor_get(v_x_5393_, 1);
v_isSharedCheck_5405_ = !lean_is_exclusive(v_x_5393_);
if (v_isSharedCheck_5405_ == 0)
{
v___x_5397_ = v_x_5393_;
v_isShared_5398_ = v_isSharedCheck_5405_;
goto v_resetjp_5396_;
}
else
{
lean_inc(v_tail_5395_);
lean_inc(v_head_5394_);
lean_dec(v_x_5393_);
v___x_5397_ = lean_box(0);
v_isShared_5398_ = v_isSharedCheck_5405_;
goto v_resetjp_5396_;
}
v_resetjp_5396_:
{
lean_object* v___x_5400_; 
lean_inc(v_x_5391_);
if (v_isShared_5398_ == 0)
{
lean_ctor_set_tag(v___x_5397_, 5);
lean_ctor_set(v___x_5397_, 1, v_x_5391_);
lean_ctor_set(v___x_5397_, 0, v_x_5392_);
v___x_5400_ = v___x_5397_;
goto v_reusejp_5399_;
}
else
{
lean_object* v_reuseFailAlloc_5404_; 
v_reuseFailAlloc_5404_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5404_, 0, v_x_5392_);
lean_ctor_set(v_reuseFailAlloc_5404_, 1, v_x_5391_);
v___x_5400_ = v_reuseFailAlloc_5404_;
goto v_reusejp_5399_;
}
v_reusejp_5399_:
{
lean_object* v___x_5401_; lean_object* v___x_5402_; 
v___x_5401_ = l_Prod_repr___at___00Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2_spec__2___redArg(v_head_5394_);
v___x_5402_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5402_, 0, v___x_5400_);
lean_ctor_set(v___x_5402_, 1, v___x_5401_);
v_x_5392_ = v___x_5402_;
v_x_5393_ = v_tail_5395_;
goto _start;
}
}
}
else
{
lean_dec(v_x_5391_);
return v_x_5392_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2_spec__3_spec__4(lean_object* v_x_5406_, lean_object* v_x_5407_, lean_object* v_x_5408_){
_start:
{
if (!lean_is_scalar(v_x_5408_))
{
lean_object* v_head_5409_; lean_object* v_tail_5410_; lean_object* v___x_5412_; uint8_t v_isShared_5413_; uint8_t v_isSharedCheck_5420_; 
v_head_5409_ = lean_ctor_get(v_x_5408_, 0);
v_tail_5410_ = lean_ctor_get(v_x_5408_, 1);
v_isSharedCheck_5420_ = !lean_is_exclusive(v_x_5408_);
if (v_isSharedCheck_5420_ == 0)
{
v___x_5412_ = v_x_5408_;
v_isShared_5413_ = v_isSharedCheck_5420_;
goto v_resetjp_5411_;
}
else
{
lean_inc(v_tail_5410_);
lean_inc(v_head_5409_);
lean_dec(v_x_5408_);
v___x_5412_ = lean_box(0);
v_isShared_5413_ = v_isSharedCheck_5420_;
goto v_resetjp_5411_;
}
v_resetjp_5411_:
{
lean_object* v___x_5415_; 
lean_inc(v_x_5406_);
if (v_isShared_5413_ == 0)
{
lean_ctor_set_tag(v___x_5412_, 5);
lean_ctor_set(v___x_5412_, 1, v_x_5406_);
lean_ctor_set(v___x_5412_, 0, v_x_5407_);
v___x_5415_ = v___x_5412_;
goto v_reusejp_5414_;
}
else
{
lean_object* v_reuseFailAlloc_5419_; 
v_reuseFailAlloc_5419_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5419_, 0, v_x_5407_);
lean_ctor_set(v_reuseFailAlloc_5419_, 1, v_x_5406_);
v___x_5415_ = v_reuseFailAlloc_5419_;
goto v_reusejp_5414_;
}
v_reusejp_5414_:
{
lean_object* v___x_5416_; lean_object* v___x_5417_; lean_object* v___x_5418_; 
v___x_5416_ = l_Prod_repr___at___00Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2_spec__2___redArg(v_head_5409_);
v___x_5417_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5417_, 0, v___x_5415_);
lean_ctor_set(v___x_5417_, 1, v___x_5416_);
v___x_5418_ = l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2_spec__3_spec__4_spec__7(v_x_5406_, v___x_5417_, v_tail_5410_);
return v___x_5418_;
}
}
}
else
{
lean_dec(v_x_5406_);
return v_x_5407_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2_spec__3(lean_object* v_x_5421_, lean_object* v_x_5422_){
_start:
{
if (!lean_is_scalar(v_x_5421_))
{
lean_object* v_tail_5424_; 
v_tail_5424_ = lean_ctor_get(v_x_5421_, 1);
if (!lean_is_scalar(v_tail_5424_))
{
lean_object* v_head_5427_; lean_object* v___x_5428_; lean_object* v___x_5429_; 
lean_inc_ref(v_tail_5424_);
v_head_5427_ = lean_ctor_get(v_x_5421_, 0);
lean_inc(v_head_5427_);
lean_dec_ref_known(v_x_5421_, 2);
v___x_5428_ = l_Prod_repr___at___00Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2_spec__2___redArg(v_head_5427_);
v___x_5429_ = l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2_spec__3_spec__4(v_x_5422_, v___x_5428_, v_tail_5424_);
return v___x_5429_;
}
else
{
lean_object* v_head_5425_; lean_object* v___x_5426_; 
lean_dec(v_x_5422_);
v_head_5425_ = lean_ctor_get(v_x_5421_, 0);
lean_inc(v_head_5425_);
lean_dec_ref_known(v_x_5421_, 2);
v___x_5426_ = l_Prod_repr___at___00Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2_spec__2___redArg(v_head_5425_);
return v___x_5426_;
}
}
else
{
lean_object* v___x_5423_; 
lean_dec(v_x_5422_);
v___x_5423_ = lean_box(0);
return v___x_5423_;
}
}
}
static lean_object* _init_l_Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2___closed__1(void){
_start:
{
lean_object* v___x_5431_; lean_object* v___x_5432_; 
v___x_5431_ = ((lean_object*)(l_Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2___closed__0));
v___x_5432_ = lean_string_length(v___x_5431_);
return v___x_5432_;
}
}
static lean_object* _init_l_Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2___closed__2(void){
_start:
{
lean_object* v___x_5433_; lean_object* v___x_5434_; 
v___x_5433_ = lean_obj_once(&l_Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2___closed__1, &l_Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2___closed__1_once, _init_l_Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2___closed__1);
v___x_5434_ = lean_nat_to_int(v___x_5433_);
return v___x_5434_;
}
}
LEAN_EXPORT lean_object* l_Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2(lean_object* v_xs_5440_){
_start:
{
lean_object* v___x_5441_; lean_object* v___x_5442_; uint8_t v___x_5443_; 
v___x_5441_ = lean_array_get_size(v_xs_5440_);
v___x_5442_ = lean_unsigned_to_nat(0u);
v___x_5443_ = lean_nat_dec_eq(v___x_5441_, v___x_5442_);
if (v___x_5443_ == 0)
{
lean_object* v___x_5444_; lean_object* v___x_5445_; lean_object* v___x_5446_; lean_object* v___x_5447_; lean_object* v___x_5448_; lean_object* v___x_5449_; lean_object* v___x_5450_; lean_object* v___x_5451_; lean_object* v___x_5452_; lean_object* v___x_5453_; 
v___x_5444_ = lean_array_to_list(v_xs_5440_);
v___x_5445_ = ((lean_object*)(l_List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0___redArg___closed__5));
v___x_5446_ = l_Std_Format_joinSep___at___00Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2_spec__3(v___x_5444_, v___x_5445_);
v___x_5447_ = lean_obj_once(&l_Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2___closed__2, &l_Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2___closed__2_once, _init_l_Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2___closed__2);
v___x_5448_ = ((lean_object*)(l_Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2___closed__3));
v___x_5449_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5449_, 0, v___x_5448_);
lean_ctor_set(v___x_5449_, 1, v___x_5446_);
v___x_5450_ = ((lean_object*)(l_List_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_Value_addChoice_spec__0___redArg___closed__10));
v___x_5451_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5451_, 0, v___x_5449_);
lean_ctor_set(v___x_5451_, 1, v___x_5450_);
v___x_5452_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5452_, 0, v___x_5447_);
lean_ctor_set(v___x_5452_, 1, v___x_5451_);
v___x_5453_ = l_Std_Format_fill(v___x_5452_);
return v___x_5453_;
}
else
{
lean_object* v___x_5454_; 
lean_dec_ref(v_xs_5440_);
v___x_5454_ = ((lean_object*)(l_Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2___closed__5));
return v___x_5454_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_UnreachableBranches_elimDead(lean_object* v_assignment_5457_, lean_object* v_decl_5458_, lean_object* v_a_5459_, lean_object* v_a_5460_, lean_object* v_a_5461_, lean_object* v_a_5462_){
_start:
{
lean_object* v___y_5465_; lean_object* v___y_5466_; lean_object* v___y_5467_; lean_object* v___y_5468_; lean_object* v_toCold_5485_; lean_object* v_options_5486_; uint8_t v_hasTrace_5487_; 
v_toCold_5485_ = lean_ctor_get(v_a_5461_, 0);
v_options_5486_ = lean_ctor_get(v_toCold_5485_, 2);
v_hasTrace_5487_ = lean_ctor_get_uint8(v_options_5486_, sizeof(void*)*1);
if (v_hasTrace_5487_ == 0)
{
v___y_5465_ = v_a_5459_;
v___y_5466_ = v_a_5460_;
v___y_5467_ = v_a_5461_;
v___y_5468_ = v_a_5462_;
goto v___jp_5464_;
}
else
{
lean_object* v_inheritedTraceOptions_5488_; lean_object* v_cls_5489_; uint8_t v___y_5491_; lean_object* v___y_5492_; lean_object* v___x_5515_; uint8_t v___x_5516_; 
v_inheritedTraceOptions_5488_ = lean_ctor_get(v_toCold_5485_, 11);
v_cls_5489_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__2));
v___x_5515_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__6, &l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__6_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__6);
v___x_5516_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_5488_, v_options_5486_, v___x_5515_);
if (v___x_5516_ == 0)
{
v___y_5465_ = v_a_5459_;
v___y_5466_ = v_a_5460_;
v___y_5467_ = v_a_5461_;
v___y_5468_ = v_a_5462_;
goto v___jp_5464_;
}
else
{
lean_object* v_size_5517_; lean_object* v_buckets_5518_; lean_object* v___x_5519_; lean_object* v___x_5520_; lean_object* v___x_5521_; uint8_t v___x_5522_; 
v_size_5517_ = lean_ctor_get(v_assignment_5457_, 0);
v_buckets_5518_ = lean_ctor_get(v_assignment_5457_, 1);
v___x_5519_ = lean_mk_empty_array_with_capacity(v_size_5517_);
v___x_5520_ = lean_unsigned_to_nat(0u);
v___x_5521_ = lean_array_get_size(v_buckets_5518_);
v___x_5522_ = lean_nat_dec_lt(v___x_5520_, v___x_5521_);
if (v___x_5522_ == 0)
{
v___y_5491_ = v___x_5516_;
v___y_5492_ = v___x_5519_;
goto v___jp_5490_;
}
else
{
size_t v___x_5523_; size_t v___x_5524_; lean_object* v___x_5525_; 
v___x_5523_ = ((size_t)0ULL);
v___x_5524_ = lean_usize_of_nat(v___x_5521_);
v___x_5525_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__4(v_buckets_5518_, v___x_5523_, v___x_5524_, v___x_5519_);
v___y_5491_ = v___x_5516_;
v___y_5492_ = v___x_5525_;
goto v___jp_5490_;
}
}
v___jp_5490_:
{
size_t v_sz_5493_; size_t v___x_5494_; lean_object* v___y_5495_; uint8_t v___y_5496_; 
v_sz_5493_ = lean_array_size(v___y_5492_);
v___x_5494_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__1(v___y_5491_, v_sz_5493_, v___x_5494_, v___y_5492_, v_a_5459_, v_a_5460_, v_a_5461_, v_a_5462_);
v___y_5495_ = _res.v0;
v___y_5496_ = _res.v1;
}
if (v___y_5496_ == 0)
{
lean_object* v_toSignature_5497_; lean_object* v_name_5498_; lean_object* v___x_5499_; lean_object* v___x_5500_; lean_object* v___x_5501_; lean_object* v___x_5502_; lean_object* v___x_5503_; lean_object* v___x_5504_; lean_object* v___x_5505_; lean_object* v___x_5506_; lean_object* v___x_5507_; lean_object* v___x_5508_; lean_object* v___x_5509_; lean_object* v___x_5510_; lean_object* v___y_5511_; uint8_t v___y_5512_; 
v_toSignature_5497_ = lean_ctor_get(v_decl_5458_, 0);
v_name_5498_ = lean_ctor_get(v_toSignature_5497_, 0);
v___x_5499_ = ((lean_object*)(l_Lean_Compiler_LCNF_UnreachableBranches_elimDead___closed__0));
lean_inc(v_name_5498_);
v___x_5500_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_5498_, v___y_5491_);
v___x_5501_ = lean_string_append(v___x_5499_, v___x_5500_);
lean_dec_ref(v___x_5500_);
v___x_5502_ = ((lean_object*)(l_Lean_Compiler_LCNF_UnreachableBranches_elimDead___closed__1));
v___x_5503_ = lean_string_append(v___x_5501_, v___x_5502_);
v___x_5504_ = l_Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2(v___y_5495_);
v___x_5505_ = l_Std_Format_defWidth;
v___x_5506_ = lean_unsigned_to_nat(0u);
v___x_5507_ = l_Std_Format_pretty(v___x_5504_, v___x_5505_, v___x_5506_, v___x_5506_);
v___x_5508_ = lean_string_append(v___x_5503_, v___x_5507_);
lean_dec_ref(v___x_5507_);
v___x_5509_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_5509_, 0, v___x_5508_);
v___x_5510_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5510_, 0, v___x_5509_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go_spec__2(v_cls_5489_, v___x_5510_, v_a_5459_, v_a_5460_, v_a_5461_, v_a_5462_);
v___y_5511_ = _res.v0;
v___y_5512_ = _res.v1;
}
if (v___y_5512_ == 0)
{
lean_dec(v___y_5511_);
v___y_5465_ = v_a_5459_;
v___y_5466_ = v_a_5460_;
v___y_5467_ = v_a_5461_;
v___y_5468_ = v_a_5462_;
goto v___jp_5464_;
}
else
{
uint8_t v_tag_5513_; 
lean_dec_ref(v_decl_5458_);
lean_dec_ref(v_assignment_5457_);
v_tag_5513_ = 1;
struct lean_results_1 _res = {v___y_5511_, v_tag_5513_};
return _res;
}
}
else
{
uint8_t v_tag_5514_; 
lean_dec_ref(v_decl_5458_);
lean_dec_ref(v_assignment_5457_);
v_tag_5514_ = 1;
struct lean_results_1 _res = {v___y_5495_, v_tag_5514_};
return _res;
}
}
}
v___jp_5464_:
{
lean_object* v_toSignature_5469_; lean_object* v_value_5470_; uint8_t v_recursive_5471_; lean_object* v_inlineAttr_x3f_5472_; lean_object* v___x_5474_; uint8_t v_isShared_5475_; uint8_t v_isSharedCheck_5484_; 
v_toSignature_5469_ = lean_ctor_get(v_decl_5458_, 0);
v_value_5470_ = lean_ctor_get(v_decl_5458_, 1);
v_recursive_5471_ = lean_ctor_get_uint8(v_decl_5458_, sizeof(void*)*3);
v_inlineAttr_x3f_5472_ = lean_ctor_get(v_decl_5458_, 2);
v_isSharedCheck_5484_ = !lean_is_exclusive(v_decl_5458_);
if (v_isSharedCheck_5484_ == 0)
{
v___x_5474_ = v_decl_5458_;
v_isShared_5475_ = v_isSharedCheck_5484_;
goto v_resetjp_5473_;
}
else
{
lean_inc(v_inlineAttr_x3f_5472_);
lean_inc(v_value_5470_);
lean_inc(v_toSignature_5469_);
lean_dec(v_decl_5458_);
v___x_5474_ = lean_box(0);
v_isShared_5475_ = v_isSharedCheck_5484_;
goto v_resetjp_5473_;
}
v_resetjp_5473_:
{
lean_object* v___x_5476_; lean_object* v___y_5477_; uint8_t v___y_5478_; 
v___x_5476_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_elimDead_go___boxed), 7, 1);
lean_closure_set(v___x_5476_, 0, v_assignment_5457_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__0___redArg(v___x_5476_, v_value_5470_, v___y_5465_, v___y_5466_, v___y_5467_, v___y_5468_);
v___y_5477_ = _res.v0;
v___y_5478_ = _res.v1;
}
if (v___y_5478_ == 0)
{
lean_object* v___x_5480_; 
if (v_isShared_5475_ == 0)
{
lean_ctor_set(v___x_5474_, 1, v___y_5477_);
v___x_5480_ = v___x_5474_;
goto v_reusejp_5479_;
}
else
{
lean_object* v_reuseFailAlloc_5482_; 
v_reuseFailAlloc_5482_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_5482_, 0, v_toSignature_5469_);
lean_ctor_set(v_reuseFailAlloc_5482_, 1, v___y_5477_);
lean_ctor_set(v_reuseFailAlloc_5482_, 2, v_inlineAttr_x3f_5472_);
lean_ctor_set_uint8(v_reuseFailAlloc_5482_, sizeof(void*)*3, v_recursive_5471_);
v___x_5480_ = v_reuseFailAlloc_5482_;
goto v_reusejp_5479_;
}
v_reusejp_5479_:
{
uint8_t v_tag_5481_; 
v_tag_5481_ = 0;
struct lean_results_1 _res = {v___x_5480_, v_tag_5481_};
return _res;
}
}
else
{
uint8_t v_tag_5483_; 
lean_del_object(v___x_5474_);
lean_dec(v_inlineAttr_x3f_5472_);
lean_dec_ref(v_toSignature_5469_);
v_tag_5483_ = 1;
struct lean_results_1 _res = {v___y_5477_, v_tag_5483_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_UnreachableBranches_elimDead___boxed(lean_object* v_assignment_5526_, lean_object* v_decl_5527_, lean_object* v_a_5528_, lean_object* v_a_5529_, lean_object* v_a_5530_, lean_object* v_a_5531_, lean_object* v_a_5532_){
_start:
{
lean_object* v_res_5533_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_UnreachableBranches_elimDead(v_assignment_5526_, v_decl_5527_, v_a_5528_, v_a_5529_, v_a_5530_, v_a_5531_);
v_res_5533_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5533_, 0, _res.v0);
}
lean_dec(v_a_5531_);
lean_dec_ref(v_a_5530_);
lean_dec(v_a_5529_);
lean_dec_ref(v_a_5528_);
return v_res_5533_;
}
}
LEAN_EXPORT lean_object* l_Prod_repr___at___00Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2_spec__2(lean_object* v_x_5534_, lean_object* v_x_5535_){
_start:
{
lean_object* v___x_5536_; 
v___x_5536_ = l_Prod_repr___at___00Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2_spec__2___redArg(v_x_5534_);
return v___x_5536_;
}
}
LEAN_EXPORT lean_object* l_Prod_repr___at___00Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2_spec__2___boxed(lean_object* v_x_5537_, lean_object* v_x_5538_){
_start:
{
lean_object* v_res_5539_; 
v_res_5539_ = l_Prod_repr___at___00Array_repr___at___00Lean_Compiler_LCNF_UnreachableBranches_elimDead_spec__2_spec__2(v_x_5537_, v_x_5538_);
lean_dec(v_x_5538_);
return v_res_5539_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__0(size_t v_sz_5540_, size_t v_i_5541_, lean_object* v_bs_5542_){
_start:
{
uint8_t v___x_5543_; 
v___x_5543_ = lean_usize_dec_lt(v_i_5541_, v_sz_5540_);
if (v___x_5543_ == 0)
{
return v_bs_5542_;
}
else
{
lean_object* v_v_5544_; lean_object* v_toSignature_5545_; lean_object* v_name_5546_; lean_object* v___x_5547_; lean_object* v_bs_x27_5548_; size_t v___x_5549_; size_t v___x_5550_; lean_object* v___x_5551_; 
v_v_5544_ = lean_array_uget_borrowed(v_bs_5542_, v_i_5541_);
v_toSignature_5545_ = lean_ctor_get(v_v_5544_, 0);
v_name_5546_ = lean_ctor_get(v_toSignature_5545_, 0);
lean_inc(v_name_5546_);
v___x_5547_ = lean_unsigned_to_nat(0u);
v_bs_x27_5548_ = lean_array_uset(v_bs_5542_, v_i_5541_, v___x_5547_);
v___x_5549_ = ((size_t)1ULL);
v___x_5550_ = lean_usize_add(v_i_5541_, v___x_5549_);
v___x_5551_ = lean_array_uset(v_bs_x27_5548_, v_i_5541_, v_name_5546_);
v_i_5541_ = v___x_5550_;
v_bs_5542_ = v___x_5551_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__0___boxed(lean_object* v_sz_5553_, lean_object* v_i_5554_, lean_object* v_bs_5555_){
_start:
{
size_t v_sz_boxed_5556_; size_t v_i_boxed_5557_; lean_object* v_res_5558_; 
v_sz_boxed_5556_ = lean_unbox_usize(v_sz_5553_);
lean_dec(v_sz_5553_);
v_i_boxed_5557_ = lean_unbox_usize(v_i_5554_);
lean_dec(v_i_5554_);
v_res_5558_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__0(v_sz_boxed_5556_, v_i_boxed_5557_, v_bs_5555_);
return v_res_5558_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__1(lean_object* v_a_5559_, lean_object* v_a_5560_){
_start:
{
if (!lean_is_scalar(v_a_5559_))
{
lean_object* v_head_5562_; lean_object* v_tail_5563_; lean_object* v___x_5565_; uint8_t v_isShared_5566_; uint8_t v_isSharedCheck_5572_; 
v_head_5562_ = lean_ctor_get(v_a_5559_, 0);
v_tail_5563_ = lean_ctor_get(v_a_5559_, 1);
v_isSharedCheck_5572_ = !lean_is_exclusive(v_a_5559_);
if (v_isSharedCheck_5572_ == 0)
{
v___x_5565_ = v_a_5559_;
v_isShared_5566_ = v_isSharedCheck_5572_;
goto v_resetjp_5564_;
}
else
{
lean_inc(v_tail_5563_);
lean_inc(v_head_5562_);
lean_dec(v_a_5559_);
v___x_5565_ = lean_box(0);
v_isShared_5566_ = v_isSharedCheck_5572_;
goto v_resetjp_5564_;
}
v_resetjp_5564_:
{
lean_object* v___x_5567_; lean_object* v___x_5569_; 
v___x_5567_ = l_Lean_MessageData_ofName(v_head_5562_);
if (v_isShared_5566_ == 0)
{
lean_ctor_set(v___x_5565_, 1, v_a_5560_);
lean_ctor_set(v___x_5565_, 0, v___x_5567_);
v___x_5569_ = v___x_5565_;
goto v_reusejp_5568_;
}
else
{
lean_object* v_reuseFailAlloc_5571_; 
v_reuseFailAlloc_5571_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5571_, 0, v___x_5567_);
lean_ctor_set(v_reuseFailAlloc_5571_, 1, v_a_5560_);
v___x_5569_ = v_reuseFailAlloc_5571_;
goto v_reusejp_5568_;
}
v_reusejp_5568_:
{
v_a_5559_ = v_tail_5563_;
v_a_5560_ = v___x_5569_;
goto _start;
}
}
}
else
{
lean_object* v___x_5561_; 
v___x_5561_ = l_List_reverse___redArg(v_a_5560_);
return v___x_5561_;
}
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Decl_elimDeadBranches___lam__0___closed__1(void){
_start:
{
lean_object* v___x_5574_; lean_object* v___x_5575_; 
v___x_5574_ = ((lean_object*)(l_Lean_Compiler_LCNF_Decl_elimDeadBranches___lam__0___closed__0));
v___x_5575_ = l_Lean_stringToMessageData(v___x_5574_);
return v___x_5575_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Decl_elimDeadBranches___lam__0(lean_object* v___y_5576_, lean_object* v_x_5577_, lean_object* v___y_5578_, lean_object* v___y_5579_, lean_object* v___y_5580_, lean_object* v___y_5581_, lean_object* v___y_5582_, lean_object* v___y_5583_){
_start:
{
lean_object* v___x_5585_; size_t v_sz_5586_; size_t v___x_5587_; lean_object* v___x_5588_; lean_object* v___x_5589_; lean_object* v___x_5590_; lean_object* v___x_5591_; lean_object* v___x_5592_; lean_object* v___x_5593_; uint8_t v_tag_5594_; 
v___x_5585_ = lean_obj_once(&l_Lean_Compiler_LCNF_Decl_elimDeadBranches___lam__0___closed__1, &l_Lean_Compiler_LCNF_Decl_elimDeadBranches___lam__0___closed__1_once, _init_l_Lean_Compiler_LCNF_Decl_elimDeadBranches___lam__0___closed__1);
v_sz_5586_ = lean_array_size(v___y_5576_);
v___x_5587_ = ((size_t)0ULL);
v___x_5588_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__0(v_sz_5586_, v___x_5587_, v___y_5576_);
v___x_5589_ = lean_array_to_list(v___x_5588_);
v___x_5590_ = lean_box(0);
v___x_5591_ = l_List_mapTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__1(v___x_5589_, v___x_5590_);
v___x_5592_ = l_Lean_MessageData_ofList(v___x_5591_);
v___x_5593_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5593_, 0, v___x_5585_);
lean_ctor_set(v___x_5593_, 1, v___x_5592_);
v_tag_5594_ = 0;
struct lean_results_1 _res = {v___x_5593_, v_tag_5594_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Decl_elimDeadBranches___lam__0___boxed(lean_object* v___y_5595_, lean_object* v_x_5596_, lean_object* v___y_5597_, lean_object* v___y_5598_, lean_object* v___y_5599_, lean_object* v___y_5600_, lean_object* v___y_5601_, lean_object* v___y_5602_, lean_object* v___y_5603_){
_start:
{
lean_object* v_res_5604_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Decl_elimDeadBranches___lam__0(v___y_5595_, v_x_5596_, v___y_5597_, v___y_5598_, v___y_5599_, v___y_5600_, v___y_5601_, v___y_5602_);
v_res_5604_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5604_, 0, _res.v0);
}
lean_dec(v___y_5602_);
lean_dec_ref(v___y_5601_);
lean_dec(v___y_5600_);
lean_dec_ref(v___y_5599_);
lean_dec(v___y_5598_);
lean_dec_ref(v___y_5597_);
lean_dec_ref(v_x_5596_);
return v_res_5604_;
}
}
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_Decl_elimDeadBranches___lam__1(lean_object* v_l_5607_, lean_object* v_r_5608_){
_start:
{
lean_object* v_toSignature_5609_; lean_object* v_toSignature_5610_; lean_object* v_name_5611_; lean_object* v_name_5612_; uint8_t v___x_5613_; lean_object* v___x_5614_; lean_object* v___x_5615_; lean_object* v___x_5616_; lean_object* v___x_5617_; uint8_t v___x_5618_; lean_object* v___x_5619_; lean_object* v___x_5620_; lean_object* v___x_5621_; lean_object* v___x_5622_; lean_object* v___x_5623_; uint8_t v___x_5624_; 
v_toSignature_5609_ = lean_ctor_get(v_l_5607_, 0);
v_toSignature_5610_ = lean_ctor_get(v_r_5608_, 0);
v_name_5611_ = lean_ctor_get(v_toSignature_5609_, 0);
lean_inc(v_name_5611_);
v_name_5612_ = lean_ctor_get(v_toSignature_5610_, 0);
lean_inc(v_name_5612_);
v___x_5613_ = 0;
v___x_5614_ = l_Lean_Compiler_LCNF_Decl_size(v___x_5613_, v_l_5607_);
lean_dec_ref(v_l_5607_);
v___x_5615_ = lean_alloc_closure((void*)(l_instDecidableEqNat___boxed), 2, 0);
v___x_5616_ = ((lean_object*)(l_Lean_Compiler_LCNF_Decl_elimDeadBranches___lam__1___closed__0));
v___x_5617_ = ((lean_object*)(l_Lean_Compiler_LCNF_Decl_elimDeadBranches___lam__1___closed__1));
v___x_5618_ = 1;
v___x_5619_ = l_Lean_Name_toString(v_name_5611_, v___x_5618_);
v___x_5620_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5620_, 0, v___x_5614_);
lean_ctor_set(v___x_5620_, 1, v___x_5619_);
v___x_5621_ = l_Lean_Compiler_LCNF_Decl_size(v___x_5613_, v_r_5608_);
lean_dec_ref(v_r_5608_);
v___x_5622_ = l_Lean_Name_toString(v_name_5612_, v___x_5618_);
v___x_5623_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5623_, 0, v___x_5621_);
lean_ctor_set(v___x_5623_, 1, v___x_5622_);
v___x_5624_ = l_Prod_Lex_instDecidableRelOfDecidableEq___redArg(v___x_5615_, v___x_5616_, v___x_5617_, v___x_5620_, v___x_5623_);
return v___x_5624_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Decl_elimDeadBranches___lam__1___boxed(lean_object* v_l_5625_, lean_object* v_r_5626_){
_start:
{
uint8_t v_res_5627_; lean_object* v_r_5628_; 
v_res_5627_ = l_Lean_Compiler_LCNF_Decl_elimDeadBranches___lam__1(v_l_5625_, v_r_5626_);
v_r_5628_ = lean_box(v_res_5627_);
return v_r_5628_;
}
}
static lean_object* _init_l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_5629_; 
v___x_5629_ = l_Lean_Compiler_LCNF_instInhabitedDecl_default___redArg();
return v___x_5629_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__2___redArg(lean_object* v___y_5630_, lean_object* v_n_5631_, lean_object* v_j_5632_, lean_object* v_a_5633_){
_start:
{
lean_object* v_zero_5634_; uint8_t v_isZero_5635_; 
v_zero_5634_ = lean_unsigned_to_nat(0u);
v_isZero_5635_ = lean_nat_dec_eq(v_j_5632_, v_zero_5634_);
if (v_isZero_5635_ == 1)
{
lean_dec(v_j_5632_);
return v_a_5633_;
}
else
{
lean_object* v___x_5636_; lean_object* v___x_5637_; lean_object* v___x_5638_; lean_object* v_toSignature_5639_; uint8_t v_safe_5640_; lean_object* v_one_5641_; lean_object* v_n_5642_; 
v___x_5636_ = lean_nat_sub(v_n_5631_, v_j_5632_);
v___x_5637_ = lean_obj_once(&l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__2___redArg___closed__0, &l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__2___redArg___closed__0_once, _init_l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__2___redArg___closed__0);
v___x_5638_ = lean_array_get_borrowed(v___x_5637_, v___y_5630_, v___x_5636_);
lean_dec(v___x_5636_);
v_toSignature_5639_ = lean_ctor_get(v___x_5638_, 0);
v_safe_5640_ = lean_ctor_get_uint8(v_toSignature_5639_, sizeof(void*)*4);
v_one_5641_ = lean_unsigned_to_nat(1u);
v_n_5642_ = lean_nat_sub(v_j_5632_, v_one_5641_);
lean_dec(v_j_5632_);
if (v_safe_5640_ == 0)
{
lean_object* v___x_5643_; lean_object* v___x_5644_; 
v___x_5643_ = lean_box(1);
v___x_5644_ = lean_array_push(v_a_5633_, v___x_5643_);
v_j_5632_ = v_n_5642_;
v_a_5633_ = v___x_5644_;
goto _start;
}
else
{
lean_object* v___x_5646_; lean_object* v___x_5647_; 
v___x_5646_ = lean_box(0);
v___x_5647_ = lean_array_push(v_a_5633_, v___x_5646_);
v_j_5632_ = v_n_5642_;
v_a_5633_ = v___x_5647_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__2___redArg___boxed(lean_object* v___y_5649_, lean_object* v_n_5650_, lean_object* v_j_5651_, lean_object* v_a_5652_){
_start:
{
lean_object* v_res_5653_; 
v_res_5653_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__2___redArg(v___y_5649_, v_n_5650_, v_j_5651_, v_a_5652_);
lean_dec(v_n_5650_);
lean_dec_ref(v___y_5649_);
return v_res_5653_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__4___redArg(lean_object* v___x_5654_, size_t v_sz_5655_, size_t v_i_5656_, lean_object* v_bs_5657_, lean_object* v___y_5658_, lean_object* v___y_5659_, lean_object* v___y_5660_, lean_object* v___y_5661_){
_start:
{
uint8_t v___x_5663_; 
v___x_5663_ = lean_usize_dec_lt(v_i_5656_, v_sz_5655_);
if (v___x_5663_ == 0)
{
uint8_t v_tag_5664_; 
v_tag_5664_ = 0;
struct lean_results_1 _res = {v_bs_5657_, v_tag_5664_};
return _res;
}
else
{
lean_object* v_v_5665_; lean_object* v_toSignature_5666_; uint8_t v_safe_5667_; lean_object* v___x_5668_; lean_object* v_bs_x27_5669_; lean_object* v_a_5671_; 
v_v_5665_ = lean_array_uget(v_bs_5657_, v_i_5656_);
v_toSignature_5666_ = lean_ctor_get(v_v_5665_, 0);
v_safe_5667_ = lean_ctor_get_uint8(v_toSignature_5666_, sizeof(void*)*4);
v___x_5668_ = lean_unsigned_to_nat(0u);
v_bs_x27_5669_ = lean_array_uset(v_bs_5657_, v_i_5656_, v___x_5668_);
if (v_safe_5667_ == 0)
{
v_a_5671_ = v_v_5665_;
goto v___jp_5670_;
}
else
{
lean_object* v___x_5677_; lean_object* v___x_5678_; lean_object* v___x_5679_; lean_object* v___y_5680_; uint8_t v___y_5681_; 
v___x_5677_ = lean_obj_once(&l_Lean_Compiler_LCNF_UnreachableBranches_getAssignment___redArg___closed__0, &l_Lean_Compiler_LCNF_UnreachableBranches_getAssignment___redArg___closed__0_once, _init_l_Lean_Compiler_LCNF_UnreachableBranches_getAssignment___redArg___closed__0);
v___x_5678_ = lean_usize_to_nat(v_i_5656_);
v___x_5679_ = lean_array_get_borrowed(v___x_5677_, v___x_5654_, v___x_5678_);
lean_dec(v___x_5678_);
lean_inc(v___x_5679_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_UnreachableBranches_elimDead(v___x_5679_, v_v_5665_, v___y_5658_, v___y_5659_, v___y_5660_, v___y_5661_);
v___y_5680_ = _res.v0;
v___y_5681_ = _res.v1;
}
if (v___y_5681_ == 0)
{
v_a_5671_ = v___y_5680_;
goto v___jp_5670_;
}
else
{
uint8_t v_tag_5682_; 
lean_dec_ref(v_bs_x27_5669_);
v_tag_5682_ = 1;
struct lean_results_1 _res = {v___y_5680_, v_tag_5682_};
return _res;
}
}
v___jp_5670_:
{
size_t v___x_5672_; size_t v___x_5673_; lean_object* v___x_5674_; 
v___x_5672_ = ((size_t)1ULL);
v___x_5673_ = lean_usize_add(v_i_5656_, v___x_5672_);
v___x_5674_ = lean_array_uset(v_bs_x27_5669_, v_i_5656_, v_a_5671_);
v_i_5656_ = v___x_5673_;
v_bs_5657_ = v___x_5674_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__4___redArg___boxed(lean_object* v___x_5683_, lean_object* v_sz_5684_, lean_object* v_i_5685_, lean_object* v_bs_5686_, lean_object* v___y_5687_, lean_object* v___y_5688_, lean_object* v___y_5689_, lean_object* v___y_5690_, lean_object* v___y_5691_){
_start:
{
size_t v_sz_boxed_5692_; size_t v_i_boxed_5693_; lean_object* v_res_5694_; 
v_sz_boxed_5692_ = lean_unbox_usize(v_sz_5684_);
lean_dec(v_sz_5684_);
v_i_boxed_5693_ = lean_unbox_usize(v_i_5685_);
lean_dec(v_i_5685_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__4___redArg(v___x_5683_, v_sz_boxed_5692_, v_i_boxed_5693_, v_bs_5686_, v___y_5687_, v___y_5688_, v___y_5689_, v___y_5690_);
v_res_5694_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5694_, 0, _res.v0);
}
lean_dec(v___y_5690_);
lean_dec_ref(v___y_5689_);
lean_dec(v___y_5688_);
lean_dec_ref(v___y_5687_);
lean_dec_ref(v___x_5683_);
return v_res_5694_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5___redArg___lam__0(uint8_t v___x_5695_, lean_object* v_l_5696_, lean_object* v_r_5697_){
_start:
{
lean_object* v_toSignature_5698_; lean_object* v_toSignature_5699_; lean_object* v_name_5700_; lean_object* v_name_5701_; uint8_t v___x_5702_; lean_object* v___x_5703_; lean_object* v___x_5704_; lean_object* v___x_5705_; lean_object* v___x_5706_; lean_object* v___x_5707_; lean_object* v___x_5708_; lean_object* v___x_5709_; lean_object* v___x_5710_; lean_object* v___x_5711_; uint8_t v___x_5712_; 
v_toSignature_5698_ = lean_ctor_get(v_l_5696_, 0);
v_toSignature_5699_ = lean_ctor_get(v_r_5697_, 0);
v_name_5700_ = lean_ctor_get(v_toSignature_5698_, 0);
lean_inc(v_name_5700_);
v_name_5701_ = lean_ctor_get(v_toSignature_5699_, 0);
lean_inc(v_name_5701_);
v___x_5702_ = 0;
v___x_5703_ = l_Lean_Compiler_LCNF_Decl_size(v___x_5702_, v_l_5696_);
lean_dec_ref(v_l_5696_);
v___x_5704_ = lean_alloc_closure((void*)(l_instDecidableEqNat___boxed), 2, 0);
v___x_5705_ = ((lean_object*)(l_Lean_Compiler_LCNF_Decl_elimDeadBranches___lam__1___closed__0));
v___x_5706_ = ((lean_object*)(l_Lean_Compiler_LCNF_Decl_elimDeadBranches___lam__1___closed__1));
v___x_5707_ = l_Lean_Name_toString(v_name_5700_, v___x_5695_);
v___x_5708_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5708_, 0, v___x_5703_);
lean_ctor_set(v___x_5708_, 1, v___x_5707_);
v___x_5709_ = l_Lean_Compiler_LCNF_Decl_size(v___x_5702_, v_r_5697_);
lean_dec_ref(v_r_5697_);
v___x_5710_ = l_Lean_Name_toString(v_name_5701_, v___x_5695_);
v___x_5711_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5711_, 0, v___x_5709_);
lean_ctor_set(v___x_5711_, 1, v___x_5710_);
v___x_5712_ = l_Prod_Lex_instDecidableRelOfDecidableEq___redArg(v___x_5704_, v___x_5705_, v___x_5706_, v___x_5708_, v___x_5711_);
return v___x_5712_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5___redArg___lam__0___boxed(lean_object* v___x_5713_, lean_object* v_l_5714_, lean_object* v_r_5715_){
_start:
{
uint8_t v___x_11740__boxed_5716_; uint8_t v_res_5717_; lean_object* v_r_5718_; 
v___x_11740__boxed_5716_ = lean_unbox(v___x_5713_);
v_res_5717_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5___redArg___lam__0(v___x_11740__boxed_5716_, v_l_5714_, v_r_5715_);
v_r_5718_ = lean_box(v_res_5717_);
return v_r_5718_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5___redArg(lean_object* v_as_5719_, size_t v_lo_5720_, size_t v_hi_5721_, size_t v_i_5722_, size_t v_k_5723_){
_start:
{
uint8_t v___x_5724_; 
v___x_5724_ = lean_usize_dec_lt(v_k_5723_, v_hi_5721_);
if (v___x_5724_ == 0)
{
uint8_t v___x_5725_; 
v___x_5725_ = lean_usize_dec_eq(v_lo_5720_, v_hi_5721_);
if (v___x_5725_ == 0)
{
lean_object* v_as_5726_; uint8_t v___x_5727_; 
v_as_5726_ = lean_array_uswap(v_as_5719_, v_i_5722_, v_hi_5721_);
v___x_5727_ = lean_usize_dec_le(v_hi_5721_, v_i_5722_);
if (v___x_5727_ == 0)
{
lean_object* v___x_5728_; size_t v___x_5729_; size_t v___x_5730_; 
v___x_5728_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5___redArg(v_as_5726_, v_lo_5720_, v_i_5722_, v_lo_5720_, v_lo_5720_);
v___x_5729_ = ((size_t)1ULL);
v___x_5730_ = lean_usize_add(v_i_5722_, v___x_5729_);
v_as_5719_ = v___x_5728_;
v_lo_5720_ = v___x_5730_;
v_i_5722_ = v___x_5730_;
v_k_5723_ = v___x_5730_;
goto _start;
}
else
{
return v_as_5726_;
}
}
else
{
return v_as_5719_;
}
}
else
{
lean_object* v___y_5733_; uint8_t v___x_5745_; 
v___x_5745_ = lean_usize_dec_eq(v_k_5723_, v_lo_5720_);
if (v___x_5745_ == 0)
{
v___y_5733_ = v_as_5719_;
goto v___jp_5732_;
}
else
{
size_t v___x_5746_; size_t v___x_5747_; size_t v___x_5748_; size_t v_mid_5749_; lean_object* v___y_5751_; lean_object* v___y_5757_; lean_object* v___x_5762_; lean_object* v___x_5763_; uint8_t v___x_5764_; 
v___x_5746_ = lean_usize_sub(v_hi_5721_, v_lo_5720_);
v___x_5747_ = ((size_t)1ULL);
v___x_5748_ = lean_usize_shift_right(v___x_5746_, v___x_5747_);
v_mid_5749_ = lean_usize_add(v_lo_5720_, v___x_5748_);
v___x_5762_ = lean_array_uget_borrowed(v_as_5719_, v_mid_5749_);
v___x_5763_ = lean_array_uget_borrowed(v_as_5719_, v_lo_5720_);
lean_inc(v___x_5763_);
lean_inc(v___x_5762_);
v___x_5764_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5___redArg___lam__0(v___x_5724_, v___x_5762_, v___x_5763_);
if (v___x_5764_ == 0)
{
v___y_5757_ = v_as_5719_;
goto v___jp_5756_;
}
else
{
lean_object* v___x_5765_; 
v___x_5765_ = lean_array_uswap(v_as_5719_, v_lo_5720_, v_mid_5749_);
v___y_5757_ = v___x_5765_;
goto v___jp_5756_;
}
v___jp_5750_:
{
lean_object* v___x_5752_; lean_object* v___x_5753_; uint8_t v___x_5754_; 
v___x_5752_ = lean_array_uget_borrowed(v___y_5751_, v_mid_5749_);
v___x_5753_ = lean_array_uget_borrowed(v___y_5751_, v_hi_5721_);
lean_inc(v___x_5753_);
lean_inc(v___x_5752_);
v___x_5754_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5___redArg___lam__0(v___x_5724_, v___x_5752_, v___x_5753_);
if (v___x_5754_ == 0)
{
v___y_5733_ = v___y_5751_;
goto v___jp_5732_;
}
else
{
lean_object* v___x_5755_; 
v___x_5755_ = lean_array_uswap(v___y_5751_, v_mid_5749_, v_hi_5721_);
v___y_5733_ = v___x_5755_;
goto v___jp_5732_;
}
}
v___jp_5756_:
{
lean_object* v___x_5758_; lean_object* v___x_5759_; uint8_t v___x_5760_; 
v___x_5758_ = lean_array_uget_borrowed(v___y_5757_, v_hi_5721_);
v___x_5759_ = lean_array_uget_borrowed(v___y_5757_, v_lo_5720_);
lean_inc(v___x_5759_);
lean_inc(v___x_5758_);
v___x_5760_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5___redArg___lam__0(v___x_5724_, v___x_5758_, v___x_5759_);
if (v___x_5760_ == 0)
{
v___y_5751_ = v___y_5757_;
goto v___jp_5750_;
}
else
{
lean_object* v___x_5761_; 
v___x_5761_ = lean_array_uswap(v___y_5757_, v_lo_5720_, v_hi_5721_);
v___y_5751_ = v___x_5761_;
goto v___jp_5750_;
}
}
}
v___jp_5732_:
{
lean_object* v___x_5734_; lean_object* v___x_5735_; uint8_t v___x_5736_; 
v___x_5734_ = lean_array_uget_borrowed(v___y_5733_, v_k_5723_);
v___x_5735_ = lean_array_uget_borrowed(v___y_5733_, v_hi_5721_);
lean_inc(v___x_5735_);
lean_inc(v___x_5734_);
v___x_5736_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5___redArg___lam__0(v___x_5724_, v___x_5734_, v___x_5735_);
if (v___x_5736_ == 0)
{
size_t v___x_5737_; size_t v___x_5738_; 
v___x_5737_ = ((size_t)1ULL);
v___x_5738_ = lean_usize_add(v_k_5723_, v___x_5737_);
v_as_5719_ = v___y_5733_;
v_k_5723_ = v___x_5738_;
goto _start;
}
else
{
lean_object* v___x_5740_; size_t v___x_5741_; size_t v___x_5742_; size_t v___x_5743_; 
v___x_5740_ = lean_array_uswap(v___y_5733_, v_i_5722_, v_k_5723_);
v___x_5741_ = ((size_t)1ULL);
v___x_5742_ = lean_usize_add(v_i_5722_, v___x_5741_);
v___x_5743_ = lean_usize_add(v_k_5723_, v___x_5741_);
v_as_5719_ = v___x_5740_;
v_i_5722_ = v___x_5742_;
v_k_5723_ = v___x_5743_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5___redArg___boxed(lean_object* v_as_5766_, lean_object* v_lo_5767_, lean_object* v_hi_5768_, lean_object* v_i_5769_, lean_object* v_k_5770_){
_start:
{
size_t v_lo_boxed_5771_; size_t v_hi_boxed_5772_; size_t v_i_boxed_5773_; size_t v_k_boxed_5774_; lean_object* v_res_5775_; 
v_lo_boxed_5771_ = lean_unbox_usize(v_lo_5767_);
lean_dec(v_lo_5767_);
v_hi_boxed_5772_ = lean_unbox_usize(v_hi_5768_);
lean_dec(v_hi_5768_);
v_i_boxed_5773_ = lean_unbox_usize(v_i_5769_);
lean_dec(v_i_5769_);
v_k_boxed_5774_ = lean_unbox_usize(v_k_5770_);
lean_dec(v_k_5770_);
v_res_5775_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5___redArg(v_as_5766_, v_lo_boxed_5771_, v_hi_boxed_5772_, v_i_boxed_5773_, v_k_boxed_5774_);
return v_res_5775_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__3___redArg(lean_object* v___y_5776_, lean_object* v___x_5777_, lean_object* v_n_5778_, lean_object* v_j_5779_, lean_object* v_a_5780_){
_start:
{
lean_object* v_zero_5781_; uint8_t v_isZero_5782_; 
v_zero_5781_ = lean_unsigned_to_nat(0u);
v_isZero_5782_ = lean_nat_dec_eq(v_j_5779_, v_zero_5781_);
if (v_isZero_5782_ == 1)
{
lean_dec(v_j_5779_);
return v_a_5780_;
}
else
{
lean_object* v___x_5783_; lean_object* v___x_5784_; lean_object* v_toSignature_5785_; lean_object* v_name_5786_; lean_object* v___x_5787_; lean_object* v_one_5788_; lean_object* v_n_5789_; lean_object* v___x_5790_; lean_object* v___x_5791_; 
v___x_5783_ = lean_nat_sub(v_n_5778_, v_j_5779_);
v___x_5784_ = lean_array_fget_borrowed(v___y_5776_, v___x_5783_);
v_toSignature_5785_ = lean_ctor_get(v___x_5784_, 0);
v_name_5786_ = lean_ctor_get(v_toSignature_5785_, 0);
v___x_5787_ = lean_box(0);
v_one_5788_ = lean_unsigned_to_nat(1u);
v_n_5789_ = lean_nat_sub(v_j_5779_, v_one_5788_);
lean_dec(v_j_5779_);
v___x_5790_ = lean_array_get_borrowed(v___x_5787_, v___x_5777_, v___x_5783_);
lean_dec(v___x_5783_);
lean_inc(v___x_5790_);
lean_inc(v_name_5786_);
v___x_5791_ = l_Lean_Compiler_LCNF_UnreachableBranches_addFunctionSummary(v_a_5780_, v_name_5786_, v___x_5790_);
v_j_5779_ = v_n_5789_;
v_a_5780_ = v___x_5791_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__3___redArg___boxed(lean_object* v___y_5793_, lean_object* v___x_5794_, lean_object* v_n_5795_, lean_object* v_j_5796_, lean_object* v_a_5797_){
_start:
{
lean_object* v_res_5798_; 
v_res_5798_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__3___redArg(v___y_5793_, v___x_5794_, v_n_5795_, v_j_5796_, v_a_5797_);
lean_dec(v_n_5795_);
lean_dec_ref(v___x_5794_);
lean_dec_ref(v___y_5793_);
return v_res_5798_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Decl_elimDeadBranches___closed__0(void){
_start:
{
lean_object* v___x_5799_; lean_object* v___x_5800_; 
v___x_5799_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__4___closed__0_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__4___closed__0_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn___lam__4___closed__0_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2_);
v___x_5800_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5800_, 0, v___x_5799_);
return v___x_5800_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Decl_elimDeadBranches___closed__1(void){
_start:
{
lean_object* v___x_5801_; lean_object* v___x_5802_; 
v___x_5801_ = lean_obj_once(&l_Lean_Compiler_LCNF_Decl_elimDeadBranches___closed__0, &l_Lean_Compiler_LCNF_Decl_elimDeadBranches___closed__0_once, _init_l_Lean_Compiler_LCNF_Decl_elimDeadBranches___closed__0);
v___x_5802_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5802_, 0, v___x_5801_);
lean_ctor_set(v___x_5802_, 1, v___x_5801_);
return v___x_5802_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Decl_elimDeadBranches(lean_object* v_decls_5806_, lean_object* v_a_5807_, lean_object* v_a_5808_, lean_object* v_a_5809_, lean_object* v_a_5810_){
_start:
{
lean_object* v___y_5813_; size_t v___y_5814_; lean_object* v___y_5815_; size_t v___y_5816_; lean_object* v___y_5817_; lean_object* v___y_5818_; lean_object* v___y_5848_; size_t v___y_5849_; lean_object* v___y_5850_; lean_object* v___y_5851_; lean_object* v___y_5852_; lean_object* v___y_5853_; lean_object* v___y_5854_; uint8_t v___y_5855_; lean_object* v___y_5856_; lean_object* v___y_5857_; uint8_t v___y_5858_; size_t v___y_5859_; lean_object* v___y_5860_; lean_object* v___y_5861_; lean_object* v_a_5862_; lean_object* v___y_5872_; size_t v___y_5873_; lean_object* v___y_5874_; lean_object* v___y_5875_; lean_object* v___y_5876_; lean_object* v___y_5877_; lean_object* v___y_5878_; uint8_t v___y_5879_; lean_object* v___y_5880_; lean_object* v___y_5881_; uint8_t v___y_5882_; size_t v___y_5883_; lean_object* v___y_5884_; lean_object* v___y_5885_; lean_object* v_a_5886_; lean_object* v___x_5898_; lean_object* v___y_5900_; size_t v___y_5901_; lean_object* v___y_5902_; lean_object* v___y_5903_; lean_object* v___y_5904_; lean_object* v___y_5905_; lean_object* v___y_5906_; uint8_t v___y_5907_; lean_object* v___y_5908_; uint8_t v___y_5909_; size_t v___y_5910_; lean_object* v___y_5911_; lean_object* v___y_5927_; lean_object* v___x_5951_; uint8_t v___x_5952_; 
v___x_5898_ = lean_unsigned_to_nat(0u);
v___x_5951_ = lean_array_get_size(v_decls_5806_);
v___x_5952_ = lean_nat_dec_eq(v___x_5951_, v___x_5898_);
if (v___x_5952_ == 0)
{
lean_object* v___f_5953_; lean_object* v___y_5955_; lean_object* v___y_5956_; lean_object* v___x_5964_; lean_object* v___x_5965_; lean_object* v___y_5967_; uint8_t v___x_5969_; 
v___f_5953_ = ((lean_object*)(l_Lean_Compiler_LCNF_Decl_elimDeadBranches___closed__3));
v___x_5964_ = lean_unsigned_to_nat(1u);
v___x_5965_ = lean_nat_sub(v___x_5951_, v___x_5964_);
v___x_5969_ = lean_nat_dec_le(v___x_5898_, v___x_5965_);
if (v___x_5969_ == 0)
{
lean_inc(v___x_5965_);
v___y_5967_ = v___x_5965_;
goto v___jp_5966_;
}
else
{
v___y_5967_ = v___x_5898_;
goto v___jp_5966_;
}
v___jp_5954_:
{
size_t v___x_5957_; lean_object* v___x_5958_; uint8_t v___x_5959_; 
v___x_5957_ = lean_usize_of_nat(v___x_5951_);
v___x_5958_ = lean_usize_to_nat(v___x_5957_);
v___x_5959_ = lean_nat_dec_eq(v___x_5958_, v___x_5951_);
lean_dec(v___x_5958_);
if (v___x_5959_ == 0)
{
lean_object* v___x_5960_; 
v___x_5960_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_5953_, v___x_5951_, v_decls_5806_, v___y_5955_, v___y_5956_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_5956_);
v___y_5927_ = v___x_5960_;
goto v___jp_5926_;
}
else
{
size_t v_lo_5961_; size_t v_hi_5962_; lean_object* v___x_5963_; 
v_lo_5961_ = lean_usize_of_nat(v___y_5955_);
lean_dec(v___y_5955_);
v_hi_5962_ = lean_usize_of_nat(v___y_5956_);
lean_dec(v___y_5956_);
v___x_5963_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5___redArg(v_decls_5806_, v_lo_5961_, v_hi_5962_, v_lo_5961_, v_lo_5961_);
v___y_5927_ = v___x_5963_;
goto v___jp_5926_;
}
}
v___jp_5966_:
{
uint8_t v___x_5968_; 
v___x_5968_ = lean_nat_dec_le(v___y_5967_, v___x_5965_);
if (v___x_5968_ == 0)
{
lean_dec(v___x_5965_);
lean_inc(v___y_5967_);
v___y_5955_ = v___y_5967_;
v___y_5956_ = v___y_5967_;
goto v___jp_5954_;
}
else
{
v___y_5955_ = v___y_5967_;
v___y_5956_ = v___x_5965_;
goto v___jp_5954_;
}
}
}
else
{
v___y_5927_ = v_decls_5806_;
goto v___jp_5926_;
}
v___jp_5812_:
{
if (lean_ptr_tag(v___y_5818_) == 0)
{
lean_object* v___x_5819_; lean_object* v_assignments_5820_; lean_object* v_funVals_5821_; lean_object* v___x_5822_; lean_object* v_env_5823_; lean_object* v_nextMacroScope_5824_; lean_object* v_ngen_5825_; lean_object* v_auxDeclNGen_5826_; lean_object* v_traceState_5827_; lean_object* v_recordedDeps_5828_; lean_object* v_messages_5829_; lean_object* v_infoState_5830_; lean_object* v_snapshotTasks_5831_; lean_object* v___x_5833_; uint8_t v_isShared_5834_; uint8_t v_isSharedCheck_5843_; 
lean_dec_ref_known(v___y_5818_, 1);
v___x_5819_ = lean_st_ref_get(v___y_5813_);
lean_dec(v___y_5813_);
v_assignments_5820_ = lean_ctor_get(v___x_5819_, 0);
lean_inc_ref(v_assignments_5820_);
v_funVals_5821_ = lean_ctor_get(v___x_5819_, 1);
lean_inc_ref(v_funVals_5821_);
lean_dec(v___x_5819_);
v___x_5822_ = lean_st_ref_take(v_a_5810_);
v_env_5823_ = lean_ctor_get(v___x_5822_, 0);
v_nextMacroScope_5824_ = lean_ctor_get(v___x_5822_, 1);
v_ngen_5825_ = lean_ctor_get(v___x_5822_, 2);
v_auxDeclNGen_5826_ = lean_ctor_get(v___x_5822_, 3);
v_traceState_5827_ = lean_ctor_get(v___x_5822_, 4);
v_recordedDeps_5828_ = lean_ctor_get(v___x_5822_, 6);
v_messages_5829_ = lean_ctor_get(v___x_5822_, 7);
v_infoState_5830_ = lean_ctor_get(v___x_5822_, 8);
v_snapshotTasks_5831_ = lean_ctor_get(v___x_5822_, 9);
v_isSharedCheck_5843_ = !lean_is_exclusive(v___x_5822_);
if (v_isSharedCheck_5843_ == 0)
{
lean_object* v_unused_5844_; 
v_unused_5844_ = lean_ctor_get(v___x_5822_, 5);
lean_dec(v_unused_5844_);
v___x_5833_ = v___x_5822_;
v_isShared_5834_ = v_isSharedCheck_5843_;
goto v_resetjp_5832_;
}
else
{
lean_inc(v_snapshotTasks_5831_);
lean_inc(v_infoState_5830_);
lean_inc(v_messages_5829_);
lean_inc(v_recordedDeps_5828_);
lean_inc(v_traceState_5827_);
lean_inc(v_auxDeclNGen_5826_);
lean_inc(v_ngen_5825_);
lean_inc(v_nextMacroScope_5824_);
lean_inc(v_env_5823_);
lean_dec(v___x_5822_);
v___x_5833_ = lean_box(0);
v_isShared_5834_ = v_isSharedCheck_5843_;
goto v_resetjp_5832_;
}
v_resetjp_5832_:
{
lean_object* v___x_5835_; lean_object* v___x_5836_; lean_object* v___x_5838_; 
lean_inc(v___y_5815_);
v___x_5835_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__3___redArg(v___y_5817_, v_funVals_5821_, v___y_5815_, v___y_5815_, v_env_5823_);
lean_dec(v___y_5815_);
lean_dec_ref(v_funVals_5821_);
v___x_5836_ = lean_obj_once(&l_Lean_Compiler_LCNF_Decl_elimDeadBranches___closed__1, &l_Lean_Compiler_LCNF_Decl_elimDeadBranches___closed__1_once, _init_l_Lean_Compiler_LCNF_Decl_elimDeadBranches___closed__1);
if (v_isShared_5834_ == 0)
{
lean_ctor_set(v___x_5833_, 5, v___x_5836_);
lean_ctor_set(v___x_5833_, 0, v___x_5835_);
v___x_5838_ = v___x_5833_;
goto v_reusejp_5837_;
}
else
{
lean_object* v_reuseFailAlloc_5842_; 
v_reuseFailAlloc_5842_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_5842_, 0, v___x_5835_);
lean_ctor_set(v_reuseFailAlloc_5842_, 1, v_nextMacroScope_5824_);
lean_ctor_set(v_reuseFailAlloc_5842_, 2, v_ngen_5825_);
lean_ctor_set(v_reuseFailAlloc_5842_, 3, v_auxDeclNGen_5826_);
lean_ctor_set(v_reuseFailAlloc_5842_, 4, v_traceState_5827_);
lean_ctor_set(v_reuseFailAlloc_5842_, 5, v___x_5836_);
lean_ctor_set(v_reuseFailAlloc_5842_, 6, v_recordedDeps_5828_);
lean_ctor_set(v_reuseFailAlloc_5842_, 7, v_messages_5829_);
lean_ctor_set(v_reuseFailAlloc_5842_, 8, v_infoState_5830_);
lean_ctor_set(v_reuseFailAlloc_5842_, 9, v_snapshotTasks_5831_);
v___x_5838_ = v_reuseFailAlloc_5842_;
goto v_reusejp_5837_;
}
v_reusejp_5837_:
{
lean_object* v___x_5839_; lean_object* v___y_5840_; uint8_t v___y_5841_; 
v___x_5839_ = lean_st_ref_put(v_a_5810_, v___x_5838_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__4___redArg(v_assignments_5820_, v___y_5814_, v___y_5816_, v___y_5817_, v_a_5807_, v_a_5808_, v_a_5809_, v_a_5810_);
v___y_5840_ = _res.v0;
v___y_5841_ = _res.v1;
}
lean_dec_ref(v_assignments_5820_);
struct lean_results_1 _res = {v___y_5840_, v___y_5841_};
return _res;
}
}
}
else
{
lean_object* v_a_5845_; uint8_t v_tag_5846_; 
lean_dec_ref(v___y_5817_);
lean_dec(v___y_5815_);
lean_dec(v___y_5813_);
v_a_5845_ = lean_ctor_get(v___y_5818_, 0);
lean_inc(v_a_5845_);
lean_dec_ref_known(v___y_5818_, 1);
v_tag_5846_ = 1;
struct lean_results_1 _res = {v_a_5845_, v_tag_5846_};
return _res;
}
}
v___jp_5847_:
{
lean_object* v___x_5863_; double v___x_5864_; double v___x_5865_; lean_object* v___x_5866_; lean_object* v___x_5867_; lean_object* v___x_5868_; lean_object* v___x_5869_; lean_object* v___x_5870_; 
v___x_5863_ = lean_io_get_num_heartbeats();
v___x_5864_ = lean_float_of_nat(v___y_5861_);
lean_dec(v___y_5861_);
v___x_5865_ = lean_float_of_nat(v___x_5863_);
lean_dec(v___x_5863_);
v___x_5866_ = lean_box_float(v___x_5864_);
v___x_5867_ = lean_box_float(v___x_5865_);
v___x_5868_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5868_, 0, v___x_5866_);
lean_ctor_set(v___x_5868_, 1, v___x_5867_);
v___x_5869_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5869_, 0, v_a_5862_);
lean_ctor_set(v___x_5869_, 1, v___x_5868_);
lean_inc_ref(v___y_5850_);
lean_inc(v___y_5854_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2(v___y_5854_, v___y_5858_, v___y_5850_, v___y_5851_, v___y_5855_, v___y_5856_, v___y_5852_, v___x_5869_, v___y_5853_, v___y_5848_, v_a_5807_, v_a_5808_, v_a_5809_, v_a_5810_);
v___x_5870_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_5870_, 0, _res.v0);
}
lean_dec_ref(v___y_5853_);
v___y_5813_ = v___y_5848_;
v___y_5814_ = v___y_5849_;
v___y_5815_ = v___y_5857_;
v___y_5816_ = v___y_5859_;
v___y_5817_ = v___y_5860_;
v___y_5818_ = v___x_5870_;
goto v___jp_5812_;
}
v___jp_5871_:
{
lean_object* v___x_5887_; double v___x_5888_; double v___x_5889_; double v___x_5890_; double v___x_5891_; double v___x_5892_; lean_object* v___x_5893_; lean_object* v___x_5894_; lean_object* v___x_5895_; lean_object* v___x_5896_; lean_object* v___x_5897_; 
v___x_5887_ = lean_io_mono_nanos_now();
v___x_5888_ = lean_float_of_nat(v___y_5885_);
lean_dec(v___y_5885_);
v___x_5889_ = lean_float_of_bits(4741671816366391296ULL);
v___x_5890_ = lean_float_div(v___x_5888_, v___x_5889_);
v___x_5891_ = lean_float_of_nat(v___x_5887_);
lean_dec(v___x_5887_);
v___x_5892_ = lean_float_div(v___x_5891_, v___x_5889_);
v___x_5893_ = lean_box_float(v___x_5890_);
v___x_5894_ = lean_box_float(v___x_5892_);
v___x_5895_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5895_, 0, v___x_5893_);
lean_ctor_set(v___x_5895_, 1, v___x_5894_);
v___x_5896_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5896_, 0, v_a_5886_);
lean_ctor_set(v___x_5896_, 1, v___x_5895_);
lean_inc_ref(v___y_5874_);
lean_inc(v___y_5878_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__2(v___y_5878_, v___y_5882_, v___y_5874_, v___y_5875_, v___y_5879_, v___y_5880_, v___y_5876_, v___x_5896_, v___y_5877_, v___y_5872_, v_a_5807_, v_a_5808_, v_a_5809_, v_a_5810_);
v___x_5897_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_5897_, 0, _res.v0);
}
lean_dec_ref(v___y_5877_);
v___y_5813_ = v___y_5872_;
v___y_5814_ = v___y_5873_;
v___y_5815_ = v___y_5881_;
v___y_5816_ = v___y_5883_;
v___y_5817_ = v___y_5884_;
v___y_5818_ = v___x_5897_;
goto v___jp_5812_;
}
v___jp_5899_:
{
lean_object* v___y_5912_; uint8_t v___y_5913_; lean_object* v___x_5914_; uint8_t v___x_5915_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__0___redArg(v_a_5810_);
v___y_5912_ = _res.v0;
v___y_5913_ = _res.v1;
}
v___x_5914_ = l_Lean_trace_profiler_useHeartbeats;
v___x_5915_ = l_Lean_Option_get___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__1(v___y_5903_, v___x_5914_);
if (v___x_5915_ == 0)
{
lean_object* v___x_5916_; lean_object* v___y_5917_; uint8_t v___y_5918_; 
v___x_5916_ = lean_io_mono_nanos_now();
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_UnreachableBranches_inferMain(v___x_5898_, v___y_5905_, v___y_5900_, v_a_5807_, v_a_5808_, v_a_5809_, v_a_5810_);
v___y_5917_ = _res.v0;
v___y_5918_ = _res.v1;
}
if (v___y_5918_ == 0)
{
lean_object* v___x_5919_; 
v___x_5919_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5919_, 0, v___y_5917_);
v___y_5872_ = v___y_5900_;
v___y_5873_ = v___y_5901_;
v___y_5874_ = v___y_5902_;
v___y_5875_ = v___y_5903_;
v___y_5876_ = v___y_5904_;
v___y_5877_ = v___y_5905_;
v___y_5878_ = v___y_5906_;
v___y_5879_ = v___y_5907_;
v___y_5880_ = v___y_5912_;
v___y_5881_ = v___y_5908_;
v___y_5882_ = v___y_5909_;
v___y_5883_ = v___y_5910_;
v___y_5884_ = v___y_5911_;
v___y_5885_ = v___x_5916_;
v_a_5886_ = v___x_5919_;
goto v___jp_5871_;
}
else
{
lean_object* v___x_5920_; 
v___x_5920_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5920_, 0, v___y_5917_);
v___y_5872_ = v___y_5900_;
v___y_5873_ = v___y_5901_;
v___y_5874_ = v___y_5902_;
v___y_5875_ = v___y_5903_;
v___y_5876_ = v___y_5904_;
v___y_5877_ = v___y_5905_;
v___y_5878_ = v___y_5906_;
v___y_5879_ = v___y_5907_;
v___y_5880_ = v___y_5912_;
v___y_5881_ = v___y_5908_;
v___y_5882_ = v___y_5909_;
v___y_5883_ = v___y_5910_;
v___y_5884_ = v___y_5911_;
v___y_5885_ = v___x_5916_;
v_a_5886_ = v___x_5920_;
goto v___jp_5871_;
}
}
else
{
lean_object* v___x_5921_; lean_object* v___y_5922_; uint8_t v___y_5923_; 
v___x_5921_ = lean_io_get_num_heartbeats();
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_UnreachableBranches_inferMain(v___x_5898_, v___y_5905_, v___y_5900_, v_a_5807_, v_a_5808_, v_a_5809_, v_a_5810_);
v___y_5922_ = _res.v0;
v___y_5923_ = _res.v1;
}
if (v___y_5923_ == 0)
{
lean_object* v___x_5924_; 
v___x_5924_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5924_, 0, v___y_5922_);
v___y_5848_ = v___y_5900_;
v___y_5849_ = v___y_5901_;
v___y_5850_ = v___y_5902_;
v___y_5851_ = v___y_5903_;
v___y_5852_ = v___y_5904_;
v___y_5853_ = v___y_5905_;
v___y_5854_ = v___y_5906_;
v___y_5855_ = v___y_5907_;
v___y_5856_ = v___y_5912_;
v___y_5857_ = v___y_5908_;
v___y_5858_ = v___y_5909_;
v___y_5859_ = v___y_5910_;
v___y_5860_ = v___y_5911_;
v___y_5861_ = v___x_5921_;
v_a_5862_ = v___x_5924_;
goto v___jp_5847_;
}
else
{
lean_object* v___x_5925_; 
v___x_5925_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5925_, 0, v___y_5922_);
v___y_5848_ = v___y_5900_;
v___y_5849_ = v___y_5901_;
v___y_5850_ = v___y_5902_;
v___y_5851_ = v___y_5903_;
v___y_5852_ = v___y_5904_;
v___y_5853_ = v___y_5905_;
v___y_5854_ = v___y_5906_;
v___y_5855_ = v___y_5907_;
v___y_5856_ = v___y_5912_;
v___y_5857_ = v___y_5908_;
v___y_5858_ = v___y_5909_;
v___y_5859_ = v___y_5910_;
v___y_5860_ = v___y_5911_;
v___y_5861_ = v___x_5921_;
v_a_5862_ = v___x_5925_;
goto v___jp_5847_;
}
}
}
v___jp_5926_:
{
lean_object* v___f_5928_; size_t v_sz_5929_; size_t v___x_5930_; lean_object* v_assignments_5931_; lean_object* v___x_5932_; lean_object* v___x_5933_; lean_object* v_funVals_5934_; lean_object* v_ctx_5935_; lean_object* v_state_5936_; lean_object* v___x_5937_; uint8_t v___x_5938_; lean_object* v___x_5939_; lean_object* v___x_5940_; lean_object* v_toCold_5941_; lean_object* v_options_5942_; uint8_t v_hasTrace_5943_; 
lean_inc_ref_n(v___y_5927_, 3);
v___f_5928_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Decl_elimDeadBranches___lam__0___boxed), 9, 1);
lean_closure_set(v___f_5928_, 0, v___y_5927_);
v_sz_5929_ = lean_array_size(v___y_5927_);
v___x_5930_ = ((size_t)0ULL);
v_assignments_5931_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_UnreachableBranches_inferMain_spec__0(v_sz_5929_, v___x_5930_, v___y_5927_);
v___x_5932_ = lean_array_get_size(v___y_5927_);
v___x_5933_ = ((lean_object*)(l_Lean_Compiler_LCNF_Decl_elimDeadBranches___closed__2));
v_funVals_5934_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__2___redArg(v___y_5927_, v___x_5932_, v___x_5932_, v___x_5933_);
v_ctx_5935_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_ctx_5935_, 0, v___y_5927_);
lean_ctor_set(v_ctx_5935_, 1, v___x_5898_);
v_state_5936_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_state_5936_, 0, v_assignments_5931_);
lean_ctor_set(v_state_5936_, 1, v_funVals_5934_);
v___x_5937_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__2));
v___x_5938_ = 1;
v___x_5939_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__3));
v___x_5940_ = lean_st_mk_ref(v_state_5936_);
v_toCold_5941_ = lean_ctor_get(v_a_5809_, 0);
v_options_5942_ = lean_ctor_get(v_toCold_5941_, 2);
v_hasTrace_5943_ = lean_ctor_get_uint8(v_options_5942_, sizeof(void*)*1);
if (v_hasTrace_5943_ == 0)
{
lean_object* v___x_5944_; 
lean_dec_ref(v___f_5928_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_UnreachableBranches_inferMain(v___x_5898_, v_ctx_5935_, v___x_5940_, v_a_5807_, v_a_5808_, v_a_5809_, v_a_5810_);
v___x_5944_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_5944_, 0, _res.v0);
}
lean_dec_ref_known(v_ctx_5935_, 2);
v___y_5813_ = v___x_5940_;
v___y_5814_ = v_sz_5929_;
v___y_5815_ = v___x_5932_;
v___y_5816_ = v___x_5930_;
v___y_5817_ = v___y_5927_;
v___y_5818_ = v___x_5944_;
goto v___jp_5812_;
}
else
{
lean_object* v_inheritedTraceOptions_5945_; lean_object* v___x_5946_; uint8_t v___x_5947_; 
v_inheritedTraceOptions_5945_ = lean_ctor_get(v_toCold_5941_, 11);
v___x_5946_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__6, &l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__6_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__6);
v___x_5947_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_5945_, v_options_5942_, v___x_5946_);
if (v___x_5947_ == 0)
{
lean_object* v___x_5948_; uint8_t v___x_5949_; 
v___x_5948_ = l_Lean_trace_profiler;
v___x_5949_ = l_Lean_Option_get___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__1(v_options_5942_, v___x_5948_);
if (v___x_5949_ == 0)
{
lean_object* v___x_5950_; 
lean_dec_ref(v___f_5928_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_UnreachableBranches_inferMain(v___x_5898_, v_ctx_5935_, v___x_5940_, v_a_5807_, v_a_5808_, v_a_5809_, v_a_5810_);
v___x_5950_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_5950_, 0, _res.v0);
}
lean_dec_ref_known(v_ctx_5935_, 2);
v___y_5813_ = v___x_5940_;
v___y_5814_ = v_sz_5929_;
v___y_5815_ = v___x_5932_;
v___y_5816_ = v___x_5930_;
v___y_5817_ = v___y_5927_;
v___y_5818_ = v___x_5950_;
goto v___jp_5812_;
}
else
{
v___y_5900_ = v___x_5940_;
v___y_5901_ = v_sz_5929_;
v___y_5902_ = v___x_5939_;
v___y_5903_ = v_options_5942_;
v___y_5904_ = v___f_5928_;
v___y_5905_ = v_ctx_5935_;
v___y_5906_ = v___x_5937_;
v___y_5907_ = v___x_5947_;
v___y_5908_ = v___x_5932_;
v___y_5909_ = v___x_5938_;
v___y_5910_ = v___x_5930_;
v___y_5911_ = v___y_5927_;
goto v___jp_5899_;
}
}
else
{
v___y_5900_ = v___x_5940_;
v___y_5901_ = v_sz_5929_;
v___y_5902_ = v___x_5939_;
v___y_5903_ = v_options_5942_;
v___y_5904_ = v___f_5928_;
v___y_5905_ = v_ctx_5935_;
v___y_5906_ = v___x_5937_;
v___y_5907_ = v___x_5947_;
v___y_5908_ = v___x_5932_;
v___y_5909_ = v___x_5938_;
v___y_5910_ = v___x_5930_;
v___y_5911_ = v___y_5927_;
goto v___jp_5899_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Decl_elimDeadBranches___boxed(lean_object* v_decls_5970_, lean_object* v_a_5971_, lean_object* v_a_5972_, lean_object* v_a_5973_, lean_object* v_a_5974_, lean_object* v_a_5975_){
_start:
{
lean_object* v_res_5976_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Decl_elimDeadBranches(v_decls_5970_, v_a_5971_, v_a_5972_, v_a_5973_, v_a_5974_);
v_res_5976_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5976_, 0, _res.v0);
}
lean_dec(v_a_5974_);
lean_dec_ref(v_a_5973_);
lean_dec(v_a_5972_);
lean_dec_ref(v_a_5971_);
return v_res_5976_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__2(lean_object* v___y_5977_, lean_object* v_n_5978_, lean_object* v_j_5979_, lean_object* v_a_5980_, lean_object* v_a_5981_){
_start:
{
lean_object* v___x_5982_; 
v___x_5982_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__2___redArg(v___y_5977_, v_n_5978_, v_j_5979_, v_a_5981_);
return v___x_5982_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__2___boxed(lean_object* v___y_5983_, lean_object* v_n_5984_, lean_object* v_j_5985_, lean_object* v_a_5986_, lean_object* v_a_5987_){
_start:
{
lean_object* v_res_5988_; 
v_res_5988_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__2(v___y_5983_, v_n_5984_, v_j_5985_, v_a_5986_, v_a_5987_);
lean_dec(v_n_5984_);
lean_dec_ref(v___y_5983_);
return v_res_5988_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__3(lean_object* v___y_5989_, lean_object* v___x_5990_, lean_object* v_n_5991_, lean_object* v_j_5992_, lean_object* v_a_5993_, lean_object* v_a_5994_){
_start:
{
lean_object* v___x_5995_; 
v___x_5995_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__3___redArg(v___y_5989_, v___x_5990_, v_n_5991_, v_j_5992_, v_a_5994_);
return v___x_5995_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__3___boxed(lean_object* v___y_5996_, lean_object* v___x_5997_, lean_object* v_n_5998_, lean_object* v_j_5999_, lean_object* v_a_6000_, lean_object* v_a_6001_){
_start:
{
lean_object* v_res_6002_; 
v_res_6002_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__3(v___y_5996_, v___x_5997_, v_n_5998_, v_j_5999_, v_a_6000_, v_a_6001_);
lean_dec(v_n_5998_);
lean_dec_ref(v___x_5997_);
lean_dec_ref(v___y_5996_);
return v_res_6002_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__4(lean_object* v___x_6003_, lean_object* v_as_6004_, size_t v_sz_6005_, size_t v_i_6006_, lean_object* v_bs_6007_, lean_object* v___y_6008_, lean_object* v___y_6009_, lean_object* v___y_6010_, lean_object* v___y_6011_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__4___redArg(v___x_6003_, v_sz_6005_, v_i_6006_, v_bs_6007_, v___y_6008_, v___y_6009_, v___y_6010_, v___y_6011_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__4___boxed(lean_object* v___x_6015_, lean_object* v_as_6016_, lean_object* v_sz_6017_, lean_object* v_i_6018_, lean_object* v_bs_6019_, lean_object* v___y_6020_, lean_object* v___y_6021_, lean_object* v___y_6022_, lean_object* v___y_6023_, lean_object* v___y_6024_){
_start:
{
size_t v_sz_boxed_6025_; size_t v_i_boxed_6026_; lean_object* v_res_6027_; 
v_sz_boxed_6025_ = lean_unbox_usize(v_sz_6017_);
lean_dec(v_sz_6017_);
v_i_boxed_6026_ = lean_unbox_usize(v_i_6018_);
lean_dec(v_i_6018_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__4(v___x_6015_, v_as_6016_, v_sz_boxed_6025_, v_i_boxed_6026_, v_bs_6019_, v___y_6020_, v___y_6021_, v___y_6022_, v___y_6023_);
v_res_6027_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6027_, 0, _res.v0);
}
lean_dec(v___y_6023_);
lean_dec_ref(v___y_6022_);
lean_dec(v___y_6021_);
lean_dec_ref(v___y_6020_);
lean_dec_ref(v_as_6016_);
lean_dec_ref(v___x_6015_);
return v_res_6027_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5(lean_object* v_n_6028_, lean_object* v_as_6029_, size_t v_lo_6030_, size_t v_hi_6031_, size_t v_i_6032_, size_t v_k_6033_, lean_object* v_hli_6034_, lean_object* v_hik_6035_, lean_object* v_hkh_6036_, lean_object* v_hhn_6037_){
_start:
{
lean_object* v___x_6038_; 
v___x_6038_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5___redArg(v_as_6029_, v_lo_6030_, v_hi_6031_, v_i_6032_, v_k_6033_);
return v___x_6038_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5___boxed(lean_object* v_n_6039_, lean_object* v_as_6040_, lean_object* v_lo_6041_, lean_object* v_hi_6042_, lean_object* v_i_6043_, lean_object* v_k_6044_, lean_object* v_hli_6045_, lean_object* v_hik_6046_, lean_object* v_hkh_6047_, lean_object* v_hhn_6048_){
_start:
{
size_t v_lo_boxed_6049_; size_t v_hi_boxed_6050_; size_t v_i_boxed_6051_; size_t v_k_boxed_6052_; lean_object* v_res_6053_; 
v_lo_boxed_6049_ = lean_unbox_usize(v_lo_6041_);
lean_dec(v_lo_6041_);
v_hi_boxed_6050_ = lean_unbox_usize(v_hi_6042_);
lean_dec(v_hi_6042_);
v_i_boxed_6051_ = lean_unbox_usize(v_i_6043_);
lean_dec(v_i_6043_);
v_k_boxed_6052_ = lean_unbox_usize(v_k_6044_);
lean_dec(v_k_6044_);
v_res_6053_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Compiler_LCNF_Decl_elimDeadBranches_spec__5(v_n_6039_, v_as_6040_, v_lo_boxed_6049_, v_hi_boxed_6050_, v_i_boxed_6051_, v_k_boxed_6052_, v_hli_6045_, v_hik_6046_, v_hkh_6047_, v_hhn_6048_);
lean_dec(v_n_6039_);
return v_res_6053_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_6113_; lean_object* v___x_6114_; lean_object* v___x_6115_; 
v___x_6113_ = lean_unsigned_to_nat(3955956072u);
v___x_6114_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__18_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_));
v___x_6115_ = l_Lean_Name_num___override(v___x_6114_, v___x_6113_);
return v___x_6115_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_6117_; lean_object* v___x_6118_; lean_object* v___x_6119_; 
v___x_6117_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__20_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_));
v___x_6118_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_);
v___x_6119_ = l_Lean_Name_str___override(v___x_6118_, v___x_6117_);
return v___x_6119_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_6121_; lean_object* v___x_6122_; lean_object* v___x_6123_; 
v___x_6121_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_));
v___x_6122_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_);
v___x_6123_ = l_Lean_Name_str___override(v___x_6122_, v___x_6121_);
return v___x_6123_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_6124_; lean_object* v___x_6125_; lean_object* v___x_6126_; 
v___x_6124_ = lean_unsigned_to_nat(2u);
v___x_6125_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_);
v___x_6126_ = l_Lean_Name_num___override(v___x_6125_, v___x_6124_);
return v___x_6126_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_6128_; uint8_t v___x_6129_; lean_object* v___x_6130_; 
v___x_6128_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_UnreachableBranches_inferStep_spec__3___redArg___closed__2));
v___x_6129_ = 1;
v___x_6130_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_);
return l_Lean_registerTraceClass(v___x_6128_, v___x_6129_, v___x_6130_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2____boxed(lean_object* v_a_6133_){
_start:
{
lean_object* v_res_6134_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2_();
v_res_6134_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6134_, 0, _res.v0);
}
return v_res_6134_;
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
res = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_UnreachableBranches_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_368603888____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Compiler_LCNF_UnreachableBranches_functionSummariesExt = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Compiler_LCNF_UnreachableBranches_functionSummariesExt);
lean_dec_ref(res);
res = l___private_Lean_Compiler_LCNF_ElimDeadBranches_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ElimDeadBranches_3955956072____hygCtx___hyg_2____boxed(lean_box(0));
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
