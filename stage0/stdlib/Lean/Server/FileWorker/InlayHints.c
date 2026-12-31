// Lean compiler output
// Module: Lean.Server.FileWorker.InlayHints
// Imports: public import Lean.Server.GoTo public import Lean.Server.Requests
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
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Elab_PartialContextInfo_mergeIntoOuter_x3f(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadEIO___redArg();
lean_object* l_ReaderT_instMonad___redArg(lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_pure(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_bind(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Elab_Info_updateContext_x3f(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Lean_instInhabitedPersistentArrayNode_default___redArg();
size_t lean_usize_shift_right(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_left(size_t, size_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
uint64_t lean_string_hash(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_mul(size_t, size_t);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Server_documentUriFromModule_x3f(lean_object*);
lean_object* l_Lean_FileMap_utf8RangeToLspRange(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Lsp_instFromJsonInlayHintParams_fromJson(lean_object*);
lean_object* l_Lean_Json_compress(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Server_Requests_0__Lean_Server_getState_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Lean_Lsp_instToJsonInlayHint_toJson(lean_object*);
lean_object* l_Lean_FileMap_lspRangeToUtf8Range(lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* lean_int_add(lean_object*, lean_object*);
lean_object* l_Int_toNat(lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
lean_object* l_Lean_Syntax_Range_bsize(lean_object*);
lean_object* lean_int_sub(lean_object*, lean_object*);
uint8_t l_Lean_Syntax_Range_contains(lean_object*, lean_object*, uint8_t);
uint8_t l_Lean_Syntax_Range_overlaps(lean_object*, lean_object*, uint8_t, uint8_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t l_Lean_Elab_instBEqInlayHintTextEdit_beq(lean_object*, lean_object*);
extern lean_object* l_Lean_Server_requestHandlers;
lean_object* lean_st_ref_get(lean_object*);
uint8_t l_Lean_initializing();
lean_object* lean_mk_io_user_error(lean_object*);
lean_object* lean_task_pure(lean_object*);
lean_object* l_Std_Mutex_new___redArg(lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* lean_st_ref_swap(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Server_RequestM_mapTaskCostly___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Server_ServerTask_mapCheap___redArg(lean_object*, lean_object*);
lean_object* lean_io_basemutex_lock(lean_object*);
lean_object* lean_io_basemutex_unlock(lean_object*);
extern lean_object* l_Lean_Server_statefulRequestHandlers;
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_Elab_InlayHint_ofCustomInfo_x3f(lean_object*);
lean_object* l_Lean_Elab_InlayHint_resolveDeferred___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_ContextInfo_runMetaM___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Server_RequestError_ofIoError(lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* l_Lean_Server_Snapshots_Snapshot_infoTree(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
extern lean_object* l_Lean_Server_instInhabitedRequestError_default;
lean_object* l_instInhabitedEIO___aux__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instInhabitedReaderT___redArg___lam__0___boxed(lean_object*, lean_object*);
lean_object* lean_io_mono_ms_now();
lean_object* l_Lean_FileMap_utf8PosToLspPos(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Server_Snapshots_Snapshot_endPos(lean_object*);
uint32_t lean_uint32_of_nat(lean_object*);
lean_object* l_Lean_Server_RequestCancellationToken_cancellationTasks(lean_object*);
lean_object* l_Lean_AsyncList_getFinishedPrefixWithConsistentLatency___redArg(lean_object*, uint32_t, lean_object*);
uint8_t l_Lean_Server_RequestCancellationToken_wasCancelled(lean_object*);
lean_object* lean_array_mk(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_InlayHintLinkLocation_toLspLocation(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_InlayHintLinkLocation_toLspLocation___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_InlayHintLabelPart_toLspInlayHintLabelPart(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_InlayHintLabelPart_toLspInlayHintLabelPart___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_InlayHintLabel_toLspInlayHintLabel_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_InlayHintLabel_toLspInlayHintLabel_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_InlayHintLabel_toLspInlayHintLabel(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_InlayHintLabel_toLspInlayHintLabel___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Elab_InlayHintKind_toLspInlayHintKind(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Elab_InlayHintKind_toLspInlayHintKind___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_InlayHintTextEdit_toLspTextEdit(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_InlayHintInfo_toLspInlayHint_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_InlayHintInfo_toLspInlayHint_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_InlayHintInfo_toLspInlayHint(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_InlayHintInfo_toLspInlayHint___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__1(lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__2___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "Lean.Server.FileWorker.InlayHints"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__2___lam__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__2___lam__0___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__2___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = "Lean.Server.FileWorker.applyEditToHint\?"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__2___lam__0___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__2___lam__0___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__2___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "Got position "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__2___lam__0___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__2___lam__0___closed__2_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__2___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 53, .m_capacity = 53, .m_length = 52, .m_data = " that should have been invalidated by edit at range "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__2___lam__0___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__2___lam__0___closed__3_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__2___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "-"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__2___lam__0___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__2___lam__0___closed__4_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__2___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__2___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__3_spec__4(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__3(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__2_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__5(lean_object*, lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__4(lean_object*, uint8_t, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_applyEditToHint_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_applyEditToHint_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Server_FileWorker_instImpl___closed__0_00___x40_Lean_Server_FileWorker_InlayHints_3310298766____hygCtx___hyg_13__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Server_FileWorker_instImpl___closed__0_00___x40_Lean_Server_FileWorker_InlayHints_3310298766____hygCtx___hyg_13_ = (const lean_object*)&l_Lean_Server_FileWorker_instImpl___closed__0_00___x40_Lean_Server_FileWorker_InlayHints_3310298766____hygCtx___hyg_13__value;
static const lean_string_object l_Lean_Server_FileWorker_instImpl___closed__1_00___x40_Lean_Server_FileWorker_InlayHints_3310298766____hygCtx___hyg_13__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Server"};
static const lean_object* l_Lean_Server_FileWorker_instImpl___closed__1_00___x40_Lean_Server_FileWorker_InlayHints_3310298766____hygCtx___hyg_13_ = (const lean_object*)&l_Lean_Server_FileWorker_instImpl___closed__1_00___x40_Lean_Server_FileWorker_InlayHints_3310298766____hygCtx___hyg_13__value;
static const lean_string_object l_Lean_Server_FileWorker_instImpl___closed__2_00___x40_Lean_Server_FileWorker_InlayHints_3310298766____hygCtx___hyg_13__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "FileWorker"};
static const lean_object* l_Lean_Server_FileWorker_instImpl___closed__2_00___x40_Lean_Server_FileWorker_InlayHints_3310298766____hygCtx___hyg_13_ = (const lean_object*)&l_Lean_Server_FileWorker_instImpl___closed__2_00___x40_Lean_Server_FileWorker_InlayHints_3310298766____hygCtx___hyg_13__value;
static const lean_string_object l_Lean_Server_FileWorker_instImpl___closed__3_00___x40_Lean_Server_FileWorker_InlayHints_3310298766____hygCtx___hyg_13__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "InlayHintState"};
static const lean_object* l_Lean_Server_FileWorker_instImpl___closed__3_00___x40_Lean_Server_FileWorker_InlayHints_3310298766____hygCtx___hyg_13_ = (const lean_object*)&l_Lean_Server_FileWorker_instImpl___closed__3_00___x40_Lean_Server_FileWorker_InlayHints_3310298766____hygCtx___hyg_13__value;
static const lean_ctor_object l_Lean_Server_FileWorker_instImpl___closed__4_00___x40_Lean_Server_FileWorker_InlayHints_3310298766____hygCtx___hyg_13__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Server_FileWorker_instImpl___closed__0_00___x40_Lean_Server_FileWorker_InlayHints_3310298766____hygCtx___hyg_13__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Server_FileWorker_instImpl___closed__4_00___x40_Lean_Server_FileWorker_InlayHints_3310298766____hygCtx___hyg_13__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Server_FileWorker_instImpl___closed__4_00___x40_Lean_Server_FileWorker_InlayHints_3310298766____hygCtx___hyg_13__value_aux_0),((lean_object*)&l_Lean_Server_FileWorker_instImpl___closed__1_00___x40_Lean_Server_FileWorker_InlayHints_3310298766____hygCtx___hyg_13__value),LEAN_SCALAR_PTR_LITERAL(251, 1, 140, 35, 91, 244, 83, 213)}};
static const lean_ctor_object l_Lean_Server_FileWorker_instImpl___closed__4_00___x40_Lean_Server_FileWorker_InlayHints_3310298766____hygCtx___hyg_13__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Server_FileWorker_instImpl___closed__4_00___x40_Lean_Server_FileWorker_InlayHints_3310298766____hygCtx___hyg_13__value_aux_1),((lean_object*)&l_Lean_Server_FileWorker_instImpl___closed__2_00___x40_Lean_Server_FileWorker_InlayHints_3310298766____hygCtx___hyg_13__value),LEAN_SCALAR_PTR_LITERAL(232, 14, 27, 113, 182, 128, 119, 36)}};
static const lean_ctor_object l_Lean_Server_FileWorker_instImpl___closed__4_00___x40_Lean_Server_FileWorker_InlayHints_3310298766____hygCtx___hyg_13__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Server_FileWorker_instImpl___closed__4_00___x40_Lean_Server_FileWorker_InlayHints_3310298766____hygCtx___hyg_13__value_aux_2),((lean_object*)&l_Lean_Server_FileWorker_instImpl___closed__3_00___x40_Lean_Server_FileWorker_InlayHints_3310298766____hygCtx___hyg_13__value),LEAN_SCALAR_PTR_LITERAL(105, 230, 109, 194, 171, 115, 34, 220)}};
static const lean_object* l_Lean_Server_FileWorker_instImpl___closed__4_00___x40_Lean_Server_FileWorker_InlayHints_3310298766____hygCtx___hyg_13_ = (const lean_object*)&l_Lean_Server_FileWorker_instImpl___closed__4_00___x40_Lean_Server_FileWorker_InlayHints_3310298766____hygCtx___hyg_13__value;
LEAN_EXPORT const lean_object* l_Lean_Server_FileWorker_instImpl_00___x40_Lean_Server_FileWorker_InlayHints_3310298766____hygCtx___hyg_13_ = (const lean_object*)&l_Lean_Server_FileWorker_instImpl___closed__4_00___x40_Lean_Server_FileWorker_InlayHints_3310298766____hygCtx___hyg_13__value;
LEAN_EXPORT const lean_object* l_Lean_Server_FileWorker_instTypeNameInlayHintState = (const lean_object*)&l_Lean_Server_FileWorker_instImpl___closed__4_00___x40_Lean_Server_FileWorker_InlayHints_3310298766____hygCtx___hyg_13__value;
static const lean_array_object l_Lean_Server_FileWorker_instInhabitedInlayHintState_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Server_FileWorker_instInhabitedInlayHintState_default___closed__0 = (const lean_object*)&l_Lean_Server_FileWorker_instInhabitedInlayHintState_default___closed__0_value;
static const lean_ctor_object l_Lean_Server_FileWorker_instInhabitedInlayHintState_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 8, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Server_FileWorker_instInhabitedInlayHintState_default___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Server_FileWorker_instInhabitedInlayHintState_default___closed__1 = (const lean_object*)&l_Lean_Server_FileWorker_instInhabitedInlayHintState_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_Server_FileWorker_instInhabitedInlayHintState_default = (const lean_object*)&l_Lean_Server_FileWorker_instInhabitedInlayHintState_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_Server_FileWorker_instInhabitedInlayHintState = (const lean_object*)&l_Lean_Server_FileWorker_instInhabitedInlayHintState_default___closed__1_value;
static const lean_array_object l_Lean_Server_FileWorker_InlayHintState_init___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Server_FileWorker_InlayHintState_init___closed__0 = (const lean_object*)&l_Lean_Server_FileWorker_InlayHintState_init___closed__0_value;
static const lean_ctor_object l_Lean_Server_FileWorker_InlayHintState_init___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 8, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Server_FileWorker_InlayHintState_init___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Server_FileWorker_InlayHintState_init___closed__1 = (const lean_object*)&l_Lean_Server_FileWorker_InlayHintState_init___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_Server_FileWorker_InlayHintState_init = (const lean_object*)&l_Lean_Server_FileWorker_InlayHintState_init___closed__1_value;
static lean_once_cell_t l_panic___at___00Lean_Server_FileWorker_handleInlayHints_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Lean_Server_FileWorker_handleInlayHints_spec__0___closed__0;
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Server_FileWorker_handleInlayHints_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Server_FileWorker_handleInlayHints_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_FileWorker_handleInlayHints_spec__5(lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_FileWorker_handleInlayHints_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_FileWorker_handleInlayHints_spec__4(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_FileWorker_handleInlayHints_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_handleInlayHints_spec__3___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_handleInlayHints_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Server_FileWorker_handleInlayHints_spec__2___redArg___lam__1(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Server_FileWorker_handleInlayHints_spec__2___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Server_FileWorker_handleInlayHints_spec__2___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Server_FileWorker_handleInlayHints_spec__2___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1_spec__1___closed__0;
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "unexpected context-free info tree node"};
static const lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1___closed__2 = (const lean_object*)&l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1___closed__2_value;
static const lean_string_object l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 65, .m_capacity = 65, .m_length = 64, .m_data = "_private.Lean.Elab.InfoTree.Util.0.Lean.Elab.InfoTree.visitM'.go"};
static const lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1___closed__1_value;
static const lean_string_object l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Lean.Elab.InfoTree.Util"};
static const lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1___closed__0_value;
static lean_once_cell_t l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1___closed__3;
static lean_once_cell_t l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1_spec__2_spec__3___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1_spec__2_spec__3___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1_spec__2_spec__3_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1_spec__2_spec__3_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1_spec__2_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1_spec__2_spec__3_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1_spec__2_spec__3_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_WellFounded_opaqueFix_u2083___at___00Lean_Server_FileWorker_handleInlayHints_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_WellFounded_opaqueFix_u2083___at___00Lean_Server_FileWorker_handleInlayHints_spec__2___redArg___lam__0___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Server_FileWorker_handleInlayHints_spec__2___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Server_FileWorker_handleInlayHints_spec__2___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Server_FileWorker_handleInlayHints_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Server_FileWorker_handleInlayHints_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Server_FileWorker_handleInlayHints___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = "Lean.Server.FileWorker.handleInlayHints"};
static const lean_object* l_Lean_Server_FileWorker_handleInlayHints___closed__0 = (const lean_object*)&l_Lean_Server_FileWorker_handleInlayHints___closed__0_value;
static const lean_string_object l_Lean_Server_FileWorker_handleInlayHints___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 399, .m_capacity = 399, .m_length = 398, .m_data = "assertion violation: finishedSnaps >= oldFinishedSnaps\n  -- VS Code emits inlay hint requests *every time the user scrolls*. This is reasonably expensive,\n  -- so in addition to re-using old inlay hints from parts of the file that haven't been processed\n  -- yet, we also re-use old inlay hints from parts of the file that have been processed already\n  -- with the current state of the document.\n  "};
static const lean_object* l_Lean_Server_FileWorker_handleInlayHints___closed__1 = (const lean_object*)&l_Lean_Server_FileWorker_handleInlayHints___closed__1_value;
static lean_once_cell_t l_Lean_Server_FileWorker_handleInlayHints___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_FileWorker_handleInlayHints___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_Server_FileWorker_handleInlayHints(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_handleInlayHints___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Server_FileWorker_handleInlayHints_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Server_FileWorker_handleInlayHints_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_handleInlayHints_spec__3(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_handleInlayHints_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_handleInlayHintsDidChange_updateOldInlayHints_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Server_FileWorker_InlayHintState_init___closed__0_value)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_handleInlayHintsDidChange_updateOldInlayHints_spec__0___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_handleInlayHintsDidChange_updateOldInlayHints_spec__0___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_handleInlayHintsDidChange_updateOldInlayHints_spec__0___redArg(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_handleInlayHintsDidChange_updateOldInlayHints_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_handleInlayHintsDidChange_updateOldInlayHints_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_handleInlayHintsDidChange_updateOldInlayHints_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_handleInlayHintsDidChange_updateOldInlayHints___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Server_FileWorker_InlayHintState_init___closed__0_value)}};
static const lean_object* l___private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_handleInlayHintsDidChange_updateOldInlayHints___closed__0 = (const lean_object*)&l___private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_handleInlayHintsDidChange_updateOldInlayHints___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_handleInlayHintsDidChange_updateOldInlayHints(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_handleInlayHintsDidChange_updateOldInlayHints___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_handleInlayHintsDidChange_updateOldInlayHints_spec__0(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_handleInlayHintsDidChange_updateOldInlayHints_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_handleInlayHintsDidChange_determineLastEditTimestamp_x3f_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_handleInlayHintsDidChange_determineLastEditTimestamp_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_contains___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_handleInlayHintsDidChange_determineLastEditTimestamp_x3f_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_contains___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_handleInlayHintsDidChange_determineLastEditTimestamp_x3f_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_handleInlayHintsDidChange_determineLastEditTimestamp_x3f_spec__1(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_handleInlayHintsDidChange_determineLastEditTimestamp_x3f_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_handleInlayHintsDidChange_determineLastEditTimestamp_x3f_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_handleInlayHintsDidChange_determineLastEditTimestamp_x3f_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_handleInlayHintsDidChange_determineLastEditTimestamp_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_handleInlayHintsDidChange_determineLastEditTimestamp_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_FileWorker_handleInlayHintsDidChange(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_handleInlayHintsDidChange___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___lam__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___lam__3___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__8_spec__11_spec__12_spec__13___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__8_spec__11_spec__12___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__8_spec__11___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__8_spec__11___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__8_spec__11___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__8_spec__11_spec__13___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__8_spec__11_spec__13___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__8_spec__11___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__8___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Mutex_atomically___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__7___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__7___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Mutex_atomically___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__7___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___lam__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___lam__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___lam__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___lam__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___lam__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___lam__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___lam__4___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Server_parseRequestParams___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "Cannot parse request params: "};
static const lean_object* l_Lean_Server_parseRequestParams___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__4___closed__0 = (const lean_object*)&l_Lean_Server_parseRequestParams___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__4___closed__0_value;
static const lean_string_object l_Lean_Server_parseRequestParams___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__4___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "\n"};
static const lean_object* l_Lean_Server_parseRequestParams___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__4___closed__1 = (const lean_object*)&l_Lean_Server_parseRequestParams___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__4___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Server_parseRequestParams___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__4(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_parseRequestParams___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__4___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___lam__0___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__6_spec__8(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__6_spec__8___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__6(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_parseRequestParams___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__5___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_parseRequestParams___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__5___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___lam__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___closed__0 = (const lean_object*)&l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___closed__0_value;
static const lean_string_object l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "Failed to register stateful LSP request handler for '"};
static const lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___closed__1 = (const lean_object*)&l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___closed__1_value;
static const lean_string_object l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "': only possible during initialization"};
static const lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___closed__2 = (const lean_object*)&l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___closed__2_value;
static const lean_closure_object l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___lam__3___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___closed__3 = (const lean_object*)&l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___closed__3_value;
static const lean_closure_object l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___lam__4___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___closed__4 = (const lean_object*)&l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___closed__4_value;
static lean_once_cell_t l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___closed__5;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__2_spec__3___redArg(lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__2___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "': already registered"};
static const lean_object* l___private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__0 = (const lean_object*)&l___private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn___closed__0_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "textDocument/inlayHint"};
static const lean_object* l___private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn___closed__0_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn___closed__0_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn___closed__1_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "workspace/inlayHint/refresh"};
static const lean_object* l___private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn___closed__1_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn___closed__1_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn___closed__2_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Server_FileWorker_handleInlayHints___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn___closed__2_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn___closed__2_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn___closed__3_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Server_FileWorker_handleInlayHintsDidChange___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn___closed__3_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn___closed__3_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Mutex_atomically___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_parseRequestParams___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_parseRequestParams___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__8(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__8_spec__11(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__8_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__8_spec__11_spec__12(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__8_spec__11_spec__13(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__8_spec__11_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__8_spec__11_spec__12_spec__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_InlayHintLinkLocation_toLspLocation(lean_object* v_text_1_, lean_object* v_l_2_){
_start:
{
lean_object* v_module_4_; lean_object* v_range_5_; lean_object* v___x_7_; uint8_t v_isShared_8_; uint8_t v_isSharedCheck_27_; 
v_module_4_ = lean_ctor_get(v_l_2_, 0);
v_range_5_ = lean_ctor_get(v_l_2_, 1);
v_isSharedCheck_27_ = !lean_is_exclusive(v_l_2_);
if (v_isSharedCheck_27_ == 0)
{
v___x_7_ = v_l_2_;
v_isShared_8_ = v_isSharedCheck_27_;
goto v_resetjp_6_;
}
else
{
lean_inc(v_range_5_);
lean_inc(v_module_4_);
lean_dec(v_l_2_);
v___x_7_ = lean_box(0);
v_isShared_8_ = v_isSharedCheck_27_;
goto v_resetjp_6_;
}
v_resetjp_6_:
{
lean_object* v___y_9_; uint8_t v___y_10_; 
{
struct lean_results_1 _res = l_Lean_Server_documentUriFromModule_x3f(v_module_4_);
v___y_9_ = _res.v0;
v___y_10_ = _res.v1;
}
if (v___y_10_ == 0)
{
if (lean_obj_tag(v___y_9_) == 1)
{
lean_object* v_val_11_; lean_object* v___x_13_; uint8_t v_isShared_14_; uint8_t v_isSharedCheck_23_; 
v_val_11_ = lean_ctor_get(v___y_9_, 0);
v_isSharedCheck_23_ = !lean_is_exclusive(v___y_9_);
if (v_isSharedCheck_23_ == 0)
{
v___x_13_ = v___y_9_;
v_isShared_14_ = v_isSharedCheck_23_;
goto v_resetjp_12_;
}
else
{
lean_inc(v_val_11_);
lean_dec(v___y_9_);
v___x_13_ = lean_box(0);
v_isShared_14_ = v_isSharedCheck_23_;
goto v_resetjp_12_;
}
v_resetjp_12_:
{
lean_object* v___x_15_; lean_object* v___x_17_; 
v___x_15_ = l_Lean_FileMap_utf8RangeToLspRange(v_text_1_, v_range_5_);
if (v_isShared_8_ == 0)
{
lean_ctor_set(v___x_7_, 1, v___x_15_);
lean_ctor_set(v___x_7_, 0, v_val_11_);
v___x_17_ = v___x_7_;
goto v_reusejp_16_;
}
else
{
lean_object* v_reuseFailAlloc_22_; 
v_reuseFailAlloc_22_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_22_, 0, v_val_11_);
lean_ctor_set(v_reuseFailAlloc_22_, 1, v___x_15_);
v___x_17_ = v_reuseFailAlloc_22_;
goto v_reusejp_16_;
}
v_reusejp_16_:
{
lean_object* v___x_19_; 
if (v_isShared_14_ == 0)
{
lean_ctor_set(v___x_13_, 0, v___x_17_);
v___x_19_ = v___x_13_;
goto v_reusejp_18_;
}
else
{
lean_object* v_reuseFailAlloc_21_; 
v_reuseFailAlloc_21_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_21_, 0, v___x_17_);
v___x_19_ = v_reuseFailAlloc_21_;
goto v_reusejp_18_;
}
v_reusejp_18_:
{
uint8_t v_tag_20_; 
v_tag_20_ = 0;
struct lean_results_1 _res = {v___x_19_, v_tag_20_};
return _res;
}
}
}
}
else
{
lean_object* v___x_24_; uint8_t v_tag_25_; 
lean_dec(v___y_9_);
lean_del_object(v___x_7_);
lean_dec_ref(v_range_5_);
lean_dec_ref(v_text_1_);
v___x_24_ = lean_box(0);
v_tag_25_ = 0;
struct lean_results_1 _res = {v___x_24_, v_tag_25_};
return _res;
}
}
else
{
uint8_t v_tag_26_; 
lean_del_object(v___x_7_);
lean_dec_ref(v_range_5_);
lean_dec_ref(v_text_1_);
v_tag_26_ = 1;
struct lean_results_1 _res = {v___y_9_, v_tag_26_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_InlayHintLinkLocation_toLspLocation___boxed(lean_object* v_text_28_, lean_object* v_l_29_, lean_object* v_a_30_){
_start:
{
lean_object* v_res_31_; 
{
struct lean_results_1 _res = l_Lean_Elab_InlayHintLinkLocation_toLspLocation(v_text_28_, v_l_29_);
v_res_31_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_31_, 0, _res.v0);
}
return v_res_31_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_InlayHintLabelPart_toLspInlayHintLabelPart(lean_object* v_text_32_, lean_object* v_p_33_){
_start:
{
lean_object* v_value_35_; lean_object* v_tooltip_x3f_36_; lean_object* v_location_x3f_37_; lean_object* v___y_39_; lean_object* v___y_40_; lean_object* v_a_45_; 
v_value_35_ = lean_ctor_get(v_p_33_, 0);
lean_inc_ref(v_value_35_);
v_tooltip_x3f_36_ = lean_ctor_get(v_p_33_, 1);
lean_inc(v_tooltip_x3f_36_);
v_location_x3f_37_ = lean_ctor_get(v_p_33_, 2);
lean_inc(v_location_x3f_37_);
lean_dec_ref(v_p_33_);
if (!lean_is_scalar(v_location_x3f_37_))
{
lean_object* v_val_59_; lean_object* v___y_60_; uint8_t v___y_61_; 
v_val_59_ = lean_ctor_get(v_location_x3f_37_, 0);
lean_inc(v_val_59_);
lean_dec_ref_known(v_location_x3f_37_, 1);
{
struct lean_results_1 _res = l_Lean_Elab_InlayHintLinkLocation_toLspLocation(v_text_32_, v_val_59_);
v___y_60_ = _res.v0;
v___y_61_ = _res.v1;
}
if (v___y_61_ == 0)
{
v_a_45_ = v___y_60_;
goto v___jp_44_;
}
else
{
uint8_t v_tag_62_; 
lean_dec(v_tooltip_x3f_36_);
lean_dec_ref(v_value_35_);
v_tag_62_ = 1;
struct lean_results_1 _res = {v___y_60_, v_tag_62_};
return _res;
}
}
else
{
lean_object* v___x_58_; 
lean_dec_ref(v_text_32_);
v___x_58_ = lean_box(0);
v_a_45_ = v___x_58_;
goto v___jp_44_;
}
v___jp_38_:
{
lean_object* v___x_41_; lean_object* v___x_42_; uint8_t v_tag_43_; 
v___x_41_ = lean_box(0);
v___x_42_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_42_, 0, v_value_35_);
lean_ctor_set(v___x_42_, 1, v___y_40_);
lean_ctor_set(v___x_42_, 2, v___y_39_);
lean_ctor_set(v___x_42_, 3, v___x_41_);
v_tag_43_ = 0;
struct lean_results_1 _res = {v___x_42_, v_tag_43_};
return _res;
}
v___jp_44_:
{
if (!lean_is_scalar(v_tooltip_x3f_36_))
{
lean_object* v_val_47_; lean_object* v___x_49_; uint8_t v_isShared_50_; uint8_t v_isSharedCheck_57_; 
v_val_47_ = lean_ctor_get(v_tooltip_x3f_36_, 0);
v_isSharedCheck_57_ = !lean_is_exclusive(v_tooltip_x3f_36_);
if (v_isSharedCheck_57_ == 0)
{
v___x_49_ = v_tooltip_x3f_36_;
v_isShared_50_ = v_isSharedCheck_57_;
goto v_resetjp_48_;
}
else
{
lean_inc(v_val_47_);
lean_dec(v_tooltip_x3f_36_);
v___x_49_ = lean_box(0);
v_isShared_50_ = v_isSharedCheck_57_;
goto v_resetjp_48_;
}
v_resetjp_48_:
{
uint8_t v___x_51_; lean_object* v___x_52_; lean_object* v___x_53_; lean_object* v___x_55_; 
v___x_51_ = 1;
v___x_52_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_52_, 0, v_val_47_);
lean_ctor_set_uint8(v___x_52_, sizeof(void*)*1, v___x_51_);
v___x_53_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_53_, 0, v___x_52_);
if (v_isShared_50_ == 0)
{
lean_ctor_set(v___x_49_, 0, v___x_53_);
v___x_55_ = v___x_49_;
goto v_reusejp_54_;
}
else
{
lean_object* v_reuseFailAlloc_56_; 
v_reuseFailAlloc_56_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_56_, 0, v___x_53_);
v___x_55_ = v_reuseFailAlloc_56_;
goto v_reusejp_54_;
}
v_reusejp_54_:
{
v___y_39_ = v_a_45_;
v___y_40_ = v___x_55_;
goto v___jp_38_;
}
}
}
else
{
lean_object* v___x_46_; 
v___x_46_ = lean_box(0);
v___y_39_ = v_a_45_;
v___y_40_ = v___x_46_;
goto v___jp_38_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_InlayHintLabelPart_toLspInlayHintLabelPart___boxed(lean_object* v_text_63_, lean_object* v_p_64_, lean_object* v_a_65_){
_start:
{
lean_object* v_res_66_; 
{
struct lean_results_1 _res = l_Lean_Elab_InlayHintLabelPart_toLspInlayHintLabelPart(v_text_63_, v_p_64_);
v_res_66_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_66_, 0, _res.v0);
}
return v_res_66_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_InlayHintLabel_toLspInlayHintLabel_spec__0(lean_object* v_text_67_, size_t v_sz_68_, size_t v_i_69_, lean_object* v_bs_70_){
_start:
{
uint8_t v___x_72_; 
v___x_72_ = lean_usize_dec_lt(v_i_69_, v_sz_68_);
if (v___x_72_ == 0)
{
uint8_t v_tag_73_; 
lean_dec_ref(v_text_67_);
v_tag_73_ = 0;
struct lean_results_1 _res = {v_bs_70_, v_tag_73_};
return _res;
}
else
{
lean_object* v_v_74_; lean_object* v___x_75_; lean_object* v_bs_x27_76_; lean_object* v___y_77_; uint8_t v___y_78_; 
v_v_74_ = lean_array_uget(v_bs_70_, v_i_69_);
v___x_75_ = lean_unsigned_to_nat(0u);
v_bs_x27_76_ = lean_array_uset(v_bs_70_, v_i_69_, v___x_75_);
lean_inc_ref(v_text_67_);
{
struct lean_results_1 _res = l_Lean_Elab_InlayHintLabelPart_toLspInlayHintLabelPart(v_text_67_, v_v_74_);
v___y_77_ = _res.v0;
v___y_78_ = _res.v1;
}
if (v___y_78_ == 0)
{
size_t v___x_79_; size_t v___x_80_; lean_object* v___x_81_; 
v___x_79_ = ((size_t)1ULL);
v___x_80_ = lean_usize_add(v_i_69_, v___x_79_);
v___x_81_ = lean_array_uset(v_bs_x27_76_, v_i_69_, v___y_77_);
v_i_69_ = v___x_80_;
v_bs_70_ = v___x_81_;
goto _start;
}
else
{
uint8_t v_tag_84_; 
lean_dec_ref(v_bs_x27_76_);
lean_dec_ref(v_text_67_);
v_tag_84_ = 1;
struct lean_results_1 _res = {v___y_77_, v_tag_84_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_InlayHintLabel_toLspInlayHintLabel_spec__0___boxed(lean_object* v_text_85_, lean_object* v_sz_86_, lean_object* v_i_87_, lean_object* v_bs_88_, lean_object* v___y_89_){
_start:
{
size_t v_sz_boxed_90_; size_t v_i_boxed_91_; lean_object* v_res_92_; 
v_sz_boxed_90_ = lean_unbox_usize(v_sz_86_);
lean_dec(v_sz_86_);
v_i_boxed_91_ = lean_unbox_usize(v_i_87_);
lean_dec(v_i_87_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_InlayHintLabel_toLspInlayHintLabel_spec__0(v_text_85_, v_sz_boxed_90_, v_i_boxed_91_, v_bs_88_);
v_res_92_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_92_, 0, _res.v0);
}
return v_res_92_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_InlayHintLabel_toLspInlayHintLabel(lean_object* v_text_93_, lean_object* v_x_94_){
_start:
{
if (lean_ptr_tag(v_x_94_) == 0)
{
lean_object* v_n_96_; lean_object* v___x_98_; uint8_t v_isShared_99_; uint8_t v_isSharedCheck_104_; 
lean_dec_ref(v_text_93_);
v_n_96_ = lean_ctor_get(v_x_94_, 0);
v_isSharedCheck_104_ = !lean_is_exclusive(v_x_94_);
if (v_isSharedCheck_104_ == 0)
{
v___x_98_ = v_x_94_;
v_isShared_99_ = v_isSharedCheck_104_;
goto v_resetjp_97_;
}
else
{
lean_inc(v_n_96_);
lean_dec(v_x_94_);
v___x_98_ = lean_box(0);
v_isShared_99_ = v_isSharedCheck_104_;
goto v_resetjp_97_;
}
v_resetjp_97_:
{
lean_object* v___x_101_; 
if (v_isShared_99_ == 0)
{
v___x_101_ = v___x_98_;
goto v_reusejp_100_;
}
else
{
lean_object* v_reuseFailAlloc_103_; 
v_reuseFailAlloc_103_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_103_, 0, v_n_96_);
v___x_101_ = v_reuseFailAlloc_103_;
goto v_reusejp_100_;
}
v_reusejp_100_:
{
uint8_t v_tag_102_; 
v_tag_102_ = 0;
struct lean_results_1 _res = {v___x_101_, v_tag_102_};
return _res;
}
}
}
else
{
lean_object* v_p_105_; lean_object* v___x_107_; uint8_t v_isShared_108_; uint8_t v_isSharedCheck_118_; 
v_p_105_ = lean_ctor_get(v_x_94_, 0);
v_isSharedCheck_118_ = !lean_is_exclusive(v_x_94_);
if (v_isSharedCheck_118_ == 0)
{
v___x_107_ = v_x_94_;
v_isShared_108_ = v_isSharedCheck_118_;
goto v_resetjp_106_;
}
else
{
lean_inc(v_p_105_);
lean_dec(v_x_94_);
v___x_107_ = lean_box(0);
v_isShared_108_ = v_isSharedCheck_118_;
goto v_resetjp_106_;
}
v_resetjp_106_:
{
size_t v_sz_109_; size_t v___x_110_; lean_object* v___y_111_; uint8_t v___y_112_; 
v_sz_109_ = lean_array_size(v_p_105_);
v___x_110_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_InlayHintLabel_toLspInlayHintLabel_spec__0(v_text_93_, v_sz_109_, v___x_110_, v_p_105_);
v___y_111_ = _res.v0;
v___y_112_ = _res.v1;
}
if (v___y_112_ == 0)
{
lean_object* v___x_114_; 
if (v_isShared_108_ == 0)
{
lean_ctor_set(v___x_107_, 0, v___y_111_);
v___x_114_ = v___x_107_;
goto v_reusejp_113_;
}
else
{
lean_object* v_reuseFailAlloc_116_; 
v_reuseFailAlloc_116_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_116_, 0, v___y_111_);
v___x_114_ = v_reuseFailAlloc_116_;
goto v_reusejp_113_;
}
v_reusejp_113_:
{
uint8_t v_tag_115_; 
v_tag_115_ = 0;
struct lean_results_1 _res = {v___x_114_, v_tag_115_};
return _res;
}
}
else
{
uint8_t v_tag_117_; 
lean_del_object(v___x_107_);
v_tag_117_ = 1;
struct lean_results_1 _res = {v___y_111_, v_tag_117_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_InlayHintLabel_toLspInlayHintLabel___boxed(lean_object* v_text_119_, lean_object* v_x_120_, lean_object* v_a_121_){
_start:
{
lean_object* v_res_122_; 
{
struct lean_results_1 _res = l_Lean_Elab_InlayHintLabel_toLspInlayHintLabel(v_text_119_, v_x_120_);
v_res_122_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_122_, 0, _res.v0);
}
return v_res_122_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_InlayHintKind_toLspInlayHintKind(uint8_t v_x_123_){
_start:
{
if (v_x_123_ == 0)
{
uint8_t v___x_124_; 
v___x_124_ = 0;
return v___x_124_;
}
else
{
uint8_t v___x_125_; 
v___x_125_ = 1;
return v___x_125_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_InlayHintKind_toLspInlayHintKind___boxed(lean_object* v_x_126_){
_start:
{
uint8_t v_x_18__boxed_127_; uint8_t v_res_128_; lean_object* v_r_129_; 
v_x_18__boxed_127_ = lean_unbox(v_x_126_);
v_res_128_ = l_Lean_Elab_InlayHintKind_toLspInlayHintKind(v_x_18__boxed_127_);
v_r_129_ = lean_box(v_res_128_);
return v_r_129_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_InlayHintTextEdit_toLspTextEdit(lean_object* v_text_130_, lean_object* v_e_131_){
_start:
{
lean_object* v_range_132_; lean_object* v_newText_133_; lean_object* v___x_134_; lean_object* v___x_135_; lean_object* v___x_136_; 
v_range_132_ = lean_ctor_get(v_e_131_, 0);
lean_inc_ref(v_range_132_);
v_newText_133_ = lean_ctor_get(v_e_131_, 1);
lean_inc_ref(v_newText_133_);
lean_dec_ref(v_e_131_);
v___x_134_ = l_Lean_FileMap_utf8RangeToLspRange(v_text_130_, v_range_132_);
v___x_135_ = lean_box(0);
v___x_136_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_136_, 0, v___x_134_);
lean_ctor_set(v___x_136_, 1, v_newText_133_);
lean_ctor_set(v___x_136_, 2, v___x_135_);
lean_ctor_set(v___x_136_, 3, v___x_135_);
return v___x_136_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_InlayHintInfo_toLspInlayHint_spec__0(lean_object* v_text_137_, size_t v_sz_138_, size_t v_i_139_, lean_object* v_bs_140_){
_start:
{
uint8_t v___x_141_; 
v___x_141_ = lean_usize_dec_lt(v_i_139_, v_sz_138_);
if (v___x_141_ == 0)
{
lean_dec_ref(v_text_137_);
return v_bs_140_;
}
else
{
lean_object* v_v_142_; lean_object* v___x_143_; lean_object* v_bs_x27_144_; lean_object* v___x_145_; size_t v___x_146_; size_t v___x_147_; lean_object* v___x_148_; 
v_v_142_ = lean_array_uget(v_bs_140_, v_i_139_);
v___x_143_ = lean_unsigned_to_nat(0u);
v_bs_x27_144_ = lean_array_uset(v_bs_140_, v_i_139_, v___x_143_);
lean_inc_ref(v_text_137_);
v___x_145_ = l_Lean_Elab_InlayHintTextEdit_toLspTextEdit(v_text_137_, v_v_142_);
v___x_146_ = ((size_t)1ULL);
v___x_147_ = lean_usize_add(v_i_139_, v___x_146_);
v___x_148_ = lean_array_uset(v_bs_x27_144_, v_i_139_, v___x_145_);
v_i_139_ = v___x_147_;
v_bs_140_ = v___x_148_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_InlayHintInfo_toLspInlayHint_spec__0___boxed(lean_object* v_text_150_, lean_object* v_sz_151_, lean_object* v_i_152_, lean_object* v_bs_153_){
_start:
{
size_t v_sz_boxed_154_; size_t v_i_boxed_155_; lean_object* v_res_156_; 
v_sz_boxed_154_ = lean_unbox_usize(v_sz_151_);
lean_dec(v_sz_151_);
v_i_boxed_155_ = lean_unbox_usize(v_i_152_);
lean_dec(v_i_152_);
v_res_156_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_InlayHintInfo_toLspInlayHint_spec__0(v_text_150_, v_sz_boxed_154_, v_i_boxed_155_, v_bs_153_);
return v_res_156_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_InlayHintInfo_toLspInlayHint(lean_object* v_text_157_, lean_object* v_i_158_){
_start:
{
lean_object* v_position_160_; lean_object* v_label_161_; lean_object* v_kind_x3f_162_; lean_object* v_textEdits_163_; lean_object* v_tooltip_x3f_164_; uint8_t v_paddingLeft_165_; uint8_t v_paddingRight_166_; lean_object* v___y_167_; uint8_t v___y_168_; 
v_position_160_ = lean_ctor_get(v_i_158_, 0);
lean_inc(v_position_160_);
v_label_161_ = lean_ctor_get(v_i_158_, 1);
lean_inc_ref(v_label_161_);
v_kind_x3f_162_ = lean_ctor_get(v_i_158_, 2);
lean_inc(v_kind_x3f_162_);
v_textEdits_163_ = lean_ctor_get(v_i_158_, 3);
lean_inc_ref(v_textEdits_163_);
v_tooltip_x3f_164_ = lean_ctor_get(v_i_158_, 4);
lean_inc(v_tooltip_x3f_164_);
v_paddingLeft_165_ = lean_ctor_get_uint8(v_i_158_, sizeof(void*)*5);
v_paddingRight_166_ = lean_ctor_get_uint8(v_i_158_, sizeof(void*)*5 + 1);
lean_dec_ref(v_i_158_);
lean_inc_ref(v_text_157_);
{
struct lean_results_1 _res = l_Lean_Elab_InlayHintLabel_toLspInlayHintLabel(v_text_157_, v_label_161_);
v___y_167_ = _res.v0;
v___y_168_ = _res.v1;
}
if (v___y_168_ == 0)
{
lean_object* v___x_169_; lean_object* v___y_171_; lean_object* v___y_172_; lean_object* v___y_173_; lean_object* v___y_182_; 
lean_inc_ref(v_text_157_);
v___x_169_ = l_Lean_FileMap_utf8PosToLspPos(v_text_157_, v_position_160_);
lean_dec(v_position_160_);
if (!lean_is_scalar(v_kind_x3f_162_))
{
lean_object* v_val_200_; lean_object* v___x_202_; uint8_t v_isShared_203_; uint8_t v_isSharedCheck_210_; 
v_val_200_ = lean_ctor_get(v_kind_x3f_162_, 0);
v_isSharedCheck_210_ = !lean_is_exclusive(v_kind_x3f_162_);
if (v_isSharedCheck_210_ == 0)
{
v___x_202_ = v_kind_x3f_162_;
v_isShared_203_ = v_isSharedCheck_210_;
goto v_resetjp_201_;
}
else
{
lean_inc(v_val_200_);
lean_dec(v_kind_x3f_162_);
v___x_202_ = lean_box(0);
v_isShared_203_ = v_isSharedCheck_210_;
goto v_resetjp_201_;
}
v_resetjp_201_:
{
uint8_t v___x_204_; uint8_t v___x_205_; lean_object* v___x_206_; lean_object* v___x_208_; 
v___x_204_ = lean_unbox(v_val_200_);
lean_dec(v_val_200_);
v___x_205_ = l_Lean_Elab_InlayHintKind_toLspInlayHintKind(v___x_204_);
v___x_206_ = lean_box(v___x_205_);
if (v_isShared_203_ == 0)
{
lean_ctor_set(v___x_202_, 0, v___x_206_);
v___x_208_ = v___x_202_;
goto v_reusejp_207_;
}
else
{
lean_object* v_reuseFailAlloc_209_; 
v_reuseFailAlloc_209_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_209_, 0, v___x_206_);
v___x_208_ = v_reuseFailAlloc_209_;
goto v_reusejp_207_;
}
v_reusejp_207_:
{
v___y_182_ = v___x_208_;
goto v___jp_181_;
}
}
}
else
{
lean_object* v___x_199_; 
v___x_199_ = lean_box(0);
v___y_182_ = v___x_199_;
goto v___jp_181_;
}
v___jp_170_:
{
lean_object* v___x_174_; lean_object* v___x_175_; lean_object* v___x_176_; lean_object* v___x_177_; lean_object* v___x_178_; lean_object* v___x_179_; uint8_t v_tag_180_; 
v___x_174_ = lean_box(v_paddingLeft_165_);
v___x_175_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_175_, 0, v___x_174_);
v___x_176_ = lean_box(v_paddingRight_166_);
v___x_177_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_177_, 0, v___x_176_);
v___x_178_ = lean_box(0);
v___x_179_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_179_, 0, v___x_169_);
lean_ctor_set(v___x_179_, 1, v___y_167_);
lean_ctor_set(v___x_179_, 2, v___y_172_);
lean_ctor_set(v___x_179_, 3, v___y_171_);
lean_ctor_set(v___x_179_, 4, v___y_173_);
lean_ctor_set(v___x_179_, 5, v___x_175_);
lean_ctor_set(v___x_179_, 6, v___x_177_);
lean_ctor_set(v___x_179_, 7, v___x_178_);
v_tag_180_ = 0;
struct lean_results_1 _res = {v___x_179_, v_tag_180_};
return _res;
}
v___jp_181_:
{
size_t v_sz_183_; size_t v___x_184_; lean_object* v___x_185_; lean_object* v___x_186_; 
v_sz_183_ = lean_array_size(v_textEdits_163_);
v___x_184_ = ((size_t)0ULL);
v___x_185_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_InlayHintInfo_toLspInlayHint_spec__0(v_text_157_, v_sz_183_, v___x_184_, v_textEdits_163_);
v___x_186_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_186_, 0, v___x_185_);
if (!lean_is_scalar(v_tooltip_x3f_164_))
{
lean_object* v_val_188_; lean_object* v___x_190_; uint8_t v_isShared_191_; uint8_t v_isSharedCheck_198_; 
v_val_188_ = lean_ctor_get(v_tooltip_x3f_164_, 0);
v_isSharedCheck_198_ = !lean_is_exclusive(v_tooltip_x3f_164_);
if (v_isSharedCheck_198_ == 0)
{
v___x_190_ = v_tooltip_x3f_164_;
v_isShared_191_ = v_isSharedCheck_198_;
goto v_resetjp_189_;
}
else
{
lean_inc(v_val_188_);
lean_dec(v_tooltip_x3f_164_);
v___x_190_ = lean_box(0);
v_isShared_191_ = v_isSharedCheck_198_;
goto v_resetjp_189_;
}
v_resetjp_189_:
{
uint8_t v___x_192_; lean_object* v___x_193_; lean_object* v___x_194_; lean_object* v___x_196_; 
v___x_192_ = 1;
v___x_193_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_193_, 0, v_val_188_);
lean_ctor_set_uint8(v___x_193_, sizeof(void*)*1, v___x_192_);
v___x_194_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_194_, 0, v___x_193_);
if (v_isShared_191_ == 0)
{
lean_ctor_set(v___x_190_, 0, v___x_194_);
v___x_196_ = v___x_190_;
goto v_reusejp_195_;
}
else
{
lean_object* v_reuseFailAlloc_197_; 
v_reuseFailAlloc_197_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_197_, 0, v___x_194_);
v___x_196_ = v_reuseFailAlloc_197_;
goto v_reusejp_195_;
}
v_reusejp_195_:
{
v___y_171_ = v___x_186_;
v___y_172_ = v___y_182_;
v___y_173_ = v___x_196_;
goto v___jp_170_;
}
}
}
else
{
lean_object* v___x_187_; 
v___x_187_ = lean_box(0);
v___y_171_ = v___x_186_;
v___y_172_ = v___y_182_;
v___y_173_ = v___x_187_;
goto v___jp_170_;
}
}
}
else
{
uint8_t v_tag_211_; 
lean_dec(v_tooltip_x3f_164_);
lean_dec_ref(v_textEdits_163_);
lean_dec(v_kind_x3f_162_);
lean_dec(v_position_160_);
lean_dec_ref(v_text_157_);
v_tag_211_ = 1;
struct lean_results_1 _res = {v___y_167_, v_tag_211_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_InlayHintInfo_toLspInlayHint___boxed(lean_object* v_text_212_, lean_object* v_i_213_, lean_object* v_a_214_){
_start:
{
lean_object* v_res_215_; 
{
struct lean_results_1 _res = l_Lean_Elab_InlayHintInfo_toLspInlayHint(v_text_212_, v_i_213_);
v_res_215_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_215_, 0, _res.v0);
}
return v_res_215_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__0(lean_object* v_a_216_){
_start:
{
lean_object* v___x_217_; 
v___x_217_ = lean_nat_to_int(v_a_216_);
return v___x_217_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__1(lean_object* v_msg_218_){
_start:
{
lean_object* v___x_219_; lean_object* v___x_220_; 
v___x_219_ = lean_unsigned_to_nat(0u);
v___x_220_ = lean_panic_fn_borrowed(v___x_219_, v_msg_218_);
return v___x_220_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__2___lam__0(lean_object* v_range_226_, lean_object* v_byteOffset_227_, lean_object* v_p_228_){
_start:
{
lean_object* v_start_229_; lean_object* v_stop_230_; uint8_t v___x_231_; 
v_start_229_ = lean_ctor_get(v_range_226_, 0);
v_stop_230_ = lean_ctor_get(v_range_226_, 1);
v___x_231_ = lean_nat_dec_lt(v_stop_230_, v_p_228_);
if (v___x_231_ == 0)
{
uint8_t v___x_232_; 
v___x_232_ = lean_nat_dec_lt(v_p_228_, v_start_229_);
if (v___x_232_ == 0)
{
lean_object* v___x_233_; lean_object* v___x_234_; lean_object* v___x_235_; lean_object* v___x_236_; lean_object* v___x_237_; lean_object* v___x_238_; lean_object* v___x_239_; lean_object* v___x_240_; lean_object* v___x_241_; lean_object* v___x_242_; lean_object* v___x_243_; lean_object* v___x_244_; lean_object* v___x_245_; lean_object* v___x_246_; lean_object* v___x_247_; lean_object* v___x_248_; lean_object* v___x_249_; 
v___x_233_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__2___lam__0___closed__0));
v___x_234_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__2___lam__0___closed__1));
v___x_235_ = lean_unsigned_to_nat(87u);
v___x_236_ = lean_unsigned_to_nat(6u);
v___x_237_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__2___lam__0___closed__2));
v___x_238_ = l_Nat_reprFast(v_p_228_);
lean_dec(v_p_228_);
v___x_239_ = lean_string_append(v___x_237_, v___x_238_);
lean_dec_ref(v___x_238_);
v___x_240_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__2___lam__0___closed__3));
v___x_241_ = lean_string_append(v___x_239_, v___x_240_);
v___x_242_ = l_Nat_reprFast(v_start_229_);
v___x_243_ = lean_string_append(v___x_241_, v___x_242_);
lean_dec_ref(v___x_242_);
v___x_244_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__2___lam__0___closed__4));
v___x_245_ = lean_string_append(v___x_243_, v___x_244_);
v___x_246_ = l_Nat_reprFast(v_stop_230_);
v___x_247_ = lean_string_append(v___x_245_, v___x_246_);
lean_dec_ref(v___x_246_);
v___x_248_ = l_mkPanicMessageWithDecl(v___x_233_, v___x_234_, v___x_235_, v___x_236_, v___x_247_);
lean_dec_ref(v___x_247_);
v___x_249_ = l_panic___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__1(v___x_248_);
return v___x_249_;
}
else
{
return v_p_228_;
}
}
else
{
lean_object* v___x_250_; lean_object* v___x_251_; lean_object* v___x_252_; 
v___x_250_ = lean_nat_to_int(v_p_228_);
v___x_251_ = lean_int_add(v___x_250_, v_byteOffset_227_);
lean_dec(v___x_250_);
v___x_252_ = l_Int_toNat(v___x_251_);
lean_dec(v___x_251_);
return v___x_252_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__2___lam__0___boxed(lean_object* v_range_253_, lean_object* v_byteOffset_254_, lean_object* v_p_255_){
_start:
{
lean_object* v_res_256_; 
v_res_256_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__2___lam__0(v_range_253_, v_byteOffset_254_, v_p_255_);
lean_dec(v_byteOffset_254_);
lean_dec_ref(v_range_253_);
return v_res_256_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__3_spec__4(lean_object* v_hintMod_257_, lean_object* v_range_258_, lean_object* v_byteOffset_259_, size_t v_sz_260_, size_t v_i_261_, lean_object* v_bs_262_){
_start:
{
uint8_t v___x_263_; 
v___x_263_ = lean_usize_dec_lt(v_i_261_, v_sz_260_);
if (v___x_263_ == 0)
{
return v_bs_262_;
}
else
{
lean_object* v_v_264_; lean_object* v_value_265_; lean_object* v_tooltip_x3f_266_; lean_object* v_location_x3f_267_; lean_object* v___x_269_; uint8_t v_isShared_270_; uint8_t v_isSharedCheck_310_; 
v_v_264_ = lean_array_uget(v_bs_262_, v_i_261_);
v_value_265_ = lean_ctor_get(v_v_264_, 0);
v_tooltip_x3f_266_ = lean_ctor_get(v_v_264_, 1);
v_location_x3f_267_ = lean_ctor_get(v_v_264_, 2);
v_isSharedCheck_310_ = !lean_is_exclusive(v_v_264_);
if (v_isSharedCheck_310_ == 0)
{
v___x_269_ = v_v_264_;
v_isShared_270_ = v_isSharedCheck_310_;
goto v_resetjp_268_;
}
else
{
lean_inc(v_location_x3f_267_);
lean_inc(v_tooltip_x3f_266_);
lean_inc(v_value_265_);
lean_dec(v_v_264_);
v___x_269_ = lean_box(0);
v_isShared_270_ = v_isSharedCheck_310_;
goto v_resetjp_268_;
}
v_resetjp_268_:
{
lean_object* v___x_271_; lean_object* v_bs_x27_272_; lean_object* v___y_274_; lean_object* v___y_280_; 
v___x_271_ = lean_unsigned_to_nat(0u);
v_bs_x27_272_ = lean_array_uset(v_bs_262_, v_i_261_, v___x_271_);
if (!lean_is_scalar(v_location_x3f_267_))
{
lean_object* v_val_286_; lean_object* v_module_287_; lean_object* v_range_288_; uint8_t v___x_289_; 
v_val_286_ = lean_ctor_get(v_location_x3f_267_, 0);
lean_inc(v_val_286_);
lean_dec_ref_known(v_location_x3f_267_, 1);
v_module_287_ = lean_ctor_get(v_val_286_, 0);
v_range_288_ = lean_ctor_get(v_val_286_, 1);
lean_inc_ref(v_range_288_);
v___x_289_ = lean_name_eq(v_module_287_, v_hintMod_257_);
if (v___x_289_ == 0)
{
lean_dec_ref(v_range_288_);
v___y_280_ = v_val_286_;
goto v___jp_279_;
}
else
{
lean_object* v___x_291_; uint8_t v_isShared_292_; uint8_t v_isSharedCheck_307_; 
lean_inc(v_module_287_);
v_isSharedCheck_307_ = !lean_is_exclusive(v_val_286_);
if (v_isSharedCheck_307_ == 0)
{
lean_object* v_unused_308_; lean_object* v_unused_309_; 
v_unused_308_ = lean_ctor_get(v_val_286_, 1);
lean_dec(v_unused_308_);
v_unused_309_ = lean_ctor_get(v_val_286_, 0);
lean_dec(v_unused_309_);
v___x_291_ = v_val_286_;
v_isShared_292_ = v_isSharedCheck_307_;
goto v_resetjp_290_;
}
else
{
lean_dec(v_val_286_);
v___x_291_ = lean_box(0);
v_isShared_292_ = v_isSharedCheck_307_;
goto v_resetjp_290_;
}
v_resetjp_290_:
{
lean_object* v_start_293_; lean_object* v_stop_294_; lean_object* v___x_296_; uint8_t v_isShared_297_; uint8_t v_isSharedCheck_306_; 
v_start_293_ = lean_ctor_get(v_range_288_, 0);
v_stop_294_ = lean_ctor_get(v_range_288_, 1);
v_isSharedCheck_306_ = !lean_is_exclusive(v_range_288_);
if (v_isSharedCheck_306_ == 0)
{
v___x_296_ = v_range_288_;
v_isShared_297_ = v_isSharedCheck_306_;
goto v_resetjp_295_;
}
else
{
lean_inc(v_stop_294_);
lean_inc(v_start_293_);
lean_dec(v_range_288_);
v___x_296_ = lean_box(0);
v_isShared_297_ = v_isSharedCheck_306_;
goto v_resetjp_295_;
}
v_resetjp_295_:
{
lean_object* v___x_298_; lean_object* v___x_299_; lean_object* v___x_301_; 
v___x_298_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__2___lam__0(v_range_258_, v_byteOffset_259_, v_start_293_);
v___x_299_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__2___lam__0(v_range_258_, v_byteOffset_259_, v_stop_294_);
if (v_isShared_297_ == 0)
{
lean_ctor_set(v___x_296_, 1, v___x_299_);
lean_ctor_set(v___x_296_, 0, v___x_298_);
v___x_301_ = v___x_296_;
goto v_reusejp_300_;
}
else
{
lean_object* v_reuseFailAlloc_305_; 
v_reuseFailAlloc_305_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_305_, 0, v___x_298_);
lean_ctor_set(v_reuseFailAlloc_305_, 1, v___x_299_);
v___x_301_ = v_reuseFailAlloc_305_;
goto v_reusejp_300_;
}
v_reusejp_300_:
{
lean_object* v___x_303_; 
if (v_isShared_292_ == 0)
{
lean_ctor_set(v___x_291_, 1, v___x_301_);
v___x_303_ = v___x_291_;
goto v_reusejp_302_;
}
else
{
lean_object* v_reuseFailAlloc_304_; 
v_reuseFailAlloc_304_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_304_, 0, v_module_287_);
lean_ctor_set(v_reuseFailAlloc_304_, 1, v___x_301_);
v___x_303_ = v_reuseFailAlloc_304_;
goto v_reusejp_302_;
}
v_reusejp_302_:
{
v___y_280_ = v___x_303_;
goto v___jp_279_;
}
}
}
}
}
}
else
{
lean_object* v___x_285_; 
lean_del_object(v___x_269_);
v___x_285_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_285_, 0, v_value_265_);
lean_ctor_set(v___x_285_, 1, v_tooltip_x3f_266_);
lean_ctor_set(v___x_285_, 2, v_location_x3f_267_);
v___y_274_ = v___x_285_;
goto v___jp_273_;
}
v___jp_273_:
{
size_t v___x_275_; size_t v___x_276_; lean_object* v___x_277_; 
v___x_275_ = ((size_t)1ULL);
v___x_276_ = lean_usize_add(v_i_261_, v___x_275_);
v___x_277_ = lean_array_uset(v_bs_x27_272_, v_i_261_, v___y_274_);
v_i_261_ = v___x_276_;
v_bs_262_ = v___x_277_;
goto _start;
}
v___jp_279_:
{
lean_object* v___x_281_; lean_object* v___x_283_; 
v___x_281_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_281_, 0, v___y_280_);
if (v_isShared_270_ == 0)
{
lean_ctor_set(v___x_269_, 2, v___x_281_);
v___x_283_ = v___x_269_;
goto v_reusejp_282_;
}
else
{
lean_object* v_reuseFailAlloc_284_; 
v_reuseFailAlloc_284_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_284_, 0, v_value_265_);
lean_ctor_set(v_reuseFailAlloc_284_, 1, v_tooltip_x3f_266_);
lean_ctor_set(v_reuseFailAlloc_284_, 2, v___x_281_);
v___x_283_ = v_reuseFailAlloc_284_;
goto v_reusejp_282_;
}
v_reusejp_282_:
{
v___y_274_ = v___x_283_;
goto v___jp_273_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__3_spec__4___boxed(lean_object* v_hintMod_311_, lean_object* v_range_312_, lean_object* v_byteOffset_313_, lean_object* v_sz_314_, lean_object* v_i_315_, lean_object* v_bs_316_){
_start:
{
size_t v_sz_boxed_317_; size_t v_i_boxed_318_; lean_object* v_res_319_; 
v_sz_boxed_317_ = lean_unbox_usize(v_sz_314_);
lean_dec(v_sz_314_);
v_i_boxed_318_ = lean_unbox_usize(v_i_315_);
lean_dec(v_i_315_);
v_res_319_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__3_spec__4(v_hintMod_311_, v_range_312_, v_byteOffset_313_, v_sz_boxed_317_, v_i_boxed_318_, v_bs_316_);
lean_dec(v_byteOffset_313_);
lean_dec_ref(v_range_312_);
lean_dec(v_hintMod_311_);
return v_res_319_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__3(lean_object* v_hintMod_320_, lean_object* v_range_321_, lean_object* v_byteOffset_322_, size_t v_sz_323_, size_t v_i_324_, lean_object* v_bs_325_){
_start:
{
uint8_t v___x_326_; 
v___x_326_ = lean_usize_dec_lt(v_i_324_, v_sz_323_);
if (v___x_326_ == 0)
{
return v_bs_325_;
}
else
{
lean_object* v_v_327_; lean_object* v_value_328_; lean_object* v_tooltip_x3f_329_; lean_object* v_location_x3f_330_; lean_object* v___x_332_; uint8_t v_isShared_333_; uint8_t v_isSharedCheck_373_; 
v_v_327_ = lean_array_uget(v_bs_325_, v_i_324_);
v_value_328_ = lean_ctor_get(v_v_327_, 0);
v_tooltip_x3f_329_ = lean_ctor_get(v_v_327_, 1);
v_location_x3f_330_ = lean_ctor_get(v_v_327_, 2);
v_isSharedCheck_373_ = !lean_is_exclusive(v_v_327_);
if (v_isSharedCheck_373_ == 0)
{
v___x_332_ = v_v_327_;
v_isShared_333_ = v_isSharedCheck_373_;
goto v_resetjp_331_;
}
else
{
lean_inc(v_location_x3f_330_);
lean_inc(v_tooltip_x3f_329_);
lean_inc(v_value_328_);
lean_dec(v_v_327_);
v___x_332_ = lean_box(0);
v_isShared_333_ = v_isSharedCheck_373_;
goto v_resetjp_331_;
}
v_resetjp_331_:
{
lean_object* v___x_334_; lean_object* v_bs_x27_335_; lean_object* v___y_337_; lean_object* v___y_343_; 
v___x_334_ = lean_unsigned_to_nat(0u);
v_bs_x27_335_ = lean_array_uset(v_bs_325_, v_i_324_, v___x_334_);
if (!lean_is_scalar(v_location_x3f_330_))
{
lean_object* v_val_349_; lean_object* v_module_350_; lean_object* v_range_351_; uint8_t v___x_352_; 
v_val_349_ = lean_ctor_get(v_location_x3f_330_, 0);
lean_inc(v_val_349_);
lean_dec_ref_known(v_location_x3f_330_, 1);
v_module_350_ = lean_ctor_get(v_val_349_, 0);
v_range_351_ = lean_ctor_get(v_val_349_, 1);
lean_inc_ref(v_range_351_);
v___x_352_ = lean_name_eq(v_module_350_, v_hintMod_320_);
if (v___x_352_ == 0)
{
lean_dec_ref(v_range_351_);
v___y_343_ = v_val_349_;
goto v___jp_342_;
}
else
{
lean_object* v___x_354_; uint8_t v_isShared_355_; uint8_t v_isSharedCheck_370_; 
lean_inc(v_module_350_);
v_isSharedCheck_370_ = !lean_is_exclusive(v_val_349_);
if (v_isSharedCheck_370_ == 0)
{
lean_object* v_unused_371_; lean_object* v_unused_372_; 
v_unused_371_ = lean_ctor_get(v_val_349_, 1);
lean_dec(v_unused_371_);
v_unused_372_ = lean_ctor_get(v_val_349_, 0);
lean_dec(v_unused_372_);
v___x_354_ = v_val_349_;
v_isShared_355_ = v_isSharedCheck_370_;
goto v_resetjp_353_;
}
else
{
lean_dec(v_val_349_);
v___x_354_ = lean_box(0);
v_isShared_355_ = v_isSharedCheck_370_;
goto v_resetjp_353_;
}
v_resetjp_353_:
{
lean_object* v_start_356_; lean_object* v_stop_357_; lean_object* v___x_359_; uint8_t v_isShared_360_; uint8_t v_isSharedCheck_369_; 
v_start_356_ = lean_ctor_get(v_range_351_, 0);
v_stop_357_ = lean_ctor_get(v_range_351_, 1);
v_isSharedCheck_369_ = !lean_is_exclusive(v_range_351_);
if (v_isSharedCheck_369_ == 0)
{
v___x_359_ = v_range_351_;
v_isShared_360_ = v_isSharedCheck_369_;
goto v_resetjp_358_;
}
else
{
lean_inc(v_stop_357_);
lean_inc(v_start_356_);
lean_dec(v_range_351_);
v___x_359_ = lean_box(0);
v_isShared_360_ = v_isSharedCheck_369_;
goto v_resetjp_358_;
}
v_resetjp_358_:
{
lean_object* v___x_361_; lean_object* v___x_362_; lean_object* v___x_364_; 
v___x_361_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__2___lam__0(v_range_321_, v_byteOffset_322_, v_start_356_);
v___x_362_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__2___lam__0(v_range_321_, v_byteOffset_322_, v_stop_357_);
if (v_isShared_360_ == 0)
{
lean_ctor_set(v___x_359_, 1, v___x_362_);
lean_ctor_set(v___x_359_, 0, v___x_361_);
v___x_364_ = v___x_359_;
goto v_reusejp_363_;
}
else
{
lean_object* v_reuseFailAlloc_368_; 
v_reuseFailAlloc_368_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_368_, 0, v___x_361_);
lean_ctor_set(v_reuseFailAlloc_368_, 1, v___x_362_);
v___x_364_ = v_reuseFailAlloc_368_;
goto v_reusejp_363_;
}
v_reusejp_363_:
{
lean_object* v___x_366_; 
if (v_isShared_355_ == 0)
{
lean_ctor_set(v___x_354_, 1, v___x_364_);
v___x_366_ = v___x_354_;
goto v_reusejp_365_;
}
else
{
lean_object* v_reuseFailAlloc_367_; 
v_reuseFailAlloc_367_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_367_, 0, v_module_350_);
lean_ctor_set(v_reuseFailAlloc_367_, 1, v___x_364_);
v___x_366_ = v_reuseFailAlloc_367_;
goto v_reusejp_365_;
}
v_reusejp_365_:
{
v___y_343_ = v___x_366_;
goto v___jp_342_;
}
}
}
}
}
}
else
{
lean_object* v___x_348_; 
lean_del_object(v___x_332_);
v___x_348_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_348_, 0, v_value_328_);
lean_ctor_set(v___x_348_, 1, v_tooltip_x3f_329_);
lean_ctor_set(v___x_348_, 2, v_location_x3f_330_);
v___y_337_ = v___x_348_;
goto v___jp_336_;
}
v___jp_336_:
{
size_t v___x_338_; size_t v___x_339_; lean_object* v___x_340_; lean_object* v___x_341_; 
v___x_338_ = ((size_t)1ULL);
v___x_339_ = lean_usize_add(v_i_324_, v___x_338_);
v___x_340_ = lean_array_uset(v_bs_x27_335_, v_i_324_, v___y_337_);
v___x_341_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__3_spec__4(v_hintMod_320_, v_range_321_, v_byteOffset_322_, v_sz_323_, v___x_339_, v___x_340_);
return v___x_341_;
}
v___jp_342_:
{
lean_object* v___x_344_; lean_object* v___x_346_; 
v___x_344_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_344_, 0, v___y_343_);
if (v_isShared_333_ == 0)
{
lean_ctor_set(v___x_332_, 2, v___x_344_);
v___x_346_ = v___x_332_;
goto v_reusejp_345_;
}
else
{
lean_object* v_reuseFailAlloc_347_; 
v_reuseFailAlloc_347_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_347_, 0, v_value_328_);
lean_ctor_set(v_reuseFailAlloc_347_, 1, v_tooltip_x3f_329_);
lean_ctor_set(v_reuseFailAlloc_347_, 2, v___x_344_);
v___x_346_ = v_reuseFailAlloc_347_;
goto v_reusejp_345_;
}
v_reusejp_345_:
{
v___y_337_ = v___x_346_;
goto v___jp_336_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__3___boxed(lean_object* v_hintMod_374_, lean_object* v_range_375_, lean_object* v_byteOffset_376_, lean_object* v_sz_377_, lean_object* v_i_378_, lean_object* v_bs_379_){
_start:
{
size_t v_sz_boxed_380_; size_t v_i_boxed_381_; lean_object* v_res_382_; 
v_sz_boxed_380_ = lean_unbox_usize(v_sz_377_);
lean_dec(v_sz_377_);
v_i_boxed_381_ = lean_unbox_usize(v_i_378_);
lean_dec(v_i_378_);
v_res_382_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__3(v_hintMod_374_, v_range_375_, v_byteOffset_376_, v_sz_boxed_380_, v_i_boxed_381_, v_bs_379_);
lean_dec(v_byteOffset_376_);
lean_dec_ref(v_range_375_);
lean_dec(v_hintMod_374_);
return v_res_382_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__2_spec__2(lean_object* v_range_383_, lean_object* v_byteOffset_384_, size_t v_sz_385_, size_t v_i_386_, lean_object* v_bs_387_){
_start:
{
uint8_t v___x_388_; 
v___x_388_ = lean_usize_dec_lt(v_i_386_, v_sz_385_);
if (v___x_388_ == 0)
{
return v_bs_387_;
}
else
{
lean_object* v_v_389_; lean_object* v_range_390_; lean_object* v_newText_391_; lean_object* v___x_393_; uint8_t v_isShared_394_; uint8_t v_isSharedCheck_415_; 
v_v_389_ = lean_array_uget(v_bs_387_, v_i_386_);
v_range_390_ = lean_ctor_get(v_v_389_, 0);
v_newText_391_ = lean_ctor_get(v_v_389_, 1);
v_isSharedCheck_415_ = !lean_is_exclusive(v_v_389_);
if (v_isSharedCheck_415_ == 0)
{
v___x_393_ = v_v_389_;
v_isShared_394_ = v_isSharedCheck_415_;
goto v_resetjp_392_;
}
else
{
lean_inc(v_newText_391_);
lean_inc(v_range_390_);
lean_dec(v_v_389_);
v___x_393_ = lean_box(0);
v_isShared_394_ = v_isSharedCheck_415_;
goto v_resetjp_392_;
}
v_resetjp_392_:
{
lean_object* v_start_395_; lean_object* v_stop_396_; lean_object* v___x_398_; uint8_t v_isShared_399_; uint8_t v_isSharedCheck_414_; 
v_start_395_ = lean_ctor_get(v_range_390_, 0);
v_stop_396_ = lean_ctor_get(v_range_390_, 1);
v_isSharedCheck_414_ = !lean_is_exclusive(v_range_390_);
if (v_isSharedCheck_414_ == 0)
{
v___x_398_ = v_range_390_;
v_isShared_399_ = v_isSharedCheck_414_;
goto v_resetjp_397_;
}
else
{
lean_inc(v_stop_396_);
lean_inc(v_start_395_);
lean_dec(v_range_390_);
v___x_398_ = lean_box(0);
v_isShared_399_ = v_isSharedCheck_414_;
goto v_resetjp_397_;
}
v_resetjp_397_:
{
lean_object* v___x_400_; lean_object* v_bs_x27_401_; lean_object* v___x_402_; lean_object* v___x_403_; lean_object* v___x_405_; 
v___x_400_ = lean_unsigned_to_nat(0u);
v_bs_x27_401_ = lean_array_uset(v_bs_387_, v_i_386_, v___x_400_);
v___x_402_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__2___lam__0(v_range_383_, v_byteOffset_384_, v_start_395_);
v___x_403_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__2___lam__0(v_range_383_, v_byteOffset_384_, v_stop_396_);
if (v_isShared_399_ == 0)
{
lean_ctor_set(v___x_398_, 1, v___x_403_);
lean_ctor_set(v___x_398_, 0, v___x_402_);
v___x_405_ = v___x_398_;
goto v_reusejp_404_;
}
else
{
lean_object* v_reuseFailAlloc_413_; 
v_reuseFailAlloc_413_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_413_, 0, v___x_402_);
lean_ctor_set(v_reuseFailAlloc_413_, 1, v___x_403_);
v___x_405_ = v_reuseFailAlloc_413_;
goto v_reusejp_404_;
}
v_reusejp_404_:
{
lean_object* v___x_407_; 
if (v_isShared_394_ == 0)
{
lean_ctor_set(v___x_393_, 0, v___x_405_);
v___x_407_ = v___x_393_;
goto v_reusejp_406_;
}
else
{
lean_object* v_reuseFailAlloc_412_; 
v_reuseFailAlloc_412_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_412_, 0, v___x_405_);
lean_ctor_set(v_reuseFailAlloc_412_, 1, v_newText_391_);
v___x_407_ = v_reuseFailAlloc_412_;
goto v_reusejp_406_;
}
v_reusejp_406_:
{
size_t v___x_408_; size_t v___x_409_; lean_object* v___x_410_; 
v___x_408_ = ((size_t)1ULL);
v___x_409_ = lean_usize_add(v_i_386_, v___x_408_);
v___x_410_ = lean_array_uset(v_bs_x27_401_, v_i_386_, v___x_407_);
v_i_386_ = v___x_409_;
v_bs_387_ = v___x_410_;
goto _start;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__2_spec__2___boxed(lean_object* v_range_416_, lean_object* v_byteOffset_417_, lean_object* v_sz_418_, lean_object* v_i_419_, lean_object* v_bs_420_){
_start:
{
size_t v_sz_boxed_421_; size_t v_i_boxed_422_; lean_object* v_res_423_; 
v_sz_boxed_421_ = lean_unbox_usize(v_sz_418_);
lean_dec(v_sz_418_);
v_i_boxed_422_ = lean_unbox_usize(v_i_419_);
lean_dec(v_i_419_);
v_res_423_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__2_spec__2(v_range_416_, v_byteOffset_417_, v_sz_boxed_421_, v_i_boxed_422_, v_bs_420_);
lean_dec(v_byteOffset_417_);
lean_dec_ref(v_range_416_);
return v_res_423_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__2(lean_object* v_range_424_, lean_object* v_byteOffset_425_, size_t v_sz_426_, size_t v_i_427_, lean_object* v_bs_428_){
_start:
{
uint8_t v___x_429_; 
v___x_429_ = lean_usize_dec_lt(v_i_427_, v_sz_426_);
if (v___x_429_ == 0)
{
return v_bs_428_;
}
else
{
lean_object* v_v_430_; lean_object* v_range_431_; lean_object* v_newText_432_; lean_object* v___x_434_; uint8_t v_isShared_435_; uint8_t v_isSharedCheck_456_; 
v_v_430_ = lean_array_uget(v_bs_428_, v_i_427_);
v_range_431_ = lean_ctor_get(v_v_430_, 0);
v_newText_432_ = lean_ctor_get(v_v_430_, 1);
v_isSharedCheck_456_ = !lean_is_exclusive(v_v_430_);
if (v_isSharedCheck_456_ == 0)
{
v___x_434_ = v_v_430_;
v_isShared_435_ = v_isSharedCheck_456_;
goto v_resetjp_433_;
}
else
{
lean_inc(v_newText_432_);
lean_inc(v_range_431_);
lean_dec(v_v_430_);
v___x_434_ = lean_box(0);
v_isShared_435_ = v_isSharedCheck_456_;
goto v_resetjp_433_;
}
v_resetjp_433_:
{
lean_object* v_start_436_; lean_object* v_stop_437_; lean_object* v___x_439_; uint8_t v_isShared_440_; uint8_t v_isSharedCheck_455_; 
v_start_436_ = lean_ctor_get(v_range_431_, 0);
v_stop_437_ = lean_ctor_get(v_range_431_, 1);
v_isSharedCheck_455_ = !lean_is_exclusive(v_range_431_);
if (v_isSharedCheck_455_ == 0)
{
v___x_439_ = v_range_431_;
v_isShared_440_ = v_isSharedCheck_455_;
goto v_resetjp_438_;
}
else
{
lean_inc(v_stop_437_);
lean_inc(v_start_436_);
lean_dec(v_range_431_);
v___x_439_ = lean_box(0);
v_isShared_440_ = v_isSharedCheck_455_;
goto v_resetjp_438_;
}
v_resetjp_438_:
{
lean_object* v___x_441_; lean_object* v_bs_x27_442_; lean_object* v___x_443_; lean_object* v___x_444_; lean_object* v___x_446_; 
v___x_441_ = lean_unsigned_to_nat(0u);
v_bs_x27_442_ = lean_array_uset(v_bs_428_, v_i_427_, v___x_441_);
v___x_443_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__2___lam__0(v_range_424_, v_byteOffset_425_, v_start_436_);
v___x_444_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__2___lam__0(v_range_424_, v_byteOffset_425_, v_stop_437_);
if (v_isShared_440_ == 0)
{
lean_ctor_set(v___x_439_, 1, v___x_444_);
lean_ctor_set(v___x_439_, 0, v___x_443_);
v___x_446_ = v___x_439_;
goto v_reusejp_445_;
}
else
{
lean_object* v_reuseFailAlloc_454_; 
v_reuseFailAlloc_454_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_454_, 0, v___x_443_);
lean_ctor_set(v_reuseFailAlloc_454_, 1, v___x_444_);
v___x_446_ = v_reuseFailAlloc_454_;
goto v_reusejp_445_;
}
v_reusejp_445_:
{
lean_object* v___x_448_; 
if (v_isShared_435_ == 0)
{
lean_ctor_set(v___x_434_, 0, v___x_446_);
v___x_448_ = v___x_434_;
goto v_reusejp_447_;
}
else
{
lean_object* v_reuseFailAlloc_453_; 
v_reuseFailAlloc_453_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_453_, 0, v___x_446_);
lean_ctor_set(v_reuseFailAlloc_453_, 1, v_newText_432_);
v___x_448_ = v_reuseFailAlloc_453_;
goto v_reusejp_447_;
}
v_reusejp_447_:
{
size_t v___x_449_; size_t v___x_450_; lean_object* v___x_451_; lean_object* v___x_452_; 
v___x_449_ = ((size_t)1ULL);
v___x_450_ = lean_usize_add(v_i_427_, v___x_449_);
v___x_451_ = lean_array_uset(v_bs_x27_442_, v_i_427_, v___x_448_);
v___x_452_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__2_spec__2(v_range_424_, v_byteOffset_425_, v_sz_426_, v___x_450_, v___x_451_);
return v___x_452_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__2___boxed(lean_object* v_range_457_, lean_object* v_byteOffset_458_, lean_object* v_sz_459_, lean_object* v_i_460_, lean_object* v_bs_461_){
_start:
{
size_t v_sz_boxed_462_; size_t v_i_boxed_463_; lean_object* v_res_464_; 
v_sz_boxed_462_ = lean_unbox_usize(v_sz_459_);
lean_dec(v_sz_459_);
v_i_boxed_463_ = lean_unbox_usize(v_i_460_);
lean_dec(v_i_460_);
v_res_464_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__2(v_range_457_, v_byteOffset_458_, v_sz_boxed_462_, v_i_boxed_463_, v_bs_461_);
lean_dec(v_byteOffset_458_);
lean_dec_ref(v_range_457_);
return v_res_464_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__5(lean_object* v_hintMod_465_, lean_object* v_range_466_, lean_object* v_as_467_, size_t v_i_468_, size_t v_stop_469_){
_start:
{
uint8_t v___x_474_; 
v___x_474_ = lean_usize_dec_eq(v_i_468_, v_stop_469_);
if (v___x_474_ == 0)
{
lean_object* v___x_475_; lean_object* v_location_x3f_476_; 
v___x_475_ = lean_array_uget_borrowed(v_as_467_, v_i_468_);
v_location_x3f_476_ = lean_ctor_get(v___x_475_, 2);
if (!lean_is_scalar(v_location_x3f_476_))
{
lean_object* v_val_477_; lean_object* v_module_478_; lean_object* v_range_479_; uint8_t v___x_480_; 
v_val_477_ = lean_ctor_get(v_location_x3f_476_, 0);
v_module_478_ = lean_ctor_get(v_val_477_, 0);
v_range_479_ = lean_ctor_get(v_val_477_, 1);
v___x_480_ = lean_name_eq(v_module_478_, v_hintMod_465_);
if (v___x_480_ == 0)
{
goto v___jp_470_;
}
else
{
uint8_t v___x_481_; 
v___x_481_ = l_Lean_Syntax_Range_overlaps(v_range_466_, v_range_479_, v___x_480_, v___x_474_);
if (v___x_481_ == 0)
{
goto v___jp_470_;
}
else
{
return v___x_481_;
}
}
}
else
{
goto v___jp_470_;
}
}
else
{
uint8_t v___x_482_; 
v___x_482_ = 0;
return v___x_482_;
}
v___jp_470_:
{
size_t v___x_471_; size_t v___x_472_; 
v___x_471_ = ((size_t)1ULL);
v___x_472_ = lean_usize_add(v_i_468_, v___x_471_);
v_i_468_ = v___x_472_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__5___boxed(lean_object* v_hintMod_483_, lean_object* v_range_484_, lean_object* v_as_485_, lean_object* v_i_486_, lean_object* v_stop_487_){
_start:
{
size_t v_i_boxed_488_; size_t v_stop_boxed_489_; uint8_t v_res_490_; lean_object* v_r_491_; 
v_i_boxed_488_ = lean_unbox_usize(v_i_486_);
lean_dec(v_i_486_);
v_stop_boxed_489_ = lean_unbox_usize(v_stop_487_);
lean_dec(v_stop_487_);
v_res_490_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__5(v_hintMod_483_, v_range_484_, v_as_485_, v_i_boxed_488_, v_stop_boxed_489_);
lean_dec_ref(v_as_485_);
lean_dec_ref(v_range_484_);
lean_dec(v_hintMod_483_);
v_r_491_ = lean_box(v_res_490_);
return v_r_491_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__4(lean_object* v_range_492_, uint8_t v___x_493_, lean_object* v_as_494_, size_t v_i_495_, size_t v_stop_496_){
_start:
{
uint8_t v___x_497_; 
v___x_497_ = lean_usize_dec_eq(v_i_495_, v_stop_496_);
if (v___x_497_ == 0)
{
lean_object* v___x_498_; lean_object* v_range_499_; uint8_t v___x_500_; uint8_t v___x_501_; 
v___x_498_ = lean_array_uget_borrowed(v_as_494_, v_i_495_);
v_range_499_ = lean_ctor_get(v___x_498_, 0);
v___x_500_ = 1;
v___x_501_ = l_Lean_Syntax_Range_overlaps(v_range_492_, v_range_499_, v___x_500_, v___x_493_);
if (v___x_501_ == 0)
{
size_t v___x_502_; size_t v___x_503_; 
v___x_502_ = ((size_t)1ULL);
v___x_503_ = lean_usize_add(v_i_495_, v___x_502_);
v_i_495_ = v___x_503_;
goto _start;
}
else
{
return v___x_500_;
}
}
else
{
uint8_t v___x_505_; 
v___x_505_ = 0;
return v___x_505_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__4___boxed(lean_object* v_range_506_, lean_object* v___x_507_, lean_object* v_as_508_, lean_object* v_i_509_, lean_object* v_stop_510_){
_start:
{
uint8_t v___x_1995__boxed_511_; size_t v_i_boxed_512_; size_t v_stop_boxed_513_; uint8_t v_res_514_; lean_object* v_r_515_; 
v___x_1995__boxed_511_ = lean_unbox(v___x_507_);
v_i_boxed_512_ = lean_unbox_usize(v_i_509_);
lean_dec(v_i_509_);
v_stop_boxed_513_ = lean_unbox_usize(v_stop_510_);
lean_dec(v_stop_510_);
v_res_514_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__4(v_range_506_, v___x_1995__boxed_511_, v_as_508_, v_i_boxed_512_, v_stop_boxed_513_);
lean_dec_ref(v_as_508_);
lean_dec_ref(v_range_506_);
v_r_515_ = lean_box(v_res_514_);
return v_r_515_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_applyEditToHint_x3f(lean_object* v_hintMod_516_, lean_object* v_ihi_517_, lean_object* v_range_518_, lean_object* v_newText_519_){
_start:
{
lean_object* v_position_520_; lean_object* v_label_521_; lean_object* v_kind_x3f_522_; lean_object* v_textEdits_523_; lean_object* v_tooltip_x3f_524_; uint8_t v_paddingLeft_525_; uint8_t v_paddingRight_526_; lean_object* v___x_528_; uint8_t v_isShared_529_; uint8_t v_isSharedCheck_607_; 
v_position_520_ = lean_ctor_get(v_ihi_517_, 0);
v_label_521_ = lean_ctor_get(v_ihi_517_, 1);
v_kind_x3f_522_ = lean_ctor_get(v_ihi_517_, 2);
v_textEdits_523_ = lean_ctor_get(v_ihi_517_, 3);
v_tooltip_x3f_524_ = lean_ctor_get(v_ihi_517_, 4);
v_paddingLeft_525_ = lean_ctor_get_uint8(v_ihi_517_, sizeof(void*)*5);
v_paddingRight_526_ = lean_ctor_get_uint8(v_ihi_517_, sizeof(void*)*5 + 1);
v_isSharedCheck_607_ = !lean_is_exclusive(v_ihi_517_);
if (v_isSharedCheck_607_ == 0)
{
v___x_528_ = v_ihi_517_;
v_isShared_529_ = v_isSharedCheck_607_;
goto v_resetjp_527_;
}
else
{
lean_inc(v_tooltip_x3f_524_);
lean_inc(v_textEdits_523_);
lean_inc(v_kind_x3f_522_);
lean_inc(v_label_521_);
lean_inc(v_position_520_);
lean_dec(v_ihi_517_);
v___x_528_ = lean_box(0);
v_isShared_529_ = v_isSharedCheck_607_;
goto v_resetjp_527_;
}
v_resetjp_527_:
{
lean_object* v___y_531_; lean_object* v___y_532_; lean_object* v___y_533_; lean_object* v___y_542_; lean_object* v___y_543_; uint8_t v___y_556_; uint8_t v___y_588_; 
if (lean_ptr_tag(v_label_521_) == 0)
{
uint8_t v___x_599_; 
v___x_599_ = 0;
v___y_588_ = v___x_599_;
goto v___jp_587_;
}
else
{
lean_object* v_p_600_; lean_object* v___x_601_; lean_object* v___x_602_; uint8_t v___x_603_; 
v_p_600_ = lean_ctor_get(v_label_521_, 0);
v___x_601_ = lean_unsigned_to_nat(0u);
v___x_602_ = lean_array_get_size(v_p_600_);
v___x_603_ = lean_nat_dec_lt(v___x_601_, v___x_602_);
if (v___x_603_ == 0)
{
v___y_588_ = v___x_603_;
goto v___jp_587_;
}
else
{
if (v___x_603_ == 0)
{
v___y_588_ = v___x_603_;
goto v___jp_587_;
}
else
{
size_t v___x_604_; size_t v___x_605_; uint8_t v___x_606_; 
v___x_604_ = ((size_t)0ULL);
v___x_605_ = lean_usize_of_nat(v___x_602_);
v___x_606_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__5(v_hintMod_516_, v_range_518_, v_p_600_, v___x_604_, v___x_605_);
v___y_588_ = v___x_606_;
goto v___jp_587_;
}
}
}
v___jp_530_:
{
size_t v_sz_534_; size_t v___x_535_; lean_object* v___x_536_; lean_object* v___x_538_; 
v_sz_534_ = lean_array_size(v_textEdits_523_);
v___x_535_ = ((size_t)0ULL);
v___x_536_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__2(v_range_518_, v___y_531_, v_sz_534_, v___x_535_, v_textEdits_523_);
lean_dec(v___y_531_);
if (v_isShared_529_ == 0)
{
lean_ctor_set(v___x_528_, 3, v___x_536_);
lean_ctor_set(v___x_528_, 1, v___y_533_);
lean_ctor_set(v___x_528_, 0, v___y_532_);
v___x_538_ = v___x_528_;
goto v_reusejp_537_;
}
else
{
lean_object* v_reuseFailAlloc_540_; 
v_reuseFailAlloc_540_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v_reuseFailAlloc_540_, 0, v___y_532_);
lean_ctor_set(v_reuseFailAlloc_540_, 1, v___y_533_);
lean_ctor_set(v_reuseFailAlloc_540_, 2, v_kind_x3f_522_);
lean_ctor_set(v_reuseFailAlloc_540_, 3, v___x_536_);
lean_ctor_set(v_reuseFailAlloc_540_, 4, v_tooltip_x3f_524_);
lean_ctor_set_uint8(v_reuseFailAlloc_540_, sizeof(void*)*5, v_paddingLeft_525_);
lean_ctor_set_uint8(v_reuseFailAlloc_540_, sizeof(void*)*5 + 1, v_paddingRight_526_);
v___x_538_ = v_reuseFailAlloc_540_;
goto v_reusejp_537_;
}
v_reusejp_537_:
{
lean_object* v___x_539_; 
v___x_539_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_539_, 0, v___x_538_);
return v___x_539_;
}
}
v___jp_541_:
{
if (lean_ptr_tag(v_label_521_) == 0)
{
v___y_531_ = v___y_542_;
v___y_532_ = v___y_543_;
v___y_533_ = v_label_521_;
goto v___jp_530_;
}
else
{
lean_object* v_p_544_; lean_object* v___x_546_; uint8_t v_isShared_547_; uint8_t v_isSharedCheck_554_; 
v_p_544_ = lean_ctor_get(v_label_521_, 0);
v_isSharedCheck_554_ = !lean_is_exclusive(v_label_521_);
if (v_isSharedCheck_554_ == 0)
{
v___x_546_ = v_label_521_;
v_isShared_547_ = v_isSharedCheck_554_;
goto v_resetjp_545_;
}
else
{
lean_inc(v_p_544_);
lean_dec(v_label_521_);
v___x_546_ = lean_box(0);
v_isShared_547_ = v_isSharedCheck_554_;
goto v_resetjp_545_;
}
v_resetjp_545_:
{
size_t v_sz_548_; size_t v___x_549_; lean_object* v___x_550_; lean_object* v___x_552_; 
v_sz_548_ = lean_array_size(v_p_544_);
v___x_549_ = ((size_t)0ULL);
v___x_550_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__3(v_hintMod_516_, v_range_518_, v___y_542_, v_sz_548_, v___x_549_, v_p_544_);
if (v_isShared_547_ == 0)
{
lean_ctor_set(v___x_546_, 0, v___x_550_);
v___x_552_ = v___x_546_;
goto v_reusejp_551_;
}
else
{
lean_object* v_reuseFailAlloc_553_; 
v_reuseFailAlloc_553_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_553_, 0, v___x_550_);
v___x_552_ = v_reuseFailAlloc_553_;
goto v_reusejp_551_;
}
v_reusejp_551_:
{
v___y_531_ = v___y_542_;
v___y_532_ = v___y_543_;
v___y_533_ = v___x_552_;
goto v___jp_530_;
}
}
}
}
v___jp_555_:
{
if (v___y_556_ == 0)
{
lean_object* v_start_557_; lean_object* v_stop_558_; lean_object* v___x_559_; lean_object* v___x_560_; lean_object* v___x_561_; lean_object* v___x_562_; lean_object* v_byteOffset_563_; uint8_t v___x_564_; 
v_start_557_ = lean_ctor_get(v_range_518_, 0);
v_stop_558_ = lean_ctor_get(v_range_518_, 1);
v___x_559_ = lean_string_utf8_byte_size(v_newText_519_);
v___x_560_ = lean_nat_to_int(v___x_559_);
v___x_561_ = l_Lean_Syntax_Range_bsize(v_range_518_);
v___x_562_ = lean_nat_to_int(v___x_561_);
v_byteOffset_563_ = lean_int_sub(v___x_560_, v___x_562_);
lean_dec(v___x_562_);
lean_dec(v___x_560_);
v___x_564_ = lean_nat_dec_lt(v_stop_558_, v_position_520_);
if (v___x_564_ == 0)
{
uint8_t v___x_565_; 
v___x_565_ = lean_nat_dec_lt(v_position_520_, v_start_557_);
if (v___x_565_ == 0)
{
lean_object* v___x_566_; lean_object* v___x_567_; lean_object* v___x_568_; lean_object* v___x_569_; lean_object* v___x_570_; lean_object* v___x_571_; lean_object* v___x_572_; lean_object* v___x_573_; lean_object* v___x_574_; lean_object* v___x_575_; lean_object* v___x_576_; lean_object* v___x_577_; lean_object* v___x_578_; lean_object* v___x_579_; lean_object* v___x_580_; lean_object* v___x_581_; lean_object* v___x_582_; 
v___x_566_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__2___lam__0___closed__0));
v___x_567_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__2___lam__0___closed__1));
v___x_568_ = lean_unsigned_to_nat(87u);
v___x_569_ = lean_unsigned_to_nat(6u);
v___x_570_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__2___lam__0___closed__2));
v___x_571_ = l_Nat_reprFast(v_position_520_);
lean_dec(v_position_520_);
v___x_572_ = lean_string_append(v___x_570_, v___x_571_);
lean_dec_ref(v___x_571_);
v___x_573_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__2___lam__0___closed__3));
v___x_574_ = lean_string_append(v___x_572_, v___x_573_);
v___x_575_ = l_Nat_reprFast(v_start_557_);
v___x_576_ = lean_string_append(v___x_574_, v___x_575_);
lean_dec_ref(v___x_575_);
v___x_577_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__2___lam__0___closed__4));
v___x_578_ = lean_string_append(v___x_576_, v___x_577_);
v___x_579_ = l_Nat_reprFast(v_stop_558_);
v___x_580_ = lean_string_append(v___x_578_, v___x_579_);
lean_dec_ref(v___x_579_);
v___x_581_ = l_mkPanicMessageWithDecl(v___x_566_, v___x_567_, v___x_568_, v___x_569_, v___x_580_);
lean_dec_ref(v___x_580_);
v___x_582_ = l_panic___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__1(v___x_581_);
v___y_542_ = v_byteOffset_563_;
v___y_543_ = v___x_582_;
goto v___jp_541_;
}
else
{
v___y_542_ = v_byteOffset_563_;
v___y_543_ = v_position_520_;
goto v___jp_541_;
}
}
else
{
lean_object* v___x_583_; lean_object* v___x_584_; lean_object* v___x_585_; 
v___x_583_ = lean_nat_to_int(v_position_520_);
v___x_584_ = lean_int_add(v___x_583_, v_byteOffset_563_);
lean_dec(v___x_583_);
v___x_585_ = l_Int_toNat(v___x_584_);
lean_dec(v___x_584_);
v___y_542_ = v_byteOffset_563_;
v___y_543_ = v___x_585_;
goto v___jp_541_;
}
}
else
{
lean_object* v___x_586_; 
lean_del_object(v___x_528_);
lean_dec(v_tooltip_x3f_524_);
lean_dec_ref(v_textEdits_523_);
lean_dec(v_kind_x3f_522_);
lean_dec_ref(v_label_521_);
lean_dec(v_position_520_);
v___x_586_ = lean_box(0);
return v___x_586_;
}
}
v___jp_587_:
{
uint8_t v___x_589_; uint8_t v___x_590_; 
v___x_589_ = 1;
v___x_590_ = l_Lean_Syntax_Range_contains(v_range_518_, v_position_520_, v___x_589_);
if (v___x_590_ == 0)
{
lean_object* v___x_591_; lean_object* v___x_592_; uint8_t v___x_593_; 
v___x_591_ = lean_unsigned_to_nat(0u);
v___x_592_ = lean_array_get_size(v_textEdits_523_);
v___x_593_ = lean_nat_dec_lt(v___x_591_, v___x_592_);
if (v___x_593_ == 0)
{
v___y_556_ = v___y_588_;
goto v___jp_555_;
}
else
{
if (v___x_593_ == 0)
{
v___y_556_ = v___y_588_;
goto v___jp_555_;
}
else
{
size_t v___x_594_; size_t v___x_595_; uint8_t v___x_596_; 
v___x_594_ = ((size_t)0ULL);
v___x_595_ = lean_usize_of_nat(v___x_592_);
v___x_596_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__4(v_range_518_, v___x_590_, v_textEdits_523_, v___x_594_, v___x_595_);
if (v___x_596_ == 0)
{
v___y_556_ = v___y_588_;
goto v___jp_555_;
}
else
{
lean_object* v___x_597_; 
lean_del_object(v___x_528_);
lean_dec(v_tooltip_x3f_524_);
lean_dec_ref(v_textEdits_523_);
lean_dec(v_kind_x3f_522_);
lean_dec_ref(v_label_521_);
lean_dec(v_position_520_);
v___x_597_ = lean_box(0);
return v___x_597_;
}
}
}
}
else
{
lean_object* v___x_598_; 
lean_del_object(v___x_528_);
lean_dec(v_tooltip_x3f_524_);
lean_dec_ref(v_textEdits_523_);
lean_dec(v_kind_x3f_522_);
lean_dec_ref(v_label_521_);
lean_dec(v_position_520_);
v___x_598_ = lean_box(0);
return v___x_598_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_applyEditToHint_x3f___boxed(lean_object* v_hintMod_608_, lean_object* v_ihi_609_, lean_object* v_range_610_, lean_object* v_newText_611_){
_start:
{
lean_object* v_res_612_; 
v_res_612_ = l_Lean_Server_FileWorker_applyEditToHint_x3f(v_hintMod_608_, v_ihi_609_, v_range_610_, v_newText_611_);
lean_dec_ref(v_newText_611_);
lean_dec_ref(v_range_610_);
lean_dec(v_hintMod_608_);
return v_res_612_;
}
}
static lean_object* _init_l_panic___at___00Lean_Server_FileWorker_handleInlayHints_spec__0___closed__0(void){
_start:
{
lean_object* v___x_641_; lean_object* v___x_642_; 
v___x_641_ = l_Lean_Server_instInhabitedRequestError_default;
v___x_642_ = lean_alloc_closure((void*)(l_instInhabitedEIO___aux__1___boxed), 4, 3);
lean_closure_set(v___x_642_, 0, lean_box(0));
lean_closure_set(v___x_642_, 1, lean_box(0));
lean_closure_set(v___x_642_, 2, v___x_641_);
return v___x_642_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Server_FileWorker_handleInlayHints_spec__0(lean_object* v_msg_643_, lean_object* v___y_644_){
_start:
{
lean_object* v___x_646_; lean_object* v___f_647_; lean_object* v___x_12765__overap_648_; lean_object* v___x_649_; 
v___x_646_ = lean_obj_once(&l_panic___at___00Lean_Server_FileWorker_handleInlayHints_spec__0___closed__0, &l_panic___at___00Lean_Server_FileWorker_handleInlayHints_spec__0___closed__0_once, _init_l_panic___at___00Lean_Server_FileWorker_handleInlayHints_spec__0___closed__0);
v___f_647_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_647_, 0, v___x_646_);
v___x_12765__overap_648_ = lean_panic_fn_borrowed(v___f_647_, v_msg_643_);
lean_dec_ref(v___f_647_);
lean_inc_ref(v___y_644_);
v___x_649_ = lean_apply_2(v___x_12765__overap_648_, v___y_644_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_649_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_649_);
lean_dec_ref(v___x_649_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Server_FileWorker_handleInlayHints_spec__0___boxed(lean_object* v_msg_650_, lean_object* v___y_651_, lean_object* v___y_652_){
_start:
{
lean_object* v_res_653_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_Server_FileWorker_handleInlayHints_spec__0(v_msg_650_, v___y_651_);
v_res_653_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_653_, 0, _res.v0);
}
lean_dec_ref(v___y_651_);
return v_res_653_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_FileWorker_handleInlayHints_spec__5(lean_object* v___x_654_, uint8_t v_val_655_, lean_object* v_as_656_, size_t v_i_657_, size_t v_stop_658_, lean_object* v_b_659_){
_start:
{
lean_object* v___y_661_; uint8_t v___x_665_; 
v___x_665_ = lean_usize_dec_eq(v_i_657_, v_stop_658_);
if (v___x_665_ == 0)
{
lean_object* v___x_666_; lean_object* v_position_667_; uint8_t v___x_668_; 
v___x_666_ = lean_array_uget_borrowed(v_as_656_, v_i_657_);
v_position_667_ = lean_ctor_get(v___x_666_, 0);
v___x_668_ = l_Lean_Syntax_Range_contains(v___x_654_, v_position_667_, v_val_655_);
if (v___x_668_ == 0)
{
lean_object* v___x_669_; 
lean_inc(v___x_666_);
v___x_669_ = lean_array_push(v_b_659_, v___x_666_);
v___y_661_ = v___x_669_;
goto v___jp_660_;
}
else
{
v___y_661_ = v_b_659_;
goto v___jp_660_;
}
}
else
{
return v_b_659_;
}
v___jp_660_:
{
size_t v___x_662_; size_t v___x_663_; 
v___x_662_ = ((size_t)1ULL);
v___x_663_ = lean_usize_add(v_i_657_, v___x_662_);
v_i_657_ = v___x_663_;
v_b_659_ = v___y_661_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_FileWorker_handleInlayHints_spec__5___boxed(lean_object* v___x_670_, lean_object* v_val_671_, lean_object* v_as_672_, lean_object* v_i_673_, lean_object* v_stop_674_, lean_object* v_b_675_){
_start:
{
uint8_t v_val_15191__boxed_676_; size_t v_i_boxed_677_; size_t v_stop_boxed_678_; lean_object* v_res_679_; 
v_val_15191__boxed_676_ = lean_unbox(v_val_671_);
v_i_boxed_677_ = lean_unbox_usize(v_i_673_);
lean_dec(v_i_673_);
v_stop_boxed_678_ = lean_unbox_usize(v_stop_674_);
lean_dec(v_stop_674_);
v_res_679_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_FileWorker_handleInlayHints_spec__5(v___x_670_, v_val_15191__boxed_676_, v_as_672_, v_i_boxed_677_, v_stop_boxed_678_, v_b_675_);
lean_dec_ref(v_as_672_);
lean_dec_ref(v___x_670_);
return v_res_679_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_FileWorker_handleInlayHints_spec__4(lean_object* v___x_680_, lean_object* v_as_681_, size_t v_i_682_, size_t v_stop_683_, lean_object* v_b_684_){
_start:
{
lean_object* v___y_686_; uint8_t v___x_690_; 
v___x_690_ = lean_usize_dec_eq(v_i_682_, v_stop_683_);
if (v___x_690_ == 0)
{
lean_object* v___x_691_; lean_object* v_position_692_; uint8_t v___x_693_; uint8_t v___x_694_; 
v___x_691_ = lean_array_uget_borrowed(v_as_681_, v_i_682_);
v_position_692_ = lean_ctor_get(v___x_691_, 0);
v___x_693_ = 1;
v___x_694_ = l_Lean_Syntax_Range_contains(v___x_680_, v_position_692_, v___x_693_);
if (v___x_694_ == 0)
{
v___y_686_ = v_b_684_;
goto v___jp_685_;
}
else
{
lean_object* v___x_695_; 
lean_inc(v___x_691_);
v___x_695_ = lean_array_push(v_b_684_, v___x_691_);
v___y_686_ = v___x_695_;
goto v___jp_685_;
}
}
else
{
return v_b_684_;
}
v___jp_685_:
{
size_t v___x_687_; size_t v___x_688_; 
v___x_687_ = ((size_t)1ULL);
v___x_688_ = lean_usize_add(v_i_682_, v___x_687_);
v_i_682_ = v___x_688_;
v_b_684_ = v___y_686_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_FileWorker_handleInlayHints_spec__4___boxed(lean_object* v___x_696_, lean_object* v_as_697_, lean_object* v_i_698_, lean_object* v_stop_699_, lean_object* v_b_700_){
_start:
{
size_t v_i_boxed_701_; size_t v_stop_boxed_702_; lean_object* v_res_703_; 
v_i_boxed_701_ = lean_unbox_usize(v_i_698_);
lean_dec(v_i_698_);
v_stop_boxed_702_ = lean_unbox_usize(v_stop_699_);
lean_dec(v_stop_699_);
v_res_703_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_FileWorker_handleInlayHints_spec__4(v___x_696_, v_as_697_, v_i_boxed_701_, v_stop_boxed_702_, v_b_700_);
lean_dec_ref(v_as_697_);
lean_dec_ref(v___x_696_);
return v_res_703_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_handleInlayHints_spec__3___redArg(lean_object* v___x_704_, size_t v_sz_705_, size_t v_i_706_, lean_object* v_bs_707_){
_start:
{
uint8_t v___x_709_; 
v___x_709_ = lean_usize_dec_lt(v_i_706_, v_sz_705_);
if (v___x_709_ == 0)
{
uint8_t v_tag_710_; 
lean_dec_ref(v___x_704_);
v_tag_710_ = 0;
struct lean_results_1 _res = {v_bs_707_, v_tag_710_};
return _res;
}
else
{
lean_object* v_v_711_; lean_object* v___x_712_; lean_object* v_bs_x27_713_; lean_object* v___y_714_; uint8_t v___y_715_; 
v_v_711_ = lean_array_uget(v_bs_707_, v_i_706_);
v___x_712_ = lean_unsigned_to_nat(0u);
v_bs_x27_713_ = lean_array_uset(v_bs_707_, v_i_706_, v___x_712_);
lean_inc_ref(v___x_704_);
{
struct lean_results_1 _res = l_Lean_Elab_InlayHintInfo_toLspInlayHint(v___x_704_, v_v_711_);
v___y_714_ = _res.v0;
v___y_715_ = _res.v1;
}
if (v___y_715_ == 0)
{
size_t v___x_716_; size_t v___x_717_; lean_object* v___x_718_; 
v___x_716_ = ((size_t)1ULL);
v___x_717_ = lean_usize_add(v_i_706_, v___x_716_);
v___x_718_ = lean_array_uset(v_bs_x27_713_, v_i_706_, v___y_714_);
v_i_706_ = v___x_717_;
v_bs_707_ = v___x_718_;
goto _start;
}
else
{
lean_object* v___x_721_; uint8_t v_tag_722_; 
lean_dec_ref(v_bs_x27_713_);
lean_dec_ref(v___x_704_);
v___x_721_ = l_Lean_Server_RequestError_ofIoError(v___y_714_);
v_tag_722_ = 1;
struct lean_results_1 _res = {v___x_721_, v_tag_722_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_handleInlayHints_spec__3___redArg___boxed(lean_object* v___x_723_, lean_object* v_sz_724_, lean_object* v_i_725_, lean_object* v_bs_726_, lean_object* v___y_727_){
_start:
{
size_t v_sz_boxed_728_; size_t v_i_boxed_729_; lean_object* v_res_730_; 
v_sz_boxed_728_ = lean_unbox_usize(v_sz_724_);
lean_dec(v_sz_724_);
v_i_boxed_729_ = lean_unbox_usize(v_i_725_);
lean_dec(v_i_725_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_handleInlayHints_spec__3___redArg(v___x_723_, v_sz_boxed_728_, v_i_boxed_729_, v_bs_726_);
v_res_730_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_730_, 0, _res.v0);
}
return v_res_730_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Server_FileWorker_handleInlayHints_spec__2___redArg___lam__1(uint8_t v___x_731_, lean_object* v_x_732_, lean_object* v_x_733_, lean_object* v_x_734_, lean_object* v___y_735_, lean_object* v___y_736_){
_start:
{
lean_object* v___x_738_; lean_object* v___x_739_; uint8_t v_tag_740_; 
v___x_738_ = lean_box(v___x_731_);
v___x_739_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_739_, 0, v___x_738_);
lean_ctor_set(v___x_739_, 1, v___y_735_);
v_tag_740_ = 0;
struct lean_results_1 _res = {v___x_739_, v_tag_740_};
return _res;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Server_FileWorker_handleInlayHints_spec__2___redArg___lam__1___boxed(lean_object* v___x_741_, lean_object* v_x_742_, lean_object* v_x_743_, lean_object* v_x_744_, lean_object* v___y_745_, lean_object* v___y_746_, lean_object* v___y_747_){
_start:
{
uint8_t v___x_15274__boxed_748_; lean_object* v_res_749_; 
v___x_15274__boxed_748_ = lean_unbox(v___x_741_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Server_FileWorker_handleInlayHints_spec__2___redArg___lam__1(v___x_15274__boxed_748_, v_x_742_, v_x_743_, v_x_744_, v___y_745_, v___y_746_);
v_res_749_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_749_, 0, _res.v0);
}
lean_dec_ref(v___y_746_);
lean_dec_ref(v_x_744_);
lean_dec_ref(v_x_743_);
lean_dec_ref(v_x_742_);
return v_res_749_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Server_FileWorker_handleInlayHints_spec__2___redArg___lam__0(lean_object* v_ci_750_, lean_object* v_i_751_, lean_object* v_x_752_, lean_object* v___y_753_, lean_object* v___y_754_){
_start:
{
if (lean_ptr_tag(v_i_751_) == 10)
{
lean_object* v_i_756_; lean_object* v___x_757_; 
v_i_756_ = lean_ctor_get(v_i_751_, 0);
v___x_757_ = l_Lean_Elab_InlayHint_ofCustomInfo_x3f(v_i_756_);
if (lean_obj_tag(v___x_757_) == 1)
{
lean_object* v_val_758_; lean_object* v_lctx_759_; lean_object* v___x_760_; lean_object* v___y_761_; uint8_t v___y_762_; 
v_val_758_ = lean_ctor_get(v___x_757_, 0);
lean_inc(v_val_758_);
lean_dec_ref_known(v___x_757_, 1);
v_lctx_759_ = lean_ctor_get(v_val_758_, 1);
lean_inc_ref(v_lctx_759_);
v___x_760_ = lean_alloc_closure((void*)(l_Lean_Elab_InlayHint_resolveDeferred___boxed), 6, 1);
lean_closure_set(v___x_760_, 0, v_val_758_);
{
struct lean_results_1 _res = l_Lean_Elab_ContextInfo_runMetaM___redArg(v_ci_750_, v_lctx_759_, v___x_760_);
v___y_761_ = _res.v0;
v___y_762_ = _res.v1;
}
if (v___y_762_ == 0)
{
lean_object* v_toInlayHintInfo_763_; lean_object* v___x_764_; lean_object* v___x_765_; lean_object* v___x_766_; uint8_t v_tag_767_; 
v_toInlayHintInfo_763_ = lean_ctor_get(v___y_761_, 0);
lean_inc_ref(v_toInlayHintInfo_763_);
lean_dec(v___y_761_);
v___x_764_ = lean_box(0);
v___x_765_ = lean_array_push(v___y_753_, v_toInlayHintInfo_763_);
v___x_766_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_766_, 0, v___x_764_);
lean_ctor_set(v___x_766_, 1, v___x_765_);
v_tag_767_ = 0;
struct lean_results_1 _res = {v___x_766_, v_tag_767_};
return _res;
}
else
{
lean_object* v___x_768_; uint8_t v_tag_769_; 
lean_dec_ref(v___y_753_);
v___x_768_ = l_Lean_Server_RequestError_ofIoError(v___y_761_);
v_tag_769_ = 1;
struct lean_results_1 _res = {v___x_768_, v_tag_769_};
return _res;
}
}
else
{
lean_object* v___x_770_; lean_object* v___x_771_; uint8_t v_tag_772_; 
lean_dec(v___x_757_);
lean_dec_ref(v_ci_750_);
v___x_770_ = lean_box(0);
v___x_771_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_771_, 0, v___x_770_);
lean_ctor_set(v___x_771_, 1, v___y_753_);
v_tag_772_ = 0;
struct lean_results_1 _res = {v___x_771_, v_tag_772_};
return _res;
}
}
else
{
lean_object* v___x_773_; lean_object* v___x_774_; uint8_t v_tag_775_; 
lean_dec_ref(v_ci_750_);
v___x_773_ = lean_box(0);
v___x_774_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_774_, 0, v___x_773_);
lean_ctor_set(v___x_774_, 1, v___y_753_);
v_tag_775_ = 0;
struct lean_results_1 _res = {v___x_774_, v_tag_775_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Server_FileWorker_handleInlayHints_spec__2___redArg___lam__0___boxed(lean_object* v_ci_776_, lean_object* v_i_777_, lean_object* v_x_778_, lean_object* v___y_779_, lean_object* v___y_780_, lean_object* v___y_781_){
_start:
{
lean_object* v_res_782_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Server_FileWorker_handleInlayHints_spec__2___redArg___lam__0(v_ci_776_, v_i_777_, v_x_778_, v___y_779_, v___y_780_);
v_res_782_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_782_, 0, _res.v0);
}
lean_dec_ref(v___y_780_);
lean_dec_ref(v_x_778_);
lean_dec_ref(v_i_777_);
return v_res_782_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1_spec__1___closed__0(void){
_start:
{
lean_object* v___x_783_; 
v___x_783_ = l_instMonadEIO___redArg();
return v___x_783_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1_spec__1(lean_object* v_msg_784_, lean_object* v___y_785_, lean_object* v___y_786_){
_start:
{
lean_object* v___x_788_; lean_object* v___x_789_; lean_object* v___f_790_; lean_object* v___f_791_; lean_object* v___f_792_; lean_object* v___f_793_; lean_object* v___x_794_; lean_object* v___x_795_; lean_object* v___x_796_; lean_object* v___x_797_; lean_object* v___x_798_; lean_object* v___x_799_; lean_object* v___x_800_; lean_object* v___x_801_; lean_object* v___x_13447__overap_802_; lean_object* v___x_803_; 
v___x_788_ = lean_obj_once(&l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1_spec__1___closed__0, &l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1_spec__1___closed__0_once, _init_l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1_spec__1___closed__0);
v___x_789_ = l_ReaderT_instMonad___redArg(v___x_788_);
lean_inc_ref_n(v___x_789_, 6);
v___f_790_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_790_, 0, v___x_789_);
v___f_791_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_791_, 0, v___x_789_);
v___f_792_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_792_, 0, v___x_789_);
v___f_793_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_793_, 0, v___x_789_);
v___x_794_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_794_, 0, lean_box(0));
lean_closure_set(v___x_794_, 1, lean_box(0));
lean_closure_set(v___x_794_, 2, v___x_789_);
v___x_795_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_795_, 0, v___x_794_);
lean_ctor_set(v___x_795_, 1, v___f_790_);
v___x_796_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_796_, 0, lean_box(0));
lean_closure_set(v___x_796_, 1, lean_box(0));
lean_closure_set(v___x_796_, 2, v___x_789_);
v___x_797_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_797_, 0, v___x_795_);
lean_ctor_set(v___x_797_, 1, v___x_796_);
lean_ctor_set(v___x_797_, 2, v___f_791_);
lean_ctor_set(v___x_797_, 3, v___f_792_);
lean_ctor_set(v___x_797_, 4, v___f_793_);
v___x_798_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_798_, 0, lean_box(0));
lean_closure_set(v___x_798_, 1, lean_box(0));
lean_closure_set(v___x_798_, 2, v___x_789_);
v___x_799_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_799_, 0, v___x_797_);
lean_ctor_set(v___x_799_, 1, v___x_798_);
v___x_800_ = lean_box(0);
v___x_801_ = l_instInhabitedOfMonad___redArg(v___x_799_, v___x_800_);
v___x_13447__overap_802_ = lean_panic_fn_borrowed(v___x_801_, v_msg_784_);
lean_dec(v___x_801_);
lean_inc_ref(v___y_786_);
v___x_803_ = lean_apply_3(v___x_13447__overap_802_, v___y_785_, v___y_786_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_803_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_803_);
lean_dec_ref(v___x_803_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1_spec__1___boxed(lean_object* v_msg_804_, lean_object* v___y_805_, lean_object* v___y_806_, lean_object* v___y_807_){
_start:
{
lean_object* v_res_808_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1_spec__1(v_msg_804_, v___y_805_, v___y_806_);
v_res_808_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_808_, 0, _res.v0);
}
lean_dec_ref(v___y_806_);
return v_res_808_;
}
}
static lean_object* _init_l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1___closed__3(void){
_start:
{
lean_object* v___x_812_; lean_object* v___x_813_; lean_object* v___x_814_; lean_object* v___x_815_; lean_object* v___x_816_; lean_object* v___x_817_; 
v___x_812_ = ((lean_object*)(l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1___closed__2));
v___x_813_ = lean_unsigned_to_nat(23u);
v___x_814_ = lean_unsigned_to_nat(81u);
v___x_815_ = ((lean_object*)(l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1___closed__1));
v___x_816_ = ((lean_object*)(l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1___closed__0));
v___x_817_ = l_mkPanicMessageWithDecl(v___x_816_, v___x_815_, v___x_814_, v___x_813_, v___x_812_);
return v___x_817_;
}
}
static lean_object* _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1_spec__2_spec__3___closed__0(void){
_start:
{
lean_object* v___x_818_; 
v___x_818_ = l_Lean_instInhabitedPersistentArrayNode_default___redArg();
return v___x_818_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1_spec__2_spec__3_spec__8(lean_object* v_preNode_819_, lean_object* v_postNode_820_, lean_object* v___x_821_, lean_object* v_x_822_, lean_object* v___y_823_, lean_object* v___y_824_){
_start:
{
if (lean_ptr_tag(v_x_822_) == 0)
{
lean_object* v_cs_826_; lean_object* v___x_827_; lean_object* v___x_828_; lean_object* v___x_829_; uint8_t v___x_830_; 
v_cs_826_ = lean_ctor_get(v_x_822_, 0);
v___x_827_ = lean_unsigned_to_nat(0u);
v___x_828_ = lean_array_get_size(v_cs_826_);
v___x_829_ = lean_box(0);
v___x_830_ = lean_nat_dec_lt(v___x_827_, v___x_828_);
if (v___x_830_ == 0)
{
lean_object* v___x_831_; uint8_t v_tag_832_; 
lean_dec(v___x_821_);
lean_dec_ref(v_postNode_820_);
lean_dec_ref(v_preNode_819_);
v___x_831_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_831_, 0, v___x_829_);
lean_ctor_set(v___x_831_, 1, v___y_823_);
v_tag_832_ = 0;
struct lean_results_1 _res = {v___x_831_, v_tag_832_};
return _res;
}
else
{
size_t v___x_833_; size_t v___x_834_; 
v___x_833_ = ((size_t)0ULL);
v___x_834_ = lean_usize_of_nat(v___x_828_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1_spec__2_spec__3_spec__9(v_preNode_819_, v_postNode_820_, v___x_821_, v_cs_826_, v___x_833_, v___x_834_, v___x_829_, v___y_823_, v___y_824_);
}
}
else
{
lean_object* v_vs_837_; lean_object* v___x_838_; lean_object* v___x_839_; lean_object* v___x_840_; uint8_t v___x_841_; 
v_vs_837_ = lean_ctor_get(v_x_822_, 0);
v___x_838_ = lean_unsigned_to_nat(0u);
v___x_839_ = lean_array_get_size(v_vs_837_);
v___x_840_ = lean_box(0);
v___x_841_ = lean_nat_dec_lt(v___x_838_, v___x_839_);
if (v___x_841_ == 0)
{
lean_object* v___x_842_; uint8_t v_tag_843_; 
lean_dec(v___x_821_);
lean_dec_ref(v_postNode_820_);
lean_dec_ref(v_preNode_819_);
v___x_842_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_842_, 0, v___x_840_);
lean_ctor_set(v___x_842_, 1, v___y_823_);
v_tag_843_ = 0;
struct lean_results_1 _res = {v___x_842_, v_tag_843_};
return _res;
}
else
{
size_t v___x_844_; size_t v___x_845_; 
v___x_844_ = ((size_t)0ULL);
v___x_845_ = lean_usize_of_nat(v___x_839_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1_spec__2_spec__4(v_preNode_819_, v_postNode_820_, v___x_821_, v_vs_837_, v___x_844_, v___x_845_, v___x_840_, v___y_823_, v___y_824_);
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1_spec__2_spec__3_spec__9(lean_object* v_preNode_848_, lean_object* v_postNode_849_, lean_object* v___x_850_, lean_object* v_as_851_, size_t v_i_852_, size_t v_stop_853_, lean_object* v_b_854_, lean_object* v___y_855_, lean_object* v___y_856_){
_start:
{
uint8_t v___x_858_; 
v___x_858_ = lean_usize_dec_eq(v_i_852_, v_stop_853_);
if (v___x_858_ == 0)
{
lean_object* v___x_859_; lean_object* v___y_860_; uint8_t v___y_861_; 
v___x_859_ = lean_array_uget_borrowed(v_as_851_, v_i_852_);
lean_inc(v___x_850_);
lean_inc_ref(v_postNode_849_);
lean_inc_ref(v_preNode_848_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1_spec__2_spec__3_spec__8(v_preNode_848_, v_postNode_849_, v___x_850_, v___x_859_, v___y_855_, v___y_856_);
v___y_860_ = _res.v0;
v___y_861_ = _res.v1;
}
if (v___y_861_ == 0)
{
lean_object* v_fst_862_; lean_object* v_snd_863_; size_t v___x_864_; size_t v___x_865_; 
v_fst_862_ = lean_ctor_get(v___y_860_, 0);
lean_inc(v_fst_862_);
v_snd_863_ = lean_ctor_get(v___y_860_, 1);
lean_inc(v_snd_863_);
lean_dec(v___y_860_);
v___x_864_ = ((size_t)1ULL);
v___x_865_ = lean_usize_add(v_i_852_, v___x_864_);
v_i_852_ = v___x_865_;
v_b_854_ = v_fst_862_;
v___y_855_ = v_snd_863_;
goto _start;
}
else
{
lean_dec(v___x_850_);
lean_dec_ref(v_postNode_849_);
lean_dec_ref(v_preNode_848_);
struct lean_results_1 _res = {v___y_860_, v___y_861_};
return _res;
}
}
else
{
lean_object* v___x_868_; uint8_t v_tag_869_; 
lean_dec(v___x_850_);
lean_dec_ref(v_postNode_849_);
lean_dec_ref(v_preNode_848_);
v___x_868_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_868_, 0, v_b_854_);
lean_ctor_set(v___x_868_, 1, v___y_855_);
v_tag_869_ = 0;
struct lean_results_1 _res = {v___x_868_, v_tag_869_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1_spec__2_spec__3(lean_object* v_preNode_870_, lean_object* v_postNode_871_, lean_object* v___x_872_, lean_object* v_x_873_, size_t v_x_874_, size_t v_x_875_, lean_object* v___y_876_, lean_object* v___y_877_){
_start:
{
if (lean_ptr_tag(v_x_873_) == 0)
{
lean_object* v_cs_879_; lean_object* v___x_880_; size_t v___x_881_; lean_object* v_j_882_; lean_object* v___x_883_; size_t v___x_884_; size_t v___x_885_; size_t v___x_886_; size_t v___x_887_; size_t v___x_888_; size_t v___x_889_; lean_object* v___y_890_; uint8_t v___y_891_; 
v_cs_879_ = lean_ctor_get(v_x_873_, 0);
v___x_880_ = lean_obj_once(&l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1_spec__2_spec__3___closed__0, &l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1_spec__2_spec__3___closed__0_once, _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1_spec__2_spec__3___closed__0);
v___x_881_ = lean_usize_shift_right(v_x_874_, v_x_875_);
v_j_882_ = lean_usize_to_nat(v___x_881_);
v___x_883_ = lean_array_get_borrowed(v___x_880_, v_cs_879_, v_j_882_);
v___x_884_ = ((size_t)1ULL);
v___x_885_ = lean_usize_shift_left(v___x_884_, v_x_875_);
v___x_886_ = lean_usize_sub(v___x_885_, v___x_884_);
v___x_887_ = lean_usize_land(v_x_874_, v___x_886_);
v___x_888_ = ((size_t)5ULL);
v___x_889_ = lean_usize_sub(v_x_875_, v___x_888_);
lean_inc(v___x_872_);
lean_inc_ref(v_postNode_871_);
lean_inc_ref(v_preNode_870_);
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1_spec__2_spec__3(v_preNode_870_, v_postNode_871_, v___x_872_, v___x_883_, v___x_887_, v___x_889_, v___y_876_, v___y_877_);
v___y_890_ = _res.v0;
v___y_891_ = _res.v1;
}
if (v___y_891_ == 0)
{
lean_object* v_snd_892_; lean_object* v___x_894_; uint8_t v_isShared_895_; uint8_t v_isSharedCheck_909_; 
v_snd_892_ = lean_ctor_get(v___y_890_, 1);
v_isSharedCheck_909_ = !lean_is_exclusive(v___y_890_);
if (v_isSharedCheck_909_ == 0)
{
lean_object* v_unused_910_; 
v_unused_910_ = lean_ctor_get(v___y_890_, 0);
lean_dec(v_unused_910_);
v___x_894_ = v___y_890_;
v_isShared_895_ = v_isSharedCheck_909_;
goto v_resetjp_893_;
}
else
{
lean_inc(v_snd_892_);
lean_dec(v___y_890_);
v___x_894_ = lean_box(0);
v_isShared_895_ = v_isSharedCheck_909_;
goto v_resetjp_893_;
}
v_resetjp_893_:
{
lean_object* v___x_896_; lean_object* v___x_897_; lean_object* v___x_898_; lean_object* v___x_899_; uint8_t v___x_900_; 
v___x_896_ = lean_unsigned_to_nat(1u);
v___x_897_ = lean_nat_add(v_j_882_, v___x_896_);
lean_dec(v_j_882_);
v___x_898_ = lean_array_get_size(v_cs_879_);
v___x_899_ = lean_box(0);
v___x_900_ = lean_nat_dec_lt(v___x_897_, v___x_898_);
if (v___x_900_ == 0)
{
lean_object* v___x_902_; 
lean_dec(v___x_897_);
lean_dec(v___x_872_);
lean_dec_ref(v_postNode_871_);
lean_dec_ref(v_preNode_870_);
if (v_isShared_895_ == 0)
{
lean_ctor_set(v___x_894_, 0, v___x_899_);
v___x_902_ = v___x_894_;
goto v_reusejp_901_;
}
else
{
lean_object* v_reuseFailAlloc_904_; 
v_reuseFailAlloc_904_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_904_, 0, v___x_899_);
lean_ctor_set(v_reuseFailAlloc_904_, 1, v_snd_892_);
v___x_902_ = v_reuseFailAlloc_904_;
goto v_reusejp_901_;
}
v_reusejp_901_:
{
uint8_t v_tag_903_; 
v_tag_903_ = 0;
struct lean_results_1 _res = {v___x_902_, v_tag_903_};
return _res;
}
}
else
{
size_t v___x_905_; size_t v___x_906_; 
lean_del_object(v___x_894_);
v___x_905_ = lean_usize_of_nat(v___x_897_);
lean_dec(v___x_897_);
v___x_906_ = lean_usize_of_nat(v___x_898_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1_spec__2_spec__3_spec__9(v_preNode_870_, v_postNode_871_, v___x_872_, v_cs_879_, v___x_905_, v___x_906_, v___x_899_, v_snd_892_, v___y_877_);
}
}
}
else
{
lean_dec(v_j_882_);
lean_dec(v___x_872_);
lean_dec_ref(v_postNode_871_);
lean_dec_ref(v_preNode_870_);
struct lean_results_1 _res = {v___y_890_, v___y_891_};
return _res;
}
}
else
{
lean_object* v_vs_911_; lean_object* v___x_912_; lean_object* v___x_913_; lean_object* v___x_914_; uint8_t v___x_915_; 
v_vs_911_ = lean_ctor_get(v_x_873_, 0);
v___x_912_ = lean_usize_to_nat(v_x_874_);
v___x_913_ = lean_array_get_size(v_vs_911_);
v___x_914_ = lean_box(0);
v___x_915_ = lean_nat_dec_lt(v___x_912_, v___x_913_);
if (v___x_915_ == 0)
{
lean_object* v___x_916_; uint8_t v_tag_917_; 
lean_dec(v___x_912_);
lean_dec(v___x_872_);
lean_dec_ref(v_postNode_871_);
lean_dec_ref(v_preNode_870_);
v___x_916_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_916_, 0, v___x_914_);
lean_ctor_set(v___x_916_, 1, v___y_876_);
v_tag_917_ = 0;
struct lean_results_1 _res = {v___x_916_, v_tag_917_};
return _res;
}
else
{
size_t v___x_918_; size_t v___x_919_; 
v___x_918_ = lean_usize_of_nat(v___x_912_);
lean_dec(v___x_912_);
v___x_919_ = lean_usize_of_nat(v___x_913_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1_spec__2_spec__4(v_preNode_870_, v_postNode_871_, v___x_872_, v_vs_911_, v___x_918_, v___x_919_, v___x_914_, v___y_876_, v___y_877_);
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1_spec__2_spec__5(lean_object* v_preNode_922_, lean_object* v_postNode_923_, lean_object* v___x_924_, lean_object* v_t_925_, lean_object* v___y_926_, lean_object* v___y_927_){
_start:
{
lean_object* v_root_929_; lean_object* v_tail_930_; lean_object* v___y_931_; uint8_t v___y_932_; 
v_root_929_ = lean_ctor_get(v_t_925_, 0);
v_tail_930_ = lean_ctor_get(v_t_925_, 1);
lean_inc(v___x_924_);
lean_inc_ref(v_postNode_923_);
lean_inc_ref(v_preNode_922_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1_spec__2_spec__3_spec__8(v_preNode_922_, v_postNode_923_, v___x_924_, v_root_929_, v___y_926_, v___y_927_);
v___y_931_ = _res.v0;
v___y_932_ = _res.v1;
}
if (v___y_932_ == 0)
{
lean_object* v_snd_933_; lean_object* v___x_935_; uint8_t v_isShared_936_; uint8_t v_isSharedCheck_949_; 
v_snd_933_ = lean_ctor_get(v___y_931_, 1);
v_isSharedCheck_949_ = !lean_is_exclusive(v___y_931_);
if (v_isSharedCheck_949_ == 0)
{
lean_object* v_unused_950_; 
v_unused_950_ = lean_ctor_get(v___y_931_, 0);
lean_dec(v_unused_950_);
v___x_935_ = v___y_931_;
v_isShared_936_ = v_isSharedCheck_949_;
goto v_resetjp_934_;
}
else
{
lean_inc(v_snd_933_);
lean_dec(v___y_931_);
v___x_935_ = lean_box(0);
v_isShared_936_ = v_isSharedCheck_949_;
goto v_resetjp_934_;
}
v_resetjp_934_:
{
lean_object* v___x_937_; lean_object* v___x_938_; lean_object* v___x_939_; uint8_t v___x_940_; 
v___x_937_ = lean_unsigned_to_nat(0u);
v___x_938_ = lean_array_get_size(v_tail_930_);
v___x_939_ = lean_box(0);
v___x_940_ = lean_nat_dec_lt(v___x_937_, v___x_938_);
if (v___x_940_ == 0)
{
lean_object* v___x_942_; 
lean_dec(v___x_924_);
lean_dec_ref(v_postNode_923_);
lean_dec_ref(v_preNode_922_);
if (v_isShared_936_ == 0)
{
lean_ctor_set(v___x_935_, 0, v___x_939_);
v___x_942_ = v___x_935_;
goto v_reusejp_941_;
}
else
{
lean_object* v_reuseFailAlloc_944_; 
v_reuseFailAlloc_944_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_944_, 0, v___x_939_);
lean_ctor_set(v_reuseFailAlloc_944_, 1, v_snd_933_);
v___x_942_ = v_reuseFailAlloc_944_;
goto v_reusejp_941_;
}
v_reusejp_941_:
{
uint8_t v_tag_943_; 
v_tag_943_ = 0;
struct lean_results_1 _res = {v___x_942_, v_tag_943_};
return _res;
}
}
else
{
size_t v___x_945_; size_t v___x_946_; 
lean_del_object(v___x_935_);
v___x_945_ = ((size_t)0ULL);
v___x_946_ = lean_usize_of_nat(v___x_938_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1_spec__2_spec__4(v_preNode_922_, v_postNode_923_, v___x_924_, v_tail_930_, v___x_945_, v___x_946_, v___x_939_, v_snd_933_, v___y_927_);
}
}
}
else
{
lean_dec(v___x_924_);
lean_dec_ref(v_postNode_923_);
lean_dec_ref(v_preNode_922_);
struct lean_results_1 _res = {v___y_931_, v___y_932_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1_spec__2(lean_object* v_preNode_951_, lean_object* v_postNode_952_, lean_object* v___x_953_, lean_object* v_t_954_, lean_object* v_start_955_, lean_object* v___y_956_, lean_object* v___y_957_){
_start:
{
lean_object* v___x_959_; uint8_t v___x_960_; 
v___x_959_ = lean_unsigned_to_nat(0u);
v___x_960_ = lean_nat_dec_eq(v_start_955_, v___x_959_);
if (v___x_960_ == 0)
{
lean_object* v_root_961_; lean_object* v_tail_962_; size_t v_shift_963_; lean_object* v_tailOff_964_; uint8_t v___x_965_; 
v_root_961_ = lean_ctor_get(v_t_954_, 0);
v_tail_962_ = lean_ctor_get(v_t_954_, 1);
v_shift_963_ = lean_ctor_get_usize(v_t_954_, 4);
v_tailOff_964_ = lean_ctor_get(v_t_954_, 3);
v___x_965_ = lean_nat_dec_le(v_tailOff_964_, v_start_955_);
if (v___x_965_ == 0)
{
size_t v___x_966_; lean_object* v___y_967_; uint8_t v___y_968_; 
v___x_966_ = lean_usize_of_nat(v_start_955_);
lean_inc(v___x_953_);
lean_inc_ref(v_postNode_952_);
lean_inc_ref(v_preNode_951_);
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1_spec__2_spec__3(v_preNode_951_, v_postNode_952_, v___x_953_, v_root_961_, v___x_966_, v_shift_963_, v___y_956_, v___y_957_);
v___y_967_ = _res.v0;
v___y_968_ = _res.v1;
}
if (v___y_968_ == 0)
{
lean_object* v_snd_969_; lean_object* v___x_971_; uint8_t v_isShared_972_; uint8_t v_isSharedCheck_984_; 
v_snd_969_ = lean_ctor_get(v___y_967_, 1);
v_isSharedCheck_984_ = !lean_is_exclusive(v___y_967_);
if (v_isSharedCheck_984_ == 0)
{
lean_object* v_unused_985_; 
v_unused_985_ = lean_ctor_get(v___y_967_, 0);
lean_dec(v_unused_985_);
v___x_971_ = v___y_967_;
v_isShared_972_ = v_isSharedCheck_984_;
goto v_resetjp_970_;
}
else
{
lean_inc(v_snd_969_);
lean_dec(v___y_967_);
v___x_971_ = lean_box(0);
v_isShared_972_ = v_isSharedCheck_984_;
goto v_resetjp_970_;
}
v_resetjp_970_:
{
lean_object* v___x_973_; lean_object* v___x_974_; uint8_t v___x_975_; 
v___x_973_ = lean_array_get_size(v_tail_962_);
v___x_974_ = lean_box(0);
v___x_975_ = lean_nat_dec_lt(v___x_959_, v___x_973_);
if (v___x_975_ == 0)
{
lean_object* v___x_977_; 
lean_dec(v___x_953_);
lean_dec_ref(v_postNode_952_);
lean_dec_ref(v_preNode_951_);
if (v_isShared_972_ == 0)
{
lean_ctor_set(v___x_971_, 0, v___x_974_);
v___x_977_ = v___x_971_;
goto v_reusejp_976_;
}
else
{
lean_object* v_reuseFailAlloc_979_; 
v_reuseFailAlloc_979_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_979_, 0, v___x_974_);
lean_ctor_set(v_reuseFailAlloc_979_, 1, v_snd_969_);
v___x_977_ = v_reuseFailAlloc_979_;
goto v_reusejp_976_;
}
v_reusejp_976_:
{
uint8_t v_tag_978_; 
v_tag_978_ = 0;
struct lean_results_1 _res = {v___x_977_, v_tag_978_};
return _res;
}
}
else
{
size_t v___x_980_; size_t v___x_981_; 
lean_del_object(v___x_971_);
v___x_980_ = ((size_t)0ULL);
v___x_981_ = lean_usize_of_nat(v___x_973_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1_spec__2_spec__4(v_preNode_951_, v_postNode_952_, v___x_953_, v_tail_962_, v___x_980_, v___x_981_, v___x_974_, v_snd_969_, v___y_957_);
}
}
}
else
{
lean_dec(v___x_953_);
lean_dec_ref(v_postNode_952_);
lean_dec_ref(v_preNode_951_);
struct lean_results_1 _res = {v___y_967_, v___y_968_};
return _res;
}
}
else
{
lean_object* v___x_986_; lean_object* v___x_987_; lean_object* v___x_988_; uint8_t v___x_989_; 
v___x_986_ = lean_nat_sub(v_start_955_, v_tailOff_964_);
v___x_987_ = lean_array_get_size(v_tail_962_);
v___x_988_ = lean_box(0);
v___x_989_ = lean_nat_dec_lt(v___x_986_, v___x_987_);
if (v___x_989_ == 0)
{
lean_object* v___x_990_; uint8_t v_tag_991_; 
lean_dec(v___x_986_);
lean_dec(v___x_953_);
lean_dec_ref(v_postNode_952_);
lean_dec_ref(v_preNode_951_);
v___x_990_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_990_, 0, v___x_988_);
lean_ctor_set(v___x_990_, 1, v___y_956_);
v_tag_991_ = 0;
struct lean_results_1 _res = {v___x_990_, v_tag_991_};
return _res;
}
else
{
size_t v___x_992_; size_t v___x_993_; 
v___x_992_ = lean_usize_of_nat(v___x_986_);
lean_dec(v___x_986_);
v___x_993_ = lean_usize_of_nat(v___x_987_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1_spec__2_spec__4(v_preNode_951_, v_postNode_952_, v___x_953_, v_tail_962_, v___x_992_, v___x_993_, v___x_988_, v___y_956_, v___y_957_);
}
}
}
else
{
return l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1_spec__2_spec__5(v_preNode_951_, v_postNode_952_, v___x_953_, v_t_954_, v___y_956_, v___y_957_);
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1(lean_object* v_preNode_998_, lean_object* v_postNode_999_, lean_object* v_a_1000_, lean_object* v_a_1001_, lean_object* v___y_1002_, lean_object* v___y_1003_){
_start:
{
switch(lean_ptr_tag(v_a_1001_))
{
case 0:
{
lean_object* v_i_1005_; lean_object* v_t_1006_; lean_object* v___x_1007_; 
v_i_1005_ = lean_ctor_get(v_a_1001_, 0);
lean_inc_ref(v_i_1005_);
v_t_1006_ = lean_ctor_get(v_a_1001_, 1);
lean_inc_ref(v_t_1006_);
lean_dec_ref_known(v_a_1001_, 2);
v___x_1007_ = l_Lean_Elab_PartialContextInfo_mergeIntoOuter_x3f(v_i_1005_, v_a_1000_);
v_a_1000_ = v___x_1007_;
v_a_1001_ = v_t_1006_;
goto _start;
}
case 1:
{
if (!lean_is_scalar(v_a_1000_))
{
lean_object* v_i_1013_; lean_object* v_children_1014_; lean_object* v_val_1015_; lean_object* v___x_1016_; 
v_i_1013_ = lean_ctor_get(v_a_1001_, 0);
lean_inc_ref_n(v_i_1013_, 2);
v_children_1014_ = lean_ctor_get(v_a_1001_, 1);
lean_inc_ref_n(v_children_1014_, 2);
lean_dec_ref_known(v_a_1001_, 2);
v_val_1015_ = lean_ctor_get(v_a_1000_, 0);
lean_inc_n(v_val_1015_, 2);
lean_inc_ref(v_preNode_998_);
lean_inc_ref(v___y_1003_);
v___x_1016_ = lean_apply_6(v_preNode_998_, v_val_1015_, v_i_1013_, v_children_1014_, v___y_1002_, v___y_1003_, lean_box(0));
if (lean_ptr_tag(v___x_1016_) == 0)
{
lean_object* v_a_1017_; lean_object* v_fst_1018_; uint8_t v___x_1019_; 
v_a_1017_ = lean_ctor_get(v___x_1016_, 0);
lean_inc(v_a_1017_);
lean_dec_ref_known(v___x_1016_, 1);
v_fst_1018_ = lean_ctor_get(v_a_1017_, 0);
v___x_1019_ = lean_unbox(v_fst_1018_);
if (v___x_1019_ == 0)
{
lean_object* v_snd_1020_; lean_object* v___x_1021_; 
lean_dec_ref_known(v_a_1000_, 1);
lean_dec_ref(v_preNode_998_);
v_snd_1020_ = lean_ctor_get(v_a_1017_, 1);
lean_inc(v_snd_1020_);
lean_dec(v_a_1017_);
lean_inc_ref(v___y_1003_);
v___x_1021_ = lean_apply_6(v_postNode_999_, v_val_1015_, v_i_1013_, v_children_1014_, v_snd_1020_, v___y_1003_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1021_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1021_);
lean_dec_ref(v___x_1021_);
return _res;
}
else
{
lean_object* v_snd_1022_; lean_object* v___x_1023_; lean_object* v___x_1024_; lean_object* v___y_1025_; uint8_t v___y_1026_; 
v_snd_1022_ = lean_ctor_get(v_a_1017_, 1);
lean_inc(v_snd_1022_);
lean_dec(v_a_1017_);
v___x_1023_ = l_Lean_Elab_Info_updateContext_x3f(v_a_1000_, v_i_1013_);
v___x_1024_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_postNode_999_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1_spec__2(v_preNode_998_, v_postNode_999_, v___x_1023_, v_children_1014_, v___x_1024_, v_snd_1022_, v___y_1003_);
v___y_1025_ = _res.v0;
v___y_1026_ = _res.v1;
}
if (v___y_1026_ == 0)
{
lean_object* v_snd_1027_; lean_object* v___x_1028_; 
v_snd_1027_ = lean_ctor_get(v___y_1025_, 1);
lean_inc(v_snd_1027_);
lean_dec(v___y_1025_);
lean_inc_ref(v___y_1003_);
v___x_1028_ = lean_apply_6(v_postNode_999_, v_val_1015_, v_i_1013_, v_children_1014_, v_snd_1027_, v___y_1003_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1028_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1028_);
lean_dec_ref(v___x_1028_);
return _res;
}
else
{
lean_dec(v_val_1015_);
lean_dec_ref(v_children_1014_);
lean_dec_ref(v_i_1013_);
lean_dec_ref(v_postNode_999_);
struct lean_results_1 _res = {v___y_1025_, v___y_1026_};
return _res;
}
}
}
else
{
lean_object* v_a_1029_; uint8_t v_tag_1030_; 
lean_dec(v_val_1015_);
lean_dec_ref(v_children_1014_);
lean_dec_ref_known(v_a_1000_, 1);
lean_dec_ref(v_i_1013_);
lean_dec_ref(v_postNode_999_);
lean_dec_ref(v_preNode_998_);
v_a_1029_ = lean_ctor_get(v___x_1016_, 0);
lean_inc(v_a_1029_);
lean_dec_ref_known(v___x_1016_, 1);
v_tag_1030_ = 1;
struct lean_results_1 _res = {v_a_1029_, v_tag_1030_};
return _res;
}
}
else
{
lean_object* v___x_1010_; 
lean_dec_ref_known(v_a_1001_, 2);
lean_dec_ref(v_postNode_999_);
lean_dec_ref(v_preNode_998_);
v___x_1010_ = lean_obj_once(&l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1___closed__3, &l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1___closed__3_once, _init_l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1___closed__3);
return l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1_spec__1(v___x_1010_, v___y_1002_, v___y_1003_);
}
}
case 2:
{
lean_object* v___x_1031_; lean_object* v___x_1032_; uint8_t v_tag_1033_; 
lean_dec_ref_known(v_a_1001_, 1);
lean_dec(v_a_1000_);
lean_dec_ref(v_postNode_999_);
lean_dec_ref(v_preNode_998_);
v___x_1031_ = lean_box(0);
v___x_1032_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1032_, 0, v___x_1031_);
lean_ctor_set(v___x_1032_, 1, v___y_1002_);
v_tag_1033_ = 0;
struct lean_results_1 _res = {v___x_1032_, v_tag_1033_};
return _res;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1_spec__2_spec__4(lean_object* v_preNode_1034_, lean_object* v_postNode_1035_, lean_object* v___x_1036_, lean_object* v_as_1037_, size_t v_i_1038_, size_t v_stop_1039_, lean_object* v_b_1040_, lean_object* v___y_1041_, lean_object* v___y_1042_){
_start:
{
uint8_t v___x_1044_; 
v___x_1044_ = lean_usize_dec_eq(v_i_1038_, v_stop_1039_);
if (v___x_1044_ == 0)
{
lean_object* v___x_1045_; lean_object* v___y_1046_; uint8_t v___y_1047_; 
v___x_1045_ = lean_array_uget_borrowed(v_as_1037_, v_i_1038_);
lean_inc(v___x_1045_);
lean_inc(v___x_1036_);
lean_inc_ref(v_postNode_1035_);
lean_inc_ref(v_preNode_1034_);
{
struct lean_results_1 _res = l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1(v_preNode_1034_, v_postNode_1035_, v___x_1036_, v___x_1045_, v___y_1041_, v___y_1042_);
v___y_1046_ = _res.v0;
v___y_1047_ = _res.v1;
}
if (v___y_1047_ == 0)
{
lean_object* v_fst_1048_; lean_object* v_snd_1049_; size_t v___x_1050_; size_t v___x_1051_; 
v_fst_1048_ = lean_ctor_get(v___y_1046_, 0);
lean_inc(v_fst_1048_);
v_snd_1049_ = lean_ctor_get(v___y_1046_, 1);
lean_inc(v_snd_1049_);
lean_dec(v___y_1046_);
v___x_1050_ = ((size_t)1ULL);
v___x_1051_ = lean_usize_add(v_i_1038_, v___x_1050_);
v_i_1038_ = v___x_1051_;
v_b_1040_ = v_fst_1048_;
v___y_1041_ = v_snd_1049_;
goto _start;
}
else
{
lean_dec(v___x_1036_);
lean_dec_ref(v_postNode_1035_);
lean_dec_ref(v_preNode_1034_);
struct lean_results_1 _res = {v___y_1046_, v___y_1047_};
return _res;
}
}
else
{
lean_object* v___x_1054_; uint8_t v_tag_1055_; 
lean_dec(v___x_1036_);
lean_dec_ref(v_postNode_1035_);
lean_dec_ref(v_preNode_1034_);
v___x_1054_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1054_, 0, v_b_1040_);
lean_ctor_set(v___x_1054_, 1, v___y_1041_);
v_tag_1055_ = 0;
struct lean_results_1 _res = {v___x_1054_, v_tag_1055_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1_spec__2_spec__4___boxed(lean_object* v_preNode_1056_, lean_object* v_postNode_1057_, lean_object* v___x_1058_, lean_object* v_as_1059_, lean_object* v_i_1060_, lean_object* v_stop_1061_, lean_object* v_b_1062_, lean_object* v___y_1063_, lean_object* v___y_1064_, lean_object* v___y_1065_){
_start:
{
size_t v_i_boxed_1066_; size_t v_stop_boxed_1067_; lean_object* v_res_1068_; 
v_i_boxed_1066_ = lean_unbox_usize(v_i_1060_);
lean_dec(v_i_1060_);
v_stop_boxed_1067_ = lean_unbox_usize(v_stop_1061_);
lean_dec(v_stop_1061_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1_spec__2_spec__4(v_preNode_1056_, v_postNode_1057_, v___x_1058_, v_as_1059_, v_i_boxed_1066_, v_stop_boxed_1067_, v_b_1062_, v___y_1063_, v___y_1064_);
v_res_1068_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1068_, 0, _res.v0);
}
lean_dec_ref(v___y_1064_);
lean_dec_ref(v_as_1059_);
return v_res_1068_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1_spec__2_spec__3_spec__9___boxed(lean_object* v_preNode_1069_, lean_object* v_postNode_1070_, lean_object* v___x_1071_, lean_object* v_as_1072_, lean_object* v_i_1073_, lean_object* v_stop_1074_, lean_object* v_b_1075_, lean_object* v___y_1076_, lean_object* v___y_1077_, lean_object* v___y_1078_){
_start:
{
size_t v_i_boxed_1079_; size_t v_stop_boxed_1080_; lean_object* v_res_1081_; 
v_i_boxed_1079_ = lean_unbox_usize(v_i_1073_);
lean_dec(v_i_1073_);
v_stop_boxed_1080_ = lean_unbox_usize(v_stop_1074_);
lean_dec(v_stop_1074_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1_spec__2_spec__3_spec__9(v_preNode_1069_, v_postNode_1070_, v___x_1071_, v_as_1072_, v_i_boxed_1079_, v_stop_boxed_1080_, v_b_1075_, v___y_1076_, v___y_1077_);
v_res_1081_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1081_, 0, _res.v0);
}
lean_dec_ref(v___y_1077_);
lean_dec_ref(v_as_1072_);
return v_res_1081_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1_spec__2_spec__5___boxed(lean_object* v_preNode_1082_, lean_object* v_postNode_1083_, lean_object* v___x_1084_, lean_object* v_t_1085_, lean_object* v___y_1086_, lean_object* v___y_1087_, lean_object* v___y_1088_){
_start:
{
lean_object* v_res_1089_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1_spec__2_spec__5(v_preNode_1082_, v_postNode_1083_, v___x_1084_, v_t_1085_, v___y_1086_, v___y_1087_);
v_res_1089_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1089_, 0, _res.v0);
}
lean_dec_ref(v___y_1087_);
lean_dec_ref(v_t_1085_);
return v_res_1089_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1_spec__2_spec__3_spec__8___boxed(lean_object* v_preNode_1090_, lean_object* v_postNode_1091_, lean_object* v___x_1092_, lean_object* v_x_1093_, lean_object* v___y_1094_, lean_object* v___y_1095_, lean_object* v___y_1096_){
_start:
{
lean_object* v_res_1097_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1_spec__2_spec__3_spec__8(v_preNode_1090_, v_postNode_1091_, v___x_1092_, v_x_1093_, v___y_1094_, v___y_1095_);
v_res_1097_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1097_, 0, _res.v0);
}
lean_dec_ref(v___y_1095_);
lean_dec_ref(v_x_1093_);
return v_res_1097_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1___boxed(lean_object* v_preNode_1098_, lean_object* v_postNode_1099_, lean_object* v_a_1100_, lean_object* v_a_1101_, lean_object* v___y_1102_, lean_object* v___y_1103_, lean_object* v___y_1104_){
_start:
{
lean_object* v_res_1105_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1(v_preNode_1098_, v_postNode_1099_, v_a_1100_, v_a_1101_, v___y_1102_, v___y_1103_);
v_res_1105_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1105_, 0, _res.v0);
}
lean_dec_ref(v___y_1103_);
return v_res_1105_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1_spec__2___boxed(lean_object* v_preNode_1106_, lean_object* v_postNode_1107_, lean_object* v___x_1108_, lean_object* v_t_1109_, lean_object* v_start_1110_, lean_object* v___y_1111_, lean_object* v___y_1112_, lean_object* v___y_1113_){
_start:
{
lean_object* v_res_1114_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1_spec__2(v_preNode_1106_, v_postNode_1107_, v___x_1108_, v_t_1109_, v_start_1110_, v___y_1111_, v___y_1112_);
v_res_1114_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1114_, 0, _res.v0);
}
lean_dec_ref(v___y_1112_);
lean_dec(v_start_1110_);
lean_dec_ref(v_t_1109_);
return v_res_1114_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1_spec__2_spec__3___boxed(lean_object* v_preNode_1115_, lean_object* v_postNode_1116_, lean_object* v___x_1117_, lean_object* v_x_1118_, lean_object* v_x_1119_, lean_object* v_x_1120_, lean_object* v___y_1121_, lean_object* v___y_1122_, lean_object* v___y_1123_){
_start:
{
size_t v_x_15611__boxed_1124_; size_t v_x_15612__boxed_1125_; lean_object* v_res_1126_; 
v_x_15611__boxed_1124_ = lean_unbox_usize(v_x_1119_);
lean_dec(v_x_1119_);
v_x_15612__boxed_1125_ = lean_unbox_usize(v_x_1120_);
lean_dec(v_x_1120_);
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1_spec__2_spec__3(v_preNode_1115_, v_postNode_1116_, v___x_1117_, v_x_1118_, v_x_15611__boxed_1124_, v_x_15612__boxed_1125_, v___y_1121_, v___y_1122_);
v_res_1126_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1126_, 0, _res.v0);
}
lean_dec_ref(v___y_1122_);
lean_dec_ref(v_x_1118_);
return v_res_1126_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Server_FileWorker_handleInlayHints_spec__2___redArg(lean_object* v_a_1128_, lean_object* v_b_1129_, lean_object* v___y_1130_, lean_object* v___y_1131_){
_start:
{
lean_object* v_array_1133_; lean_object* v_start_1134_; lean_object* v_stop_1135_; lean_object* v___x_1137_; uint8_t v_isShared_1138_; uint8_t v_isSharedCheck_1159_; 
v_array_1133_ = lean_ctor_get(v_a_1128_, 0);
v_start_1134_ = lean_ctor_get(v_a_1128_, 1);
v_stop_1135_ = lean_ctor_get(v_a_1128_, 2);
v_isSharedCheck_1159_ = !lean_is_exclusive(v_a_1128_);
if (v_isSharedCheck_1159_ == 0)
{
v___x_1137_ = v_a_1128_;
v_isShared_1138_ = v_isSharedCheck_1159_;
goto v_resetjp_1136_;
}
else
{
lean_inc(v_stop_1135_);
lean_inc(v_start_1134_);
lean_inc(v_array_1133_);
lean_dec(v_a_1128_);
v___x_1137_ = lean_box(0);
v_isShared_1138_ = v_isSharedCheck_1159_;
goto v_resetjp_1136_;
}
v_resetjp_1136_:
{
uint8_t v___x_1139_; 
v___x_1139_ = lean_nat_dec_lt(v_start_1134_, v_stop_1135_);
if (v___x_1139_ == 0)
{
lean_object* v___x_1140_; uint8_t v_tag_1141_; 
lean_del_object(v___x_1137_);
lean_dec(v_stop_1135_);
lean_dec(v_start_1134_);
lean_dec_ref(v_array_1133_);
v___x_1140_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1140_, 0, v_b_1129_);
lean_ctor_set(v___x_1140_, 1, v___y_1130_);
v_tag_1141_ = 0;
struct lean_results_1 _res = {v___x_1140_, v_tag_1141_};
return _res;
}
else
{
lean_object* v___f_1142_; lean_object* v___x_1143_; lean_object* v___f_1144_; lean_object* v___x_1145_; lean_object* v___x_1146_; lean_object* v___x_1147_; lean_object* v___x_1149_; 
v___f_1142_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Server_FileWorker_handleInlayHints_spec__2___redArg___closed__0));
v___x_1143_ = lean_box(v___x_1139_);
v___f_1144_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Server_FileWorker_handleInlayHints_spec__2___redArg___lam__1___boxed), 7, 1);
lean_closure_set(v___f_1144_, 0, v___x_1143_);
v___x_1145_ = lean_box(0);
v___x_1146_ = lean_unsigned_to_nat(1u);
v___x_1147_ = lean_nat_add(v_start_1134_, v___x_1146_);
lean_inc_ref(v_array_1133_);
if (v_isShared_1138_ == 0)
{
lean_ctor_set(v___x_1137_, 1, v___x_1147_);
v___x_1149_ = v___x_1137_;
goto v_reusejp_1148_;
}
else
{
lean_object* v_reuseFailAlloc_1158_; 
v_reuseFailAlloc_1158_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1158_, 0, v_array_1133_);
lean_ctor_set(v_reuseFailAlloc_1158_, 1, v___x_1147_);
lean_ctor_set(v_reuseFailAlloc_1158_, 2, v_stop_1135_);
v___x_1149_ = v_reuseFailAlloc_1158_;
goto v_reusejp_1148_;
}
v_reusejp_1148_:
{
lean_object* v___x_1150_; lean_object* v___x_1151_; lean_object* v___x_1152_; lean_object* v___y_1153_; uint8_t v___y_1154_; 
v___x_1150_ = lean_array_fget(v_array_1133_, v_start_1134_);
lean_dec(v_start_1134_);
lean_dec_ref(v_array_1133_);
v___x_1151_ = lean_box(0);
v___x_1152_ = l_Lean_Server_Snapshots_Snapshot_infoTree(v___x_1150_);
{
struct lean_results_1 _res = l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Server_FileWorker_handleInlayHints_spec__1(v___f_1144_, v___f_1142_, v___x_1151_, v___x_1152_, v___y_1130_, v___y_1131_);
v___y_1153_ = _res.v0;
v___y_1154_ = _res.v1;
}
if (v___y_1154_ == 0)
{
lean_object* v_snd_1155_; 
v_snd_1155_ = lean_ctor_get(v___y_1153_, 1);
lean_inc(v_snd_1155_);
lean_dec(v___y_1153_);
v_a_1128_ = v___x_1149_;
v_b_1129_ = v___x_1145_;
v___y_1130_ = v_snd_1155_;
goto _start;
}
else
{
lean_dec_ref(v___x_1149_);
struct lean_results_1 _res = {v___y_1153_, v___y_1154_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Server_FileWorker_handleInlayHints_spec__2___redArg___boxed(lean_object* v_a_1160_, lean_object* v_b_1161_, lean_object* v___y_1162_, lean_object* v___y_1163_, lean_object* v___y_1164_){
_start:
{
lean_object* v_res_1165_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Server_FileWorker_handleInlayHints_spec__2___redArg(v_a_1160_, v_b_1161_, v___y_1162_, v___y_1163_);
v_res_1165_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1165_, 0, _res.v0);
}
lean_dec_ref(v___y_1163_);
return v_res_1165_;
}
}
static lean_object* _init_l_Lean_Server_FileWorker_handleInlayHints___closed__2(void){
_start:
{
lean_object* v___x_1168_; lean_object* v___x_1169_; lean_object* v___x_1170_; lean_object* v___x_1171_; lean_object* v___x_1172_; lean_object* v___x_1173_; 
v___x_1168_ = ((lean_object*)(l_Lean_Server_FileWorker_handleInlayHints___closed__1));
v___x_1169_ = lean_unsigned_to_nat(2u);
v___x_1170_ = lean_unsigned_to_nat(162u);
v___x_1171_ = ((lean_object*)(l_Lean_Server_FileWorker_handleInlayHints___closed__0));
v___x_1172_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_applyEditToHint_x3f_spec__2___lam__0___closed__0));
v___x_1173_ = l_mkPanicMessageWithDecl(v___x_1172_, v___x_1171_, v___x_1170_, v___x_1169_, v___x_1168_);
return v___x_1173_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_FileWorker_handleInlayHints(lean_object* v_p_1174_, lean_object* v_s_1175_, lean_object* v_a_1176_){
_start:
{
lean_object* v_doc_1178_; lean_object* v_toEditableDocumentCore_1179_; lean_object* v_meta_1180_; lean_object* v_cancelTk_1181_; lean_object* v_cmdSnaps_1182_; lean_object* v_text_1183_; lean_object* v_oldInlayHints_1184_; lean_object* v_oldFinishedSnaps_1185_; lean_object* v_lastEditTimestamp_x3f_1186_; uint8_t v_isFirstRequestAfterEdit_1187_; lean_object* v___y_1189_; uint8_t v___y_1190_; lean_object* v___y_1191_; lean_object* v___y_1192_; 
v_doc_1178_ = lean_ctor_get(v_a_1176_, 1);
v_toEditableDocumentCore_1179_ = lean_ctor_get(v_doc_1178_, 0);
v_meta_1180_ = lean_ctor_get(v_toEditableDocumentCore_1179_, 0);
v_cancelTk_1181_ = lean_ctor_get(v_a_1176_, 4);
v_cmdSnaps_1182_ = lean_ctor_get(v_toEditableDocumentCore_1179_, 2);
v_text_1183_ = lean_ctor_get(v_meta_1180_, 3);
v_oldInlayHints_1184_ = lean_ctor_get(v_s_1175_, 0);
v_oldFinishedSnaps_1185_ = lean_ctor_get(v_s_1175_, 1);
v_lastEditTimestamp_x3f_1186_ = lean_ctor_get(v_s_1175_, 2);
v_isFirstRequestAfterEdit_1187_ = lean_ctor_get_uint8(v_s_1175_, sizeof(void*)*3);
if (v_isFirstRequestAfterEdit_1187_ == 0)
{
lean_object* v_range_1202_; lean_object* v___x_1203_; lean_object* v___y_1205_; lean_object* v___y_1206_; uint8_t v___y_1207_; lean_object* v___y_1208_; lean_object* v___y_1209_; lean_object* v_lower_1210_; lean_object* v_upper_1211_; lean_object* v___y_1226_; uint8_t v___y_1227_; lean_object* v___y_1228_; lean_object* v___y_1229_; lean_object* v___y_1230_; uint8_t v___y_1233_; uint8_t v___y_1234_; lean_object* v___y_1235_; lean_object* v___y_1236_; lean_object* v___y_1237_; lean_object* v___y_1238_; uint8_t v___y_1248_; uint8_t v___y_1249_; lean_object* v___y_1250_; lean_object* v___y_1251_; lean_object* v___y_1252_; lean_object* v___y_1253_; lean_object* v___x_1259_; lean_object* v___x_1260_; lean_object* v___y_1262_; 
v_range_1202_ = lean_ctor_get(v_p_1174_, 2);
lean_inc_ref(v_range_1202_);
lean_dec_ref(v_p_1174_);
v___x_1203_ = l_Lean_FileMap_lspRangeToUtf8Range(v_text_1183_, v_range_1202_);
v___x_1259_ = lean_unsigned_to_nat(3000u);
v___x_1260_ = lean_io_mono_ms_now();
if (!lean_is_scalar(v_lastEditTimestamp_x3f_1186_))
{
lean_object* v_val_1300_; lean_object* v___x_1301_; lean_object* v___x_1302_; 
v_val_1300_ = lean_ctor_get(v_lastEditTimestamp_x3f_1186_, 0);
v___x_1301_ = lean_nat_sub(v___x_1260_, v_val_1300_);
lean_dec(v___x_1260_);
v___x_1302_ = lean_nat_sub(v___x_1259_, v___x_1301_);
lean_dec(v___x_1301_);
v___y_1262_ = v___x_1302_;
goto v___jp_1261_;
}
else
{
lean_object* v___x_1299_; 
lean_dec(v___x_1260_);
v___x_1299_ = lean_unsigned_to_nat(0u);
v___y_1262_ = v___x_1299_;
goto v___jp_1261_;
}
v___jp_1204_:
{
lean_object* v___x_1212_; lean_object* v___x_1213_; lean_object* v___x_1214_; lean_object* v___y_1215_; uint8_t v___y_1216_; 
v___x_1212_ = l_Array_toSubarray___redArg(v___y_1208_, v_lower_1210_, v_upper_1211_);
v___x_1213_ = lean_box(0);
v___x_1214_ = lean_mk_empty_array_with_capacity(v___y_1206_);
lean_inc_ref(v___x_1214_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Server_FileWorker_handleInlayHints_spec__2___redArg(v___x_1212_, v___x_1213_, v___x_1214_, v_a_1176_);
v___y_1215_ = _res.v0;
v___y_1216_ = _res.v1;
}
if (v___y_1216_ == 0)
{
lean_object* v_snd_1217_; lean_object* v___x_1218_; lean_object* v___x_1219_; uint8_t v___x_1220_; 
v_snd_1217_ = lean_ctor_get(v___y_1215_, 1);
lean_inc(v_snd_1217_);
lean_dec(v___y_1215_);
v___x_1218_ = l_Array_append___redArg(v_snd_1217_, v___y_1205_);
lean_dec_ref(v___y_1205_);
v___x_1219_ = lean_array_get_size(v___x_1218_);
v___x_1220_ = lean_nat_dec_lt(v___y_1206_, v___x_1219_);
lean_dec(v___y_1206_);
if (v___x_1220_ == 0)
{
lean_dec_ref(v___x_1203_);
v___y_1189_ = v___x_1218_;
v___y_1190_ = v___y_1207_;
v___y_1191_ = v___y_1209_;
v___y_1192_ = v___x_1214_;
goto v___jp_1188_;
}
else
{
size_t v___x_1221_; size_t v___x_1222_; lean_object* v___x_1223_; 
v___x_1221_ = ((size_t)0ULL);
v___x_1222_ = lean_usize_of_nat(v___x_1219_);
v___x_1223_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_FileWorker_handleInlayHints_spec__4(v___x_1203_, v___x_1218_, v___x_1221_, v___x_1222_, v___x_1214_);
lean_dec_ref(v___x_1203_);
v___y_1189_ = v___x_1218_;
v___y_1190_ = v___y_1207_;
v___y_1191_ = v___y_1209_;
v___y_1192_ = v___x_1223_;
goto v___jp_1188_;
}
}
else
{
uint8_t v_tag_1224_; 
lean_dec_ref(v___x_1214_);
lean_dec(v___y_1209_);
lean_dec(v___y_1206_);
lean_dec_ref(v___y_1205_);
lean_dec_ref(v___x_1203_);
lean_dec(v_lastEditTimestamp_x3f_1186_);
v_tag_1224_ = 1;
struct lean_results_1 _res = {v___y_1215_, v_tag_1224_};
return _res;
}
}
v___jp_1225_:
{
uint8_t v___x_1231_; 
v___x_1231_ = lean_nat_dec_le(v_oldFinishedSnaps_1185_, v___y_1226_);
if (v___x_1231_ == 0)
{
lean_inc(v___y_1229_);
v___y_1205_ = v___y_1230_;
v___y_1206_ = v___y_1226_;
v___y_1207_ = v___y_1227_;
v___y_1208_ = v___y_1228_;
v___y_1209_ = v___y_1229_;
v_lower_1210_ = v_oldFinishedSnaps_1185_;
v_upper_1211_ = v___y_1229_;
goto v___jp_1204_;
}
else
{
lean_dec(v_oldFinishedSnaps_1185_);
lean_inc(v___y_1229_);
lean_inc(v___y_1226_);
v___y_1205_ = v___y_1230_;
v___y_1206_ = v___y_1226_;
v___y_1207_ = v___y_1227_;
v___y_1208_ = v___y_1228_;
v___y_1209_ = v___y_1229_;
v_lower_1210_ = v___y_1226_;
v_upper_1211_ = v___y_1229_;
goto v___jp_1204_;
}
}
v___jp_1232_:
{
lean_object* v___x_1239_; lean_object* v___x_1240_; lean_object* v___x_1241_; uint8_t v___x_1242_; 
v___x_1239_ = lean_unsigned_to_nat(0u);
v___x_1240_ = lean_array_get_size(v_oldInlayHints_1184_);
v___x_1241_ = ((lean_object*)(l_Lean_Server_FileWorker_InlayHintState_init___closed__0));
v___x_1242_ = lean_nat_dec_lt(v___x_1239_, v___x_1240_);
if (v___x_1242_ == 0)
{
lean_dec(v___y_1238_);
lean_dec(v___y_1235_);
lean_dec_ref(v_oldInlayHints_1184_);
v___y_1226_ = v___x_1239_;
v___y_1227_ = v___y_1234_;
v___y_1228_ = v___y_1236_;
v___y_1229_ = v___y_1237_;
v___y_1230_ = v___x_1241_;
goto v___jp_1225_;
}
else
{
lean_object* v___x_1243_; size_t v___x_1244_; size_t v___x_1245_; lean_object* v___x_1246_; 
v___x_1243_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1243_, 0, v___y_1235_);
lean_ctor_set(v___x_1243_, 1, v___y_1238_);
v___x_1244_ = ((size_t)0ULL);
v___x_1245_ = lean_usize_of_nat(v___x_1240_);
v___x_1246_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_FileWorker_handleInlayHints_spec__5(v___x_1243_, v___y_1233_, v_oldInlayHints_1184_, v___x_1244_, v___x_1245_, v___x_1241_);
lean_dec_ref(v_oldInlayHints_1184_);
lean_dec_ref_known(v___x_1243_, 2);
v___y_1226_ = v___x_1239_;
v___y_1227_ = v___y_1234_;
v___y_1228_ = v___y_1236_;
v___y_1229_ = v___y_1237_;
v___y_1230_ = v___x_1246_;
goto v___jp_1225_;
}
}
v___jp_1247_:
{
lean_object* v___x_1254_; uint8_t v___x_1255_; 
v___x_1254_ = lean_nat_sub(v___y_1251_, v___y_1252_);
v___x_1255_ = lean_nat_dec_lt(v___x_1254_, v___y_1251_);
if (v___x_1255_ == 0)
{
lean_object* v___x_1256_; 
lean_dec(v___x_1254_);
v___x_1256_ = lean_unsigned_to_nat(0u);
v___y_1233_ = v___y_1248_;
v___y_1234_ = v___y_1249_;
v___y_1235_ = v___y_1253_;
v___y_1236_ = v___y_1250_;
v___y_1237_ = v___y_1251_;
v___y_1238_ = v___x_1256_;
goto v___jp_1232_;
}
else
{
lean_object* v___x_1257_; lean_object* v___x_1258_; 
v___x_1257_ = lean_array_fget_borrowed(v___y_1250_, v___x_1254_);
lean_dec(v___x_1254_);
v___x_1258_ = l_Lean_Server_Snapshots_Snapshot_endPos(v___x_1257_);
v___y_1233_ = v___y_1248_;
v___y_1234_ = v___y_1249_;
v___y_1235_ = v___y_1253_;
v___y_1236_ = v___y_1250_;
v___y_1237_ = v___y_1251_;
v___y_1238_ = v___x_1258_;
goto v___jp_1232_;
}
}
v___jp_1261_:
{
uint32_t v___x_1263_; lean_object* v___x_1264_; lean_object* v___x_1265_; lean_object* v_snd_1266_; lean_object* v_fst_1267_; lean_object* v_snd_1268_; lean_object* v___x_1270_; uint8_t v_isShared_1271_; uint8_t v_isSharedCheck_1297_; 
v___x_1263_ = lean_uint32_of_nat(v___y_1262_);
lean_dec(v___y_1262_);
v___x_1264_ = l_Lean_Server_RequestCancellationToken_cancellationTasks(v_cancelTk_1181_);
lean_inc(v_cmdSnaps_1182_);
v___x_1265_ = l_Lean_AsyncList_getFinishedPrefixWithConsistentLatency___redArg(v_cmdSnaps_1182_, v___x_1263_, v___x_1264_);
v_snd_1266_ = lean_ctor_get(v___x_1265_, 1);
lean_inc(v_snd_1266_);
v_fst_1267_ = lean_ctor_get(v___x_1265_, 0);
lean_inc(v_fst_1267_);
lean_dec_ref(v___x_1265_);
v_snd_1268_ = lean_ctor_get(v_snd_1266_, 1);
v_isSharedCheck_1297_ = !lean_is_exclusive(v_snd_1266_);
if (v_isSharedCheck_1297_ == 0)
{
lean_object* v_unused_1298_; 
v_unused_1298_ = lean_ctor_get(v_snd_1266_, 0);
lean_dec(v_unused_1298_);
v___x_1270_ = v_snd_1266_;
v_isShared_1271_ = v_isSharedCheck_1297_;
goto v_resetjp_1269_;
}
else
{
lean_inc(v_snd_1268_);
lean_dec(v_snd_1266_);
v___x_1270_ = lean_box(0);
v_isShared_1271_ = v_isSharedCheck_1297_;
goto v_resetjp_1269_;
}
v_resetjp_1269_:
{
uint8_t v___x_1272_; 
v___x_1272_ = l_Lean_Server_RequestCancellationToken_wasCancelled(v_cancelTk_1181_);
if (v___x_1272_ == 0)
{
lean_object* v___x_1273_; lean_object* v___x_1274_; uint8_t v___x_1275_; 
lean_inc(v_lastEditTimestamp_x3f_1186_);
lean_inc(v_oldFinishedSnaps_1185_);
lean_inc_ref(v_oldInlayHints_1184_);
lean_del_object(v___x_1270_);
lean_dec_ref(v_s_1175_);
v___x_1273_ = lean_array_mk(v_fst_1267_);
v___x_1274_ = lean_array_get_size(v___x_1273_);
v___x_1275_ = lean_nat_dec_le(v_oldFinishedSnaps_1185_, v___x_1274_);
if (v___x_1275_ == 0)
{
lean_object* v___x_1276_; 
lean_dec_ref(v___x_1273_);
lean_dec(v_snd_1268_);
lean_dec_ref(v___x_1203_);
lean_dec(v_lastEditTimestamp_x3f_1186_);
lean_dec(v_oldFinishedSnaps_1185_);
lean_dec_ref(v_oldInlayHints_1184_);
v___x_1276_ = lean_obj_once(&l_Lean_Server_FileWorker_handleInlayHints___closed__2, &l_Lean_Server_FileWorker_handleInlayHints___closed__2_once, _init_l_Lean_Server_FileWorker_handleInlayHints___closed__2);
return l_panic___at___00Lean_Server_FileWorker_handleInlayHints_spec__0(v___x_1276_, v_a_1176_);
}
else
{
lean_object* v___x_1279_; lean_object* v___x_1280_; uint8_t v___x_1281_; 
v___x_1279_ = lean_unsigned_to_nat(1u);
v___x_1280_ = lean_nat_sub(v_oldFinishedSnaps_1185_, v___x_1279_);
v___x_1281_ = lean_nat_dec_lt(v___x_1280_, v___x_1274_);
if (v___x_1281_ == 0)
{
lean_object* v___x_1282_; uint8_t v___x_1283_; 
lean_dec(v___x_1280_);
v___x_1282_ = lean_unsigned_to_nat(0u);
v___x_1283_ = lean_unbox(v_snd_1268_);
lean_dec(v_snd_1268_);
v___y_1248_ = v___x_1272_;
v___y_1249_ = v___x_1283_;
v___y_1250_ = v___x_1273_;
v___y_1251_ = v___x_1274_;
v___y_1252_ = v___x_1279_;
v___y_1253_ = v___x_1282_;
goto v___jp_1247_;
}
else
{
lean_object* v___x_1284_; lean_object* v___x_1285_; uint8_t v___x_1286_; 
v___x_1284_ = lean_array_fget_borrowed(v___x_1273_, v___x_1280_);
lean_dec(v___x_1280_);
v___x_1285_ = l_Lean_Server_Snapshots_Snapshot_endPos(v___x_1284_);
v___x_1286_ = lean_unbox(v_snd_1268_);
lean_dec(v_snd_1268_);
v___y_1248_ = v___x_1272_;
v___y_1249_ = v___x_1286_;
v___y_1250_ = v___x_1273_;
v___y_1251_ = v___x_1274_;
v___y_1252_ = v___x_1279_;
v___y_1253_ = v___x_1285_;
goto v___jp_1247_;
}
}
}
else
{
size_t v_sz_1287_; size_t v___x_1288_; lean_object* v___y_1289_; uint8_t v___y_1290_; 
lean_dec(v_snd_1268_);
lean_dec(v_fst_1267_);
lean_dec_ref(v___x_1203_);
v_sz_1287_ = lean_array_size(v_oldInlayHints_1184_);
v___x_1288_ = ((size_t)0ULL);
lean_inc_ref(v_oldInlayHints_1184_);
lean_inc_ref(v_text_1183_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_handleInlayHints_spec__3___redArg(v_text_1183_, v_sz_1287_, v___x_1288_, v_oldInlayHints_1184_);
v___y_1289_ = _res.v0;
v___y_1290_ = _res.v1;
}
if (v___y_1290_ == 0)
{
lean_object* v___x_1291_; lean_object* v___x_1293_; 
v___x_1291_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1291_, 0, v___y_1289_);
lean_ctor_set_uint8(v___x_1291_, sizeof(void*)*1, v_isFirstRequestAfterEdit_1187_);
if (v_isShared_1271_ == 0)
{
lean_ctor_set(v___x_1270_, 1, v_s_1175_);
lean_ctor_set(v___x_1270_, 0, v___x_1291_);
v___x_1293_ = v___x_1270_;
goto v_reusejp_1292_;
}
else
{
lean_object* v_reuseFailAlloc_1295_; 
v_reuseFailAlloc_1295_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1295_, 0, v___x_1291_);
lean_ctor_set(v_reuseFailAlloc_1295_, 1, v_s_1175_);
v___x_1293_ = v_reuseFailAlloc_1295_;
goto v_reusejp_1292_;
}
v_reusejp_1292_:
{
uint8_t v_tag_1294_; 
v_tag_1294_ = 0;
struct lean_results_1 _res = {v___x_1293_, v_tag_1294_};
return _res;
}
}
else
{
uint8_t v_tag_1296_; 
lean_del_object(v___x_1270_);
lean_dec_ref(v_s_1175_);
v_tag_1296_ = 1;
struct lean_results_1 _res = {v___y_1289_, v_tag_1296_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_1304_; uint8_t v_isShared_1305_; uint8_t v_isSharedCheck_1318_; 
lean_inc(v_lastEditTimestamp_x3f_1186_);
lean_inc(v_oldFinishedSnaps_1185_);
lean_inc_ref(v_oldInlayHints_1184_);
lean_dec_ref(v_p_1174_);
v_isSharedCheck_1318_ = !lean_is_exclusive(v_s_1175_);
if (v_isSharedCheck_1318_ == 0)
{
lean_object* v_unused_1319_; lean_object* v_unused_1320_; lean_object* v_unused_1321_; 
v_unused_1319_ = lean_ctor_get(v_s_1175_, 2);
lean_dec(v_unused_1319_);
v_unused_1320_ = lean_ctor_get(v_s_1175_, 1);
lean_dec(v_unused_1320_);
v_unused_1321_ = lean_ctor_get(v_s_1175_, 0);
lean_dec(v_unused_1321_);
v___x_1304_ = v_s_1175_;
v_isShared_1305_ = v_isSharedCheck_1318_;
goto v_resetjp_1303_;
}
else
{
lean_dec(v_s_1175_);
v___x_1304_ = lean_box(0);
v_isShared_1305_ = v_isSharedCheck_1318_;
goto v_resetjp_1303_;
}
v_resetjp_1303_:
{
size_t v_sz_1306_; size_t v___x_1307_; lean_object* v___y_1308_; uint8_t v___y_1309_; 
v_sz_1306_ = lean_array_size(v_oldInlayHints_1184_);
v___x_1307_ = ((size_t)0ULL);
lean_inc_ref(v_oldInlayHints_1184_);
lean_inc_ref(v_text_1183_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_handleInlayHints_spec__3___redArg(v_text_1183_, v_sz_1306_, v___x_1307_, v_oldInlayHints_1184_);
v___y_1308_ = _res.v0;
v___y_1309_ = _res.v1;
}
if (v___y_1309_ == 0)
{
uint8_t v___x_1310_; lean_object* v___x_1311_; lean_object* v___x_1313_; 
v___x_1310_ = 0;
v___x_1311_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1311_, 0, v___y_1308_);
lean_ctor_set_uint8(v___x_1311_, sizeof(void*)*1, v___x_1310_);
if (v_isShared_1305_ == 0)
{
v___x_1313_ = v___x_1304_;
goto v_reusejp_1312_;
}
else
{
lean_object* v_reuseFailAlloc_1316_; 
v_reuseFailAlloc_1316_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_1316_, 0, v_oldInlayHints_1184_);
lean_ctor_set(v_reuseFailAlloc_1316_, 1, v_oldFinishedSnaps_1185_);
lean_ctor_set(v_reuseFailAlloc_1316_, 2, v_lastEditTimestamp_x3f_1186_);
v___x_1313_ = v_reuseFailAlloc_1316_;
goto v_reusejp_1312_;
}
v_reusejp_1312_:
{
lean_object* v___x_1314_; uint8_t v_tag_1315_; 
lean_ctor_set_uint8(v___x_1313_, sizeof(void*)*3, v___x_1310_);
v___x_1314_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1314_, 0, v___x_1311_);
lean_ctor_set(v___x_1314_, 1, v___x_1313_);
v_tag_1315_ = 0;
struct lean_results_1 _res = {v___x_1314_, v_tag_1315_};
return _res;
}
}
else
{
uint8_t v_tag_1317_; 
lean_del_object(v___x_1304_);
lean_dec(v_lastEditTimestamp_x3f_1186_);
lean_dec(v_oldFinishedSnaps_1185_);
lean_dec_ref(v_oldInlayHints_1184_);
v_tag_1317_ = 1;
struct lean_results_1 _res = {v___y_1308_, v_tag_1317_};
return _res;
}
}
}
v___jp_1188_:
{
size_t v_sz_1193_; size_t v___x_1194_; lean_object* v___y_1195_; uint8_t v___y_1196_; 
v_sz_1193_ = lean_array_size(v___y_1192_);
v___x_1194_ = ((size_t)0ULL);
lean_inc_ref(v_text_1183_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_handleInlayHints_spec__3___redArg(v_text_1183_, v_sz_1193_, v___x_1194_, v___y_1192_);
v___y_1195_ = _res.v0;
v___y_1196_ = _res.v1;
}
if (v___y_1196_ == 0)
{
lean_object* v___x_1197_; lean_object* v___x_1198_; lean_object* v___x_1199_; uint8_t v_tag_1200_; 
v___x_1197_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1197_, 0, v___y_1195_);
lean_ctor_set_uint8(v___x_1197_, sizeof(void*)*1, v___y_1190_);
v___x_1198_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_1198_, 0, v___y_1189_);
lean_ctor_set(v___x_1198_, 1, v___y_1191_);
lean_ctor_set(v___x_1198_, 2, v_lastEditTimestamp_x3f_1186_);
lean_ctor_set_uint8(v___x_1198_, sizeof(void*)*3, v_isFirstRequestAfterEdit_1187_);
v___x_1199_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1199_, 0, v___x_1197_);
lean_ctor_set(v___x_1199_, 1, v___x_1198_);
v_tag_1200_ = 0;
struct lean_results_1 _res = {v___x_1199_, v_tag_1200_};
return _res;
}
else
{
uint8_t v_tag_1201_; 
lean_dec(v___y_1191_);
lean_dec_ref(v___y_1189_);
lean_dec(v_lastEditTimestamp_x3f_1186_);
v_tag_1201_ = 1;
struct lean_results_1 _res = {v___y_1195_, v_tag_1201_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_handleInlayHints___boxed(lean_object* v_p_1322_, lean_object* v_s_1323_, lean_object* v_a_1324_, lean_object* v_a_1325_){
_start:
{
lean_object* v_res_1326_; 
{
struct lean_results_1 _res = l_Lean_Server_FileWorker_handleInlayHints(v_p_1322_, v_s_1323_, v_a_1324_);
v_res_1326_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1326_, 0, _res.v0);
}
lean_dec_ref(v_a_1324_);
return v_res_1326_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Server_FileWorker_handleInlayHints_spec__2(lean_object* v_inst_1327_, lean_object* v_R_1328_, lean_object* v_a_1329_, lean_object* v_b_1330_, lean_object* v_c_1331_, lean_object* v___y_1332_, lean_object* v___y_1333_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_Server_FileWorker_handleInlayHints_spec__2___redArg(v_a_1329_, v_b_1330_, v___y_1332_, v___y_1333_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Server_FileWorker_handleInlayHints_spec__2___boxed(lean_object* v_inst_1337_, lean_object* v_R_1338_, lean_object* v_a_1339_, lean_object* v_b_1340_, lean_object* v_c_1341_, lean_object* v___y_1342_, lean_object* v___y_1343_, lean_object* v___y_1344_){
_start:
{
lean_object* v_res_1345_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Server_FileWorker_handleInlayHints_spec__2(v_inst_1337_, v_R_1338_, v_a_1339_, v_b_1340_, v_c_1341_, v___y_1342_, v___y_1343_);
v_res_1345_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1345_, 0, _res.v0);
}
lean_dec_ref(v___y_1343_);
return v_res_1345_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_handleInlayHints_spec__3(lean_object* v___x_1346_, size_t v_sz_1347_, size_t v_i_1348_, lean_object* v_bs_1349_, lean_object* v___y_1350_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_handleInlayHints_spec__3___redArg(v___x_1346_, v_sz_1347_, v_i_1348_, v_bs_1349_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_handleInlayHints_spec__3___boxed(lean_object* v___x_1354_, lean_object* v_sz_1355_, lean_object* v_i_1356_, lean_object* v_bs_1357_, lean_object* v___y_1358_, lean_object* v___y_1359_){
_start:
{
size_t v_sz_boxed_1360_; size_t v_i_boxed_1361_; lean_object* v_res_1362_; 
v_sz_boxed_1360_ = lean_unbox_usize(v_sz_1355_);
lean_dec(v_sz_1355_);
v_i_boxed_1361_ = lean_unbox_usize(v_i_1356_);
lean_dec(v_i_1356_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_handleInlayHints_spec__3(v___x_1354_, v_sz_boxed_1360_, v_i_boxed_1361_, v_bs_1357_, v___y_1358_);
v_res_1362_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1362_, 0, _res.v0);
}
lean_dec_ref(v___y_1358_);
return v_res_1362_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_handleInlayHintsDidChange_updateOldInlayHints_spec__0___redArg(lean_object* v___x_1365_, lean_object* v___x_1366_, lean_object* v_as_1367_, size_t v_sz_1368_, size_t v_i_1369_, lean_object* v_b_1370_){
_start:
{
uint8_t v___x_1372_; 
v___x_1372_ = lean_usize_dec_lt(v_i_1369_, v_sz_1368_);
if (v___x_1372_ == 0)
{
uint8_t v_tag_1373_; 
v_tag_1373_ = 0;
struct lean_results_1 _res = {v_b_1370_, v_tag_1373_};
return _res;
}
else
{
lean_object* v_snd_1374_; lean_object* v___x_1376_; uint8_t v_isShared_1377_; uint8_t v_isSharedCheck_1418_; 
v_snd_1374_ = lean_ctor_get(v_b_1370_, 1);
v_isSharedCheck_1418_ = !lean_is_exclusive(v_b_1370_);
if (v_isSharedCheck_1418_ == 0)
{
lean_object* v_unused_1419_; 
v_unused_1419_ = lean_ctor_get(v_b_1370_, 0);
lean_dec(v_unused_1419_);
v___x_1376_ = v_b_1370_;
v_isShared_1377_ = v_isSharedCheck_1418_;
goto v_resetjp_1375_;
}
else
{
lean_inc(v_snd_1374_);
lean_dec(v_b_1370_);
v___x_1376_ = lean_box(0);
v_isShared_1377_ = v_isSharedCheck_1418_;
goto v_resetjp_1375_;
}
v_resetjp_1375_:
{
lean_object* v_fst_1378_; lean_object* v_snd_1379_; lean_object* v___x_1381_; uint8_t v_isShared_1382_; uint8_t v_isSharedCheck_1417_; 
v_fst_1378_ = lean_ctor_get(v_snd_1374_, 0);
v_snd_1379_ = lean_ctor_get(v_snd_1374_, 1);
v_isSharedCheck_1417_ = !lean_is_exclusive(v_snd_1374_);
if (v_isSharedCheck_1417_ == 0)
{
v___x_1381_ = v_snd_1374_;
v_isShared_1382_ = v_isSharedCheck_1417_;
goto v_resetjp_1380_;
}
else
{
lean_inc(v_snd_1379_);
lean_inc(v_fst_1378_);
lean_dec(v_snd_1374_);
v___x_1381_ = lean_box(0);
v_isShared_1382_ = v_isSharedCheck_1417_;
goto v_resetjp_1380_;
}
v_resetjp_1380_:
{
lean_object* v_a_1383_; 
v_a_1383_ = lean_array_uget_borrowed(v_as_1367_, v_i_1369_);
if (lean_obj_tag(v_a_1383_) == 0)
{
lean_object* v_range_1384_; lean_object* v_text_1385_; lean_object* v_mod_1386_; lean_object* v___x_1387_; lean_object* v___x_1388_; lean_object* v___x_1389_; 
v_range_1384_ = lean_ctor_get(v_a_1383_, 0);
v_text_1385_ = lean_ctor_get(v_a_1383_, 1);
v_mod_1386_ = lean_ctor_get(v___x_1366_, 1);
v___x_1387_ = lean_box(0);
lean_inc_ref(v_range_1384_);
v___x_1388_ = l_Lean_FileMap_lspRangeToUtf8Range(v___x_1365_, v_range_1384_);
lean_inc(v_fst_1378_);
v___x_1389_ = l_Lean_Server_FileWorker_applyEditToHint_x3f(v_mod_1386_, v_fst_1378_, v___x_1388_, v_text_1385_);
lean_dec_ref(v___x_1388_);
if (lean_obj_tag(v___x_1389_) == 1)
{
lean_object* v_val_1390_; lean_object* v___x_1392_; 
lean_dec(v_fst_1378_);
v_val_1390_ = lean_ctor_get(v___x_1389_, 0);
lean_inc(v_val_1390_);
lean_dec_ref_known(v___x_1389_, 1);
if (v_isShared_1382_ == 0)
{
lean_ctor_set(v___x_1381_, 0, v_val_1390_);
v___x_1392_ = v___x_1381_;
goto v_reusejp_1391_;
}
else
{
lean_object* v_reuseFailAlloc_1400_; 
v_reuseFailAlloc_1400_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1400_, 0, v_val_1390_);
lean_ctor_set(v_reuseFailAlloc_1400_, 1, v_snd_1379_);
v___x_1392_ = v_reuseFailAlloc_1400_;
goto v_reusejp_1391_;
}
v_reusejp_1391_:
{
lean_object* v___x_1394_; 
if (v_isShared_1377_ == 0)
{
lean_ctor_set(v___x_1376_, 1, v___x_1392_);
lean_ctor_set(v___x_1376_, 0, v___x_1387_);
v___x_1394_ = v___x_1376_;
goto v_reusejp_1393_;
}
else
{
lean_object* v_reuseFailAlloc_1399_; 
v_reuseFailAlloc_1399_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1399_, 0, v___x_1387_);
lean_ctor_set(v_reuseFailAlloc_1399_, 1, v___x_1392_);
v___x_1394_ = v_reuseFailAlloc_1399_;
goto v_reusejp_1393_;
}
v_reusejp_1393_:
{
size_t v___x_1395_; size_t v___x_1396_; 
v___x_1395_ = ((size_t)1ULL);
v___x_1396_ = lean_usize_add(v_i_1369_, v___x_1395_);
v_i_1369_ = v___x_1396_;
v_b_1370_ = v___x_1394_;
goto _start;
}
}
}
else
{
lean_object* v___x_1401_; lean_object* v___x_1403_; 
lean_dec(v___x_1389_);
lean_dec(v_snd_1379_);
v___x_1401_ = lean_box(v___x_1372_);
if (v_isShared_1382_ == 0)
{
lean_ctor_set(v___x_1381_, 1, v___x_1401_);
v___x_1403_ = v___x_1381_;
goto v_reusejp_1402_;
}
else
{
lean_object* v_reuseFailAlloc_1408_; 
v_reuseFailAlloc_1408_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1408_, 0, v_fst_1378_);
lean_ctor_set(v_reuseFailAlloc_1408_, 1, v___x_1401_);
v___x_1403_ = v_reuseFailAlloc_1408_;
goto v_reusejp_1402_;
}
v_reusejp_1402_:
{
lean_object* v___x_1405_; 
if (v_isShared_1377_ == 0)
{
lean_ctor_set(v___x_1376_, 1, v___x_1403_);
lean_ctor_set(v___x_1376_, 0, v___x_1387_);
v___x_1405_ = v___x_1376_;
goto v_reusejp_1404_;
}
else
{
lean_object* v_reuseFailAlloc_1407_; 
v_reuseFailAlloc_1407_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1407_, 0, v___x_1387_);
lean_ctor_set(v_reuseFailAlloc_1407_, 1, v___x_1403_);
v___x_1405_ = v_reuseFailAlloc_1407_;
goto v_reusejp_1404_;
}
v_reusejp_1404_:
{
uint8_t v_tag_1406_; 
v_tag_1406_ = 0;
struct lean_results_1 _res = {v___x_1405_, v_tag_1406_};
return _res;
}
}
}
}
else
{
lean_object* v___x_1409_; lean_object* v___x_1411_; 
v___x_1409_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_handleInlayHintsDidChange_updateOldInlayHints_spec__0___redArg___closed__0));
if (v_isShared_1382_ == 0)
{
v___x_1411_ = v___x_1381_;
goto v_reusejp_1410_;
}
else
{
lean_object* v_reuseFailAlloc_1416_; 
v_reuseFailAlloc_1416_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1416_, 0, v_fst_1378_);
lean_ctor_set(v_reuseFailAlloc_1416_, 1, v_snd_1379_);
v___x_1411_ = v_reuseFailAlloc_1416_;
goto v_reusejp_1410_;
}
v_reusejp_1410_:
{
lean_object* v___x_1413_; 
if (v_isShared_1377_ == 0)
{
lean_ctor_set(v___x_1376_, 1, v___x_1411_);
lean_ctor_set(v___x_1376_, 0, v___x_1409_);
v___x_1413_ = v___x_1376_;
goto v_reusejp_1412_;
}
else
{
lean_object* v_reuseFailAlloc_1415_; 
v_reuseFailAlloc_1415_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1415_, 0, v___x_1409_);
lean_ctor_set(v_reuseFailAlloc_1415_, 1, v___x_1411_);
v___x_1413_ = v_reuseFailAlloc_1415_;
goto v_reusejp_1412_;
}
v_reusejp_1412_:
{
uint8_t v_tag_1414_; 
v_tag_1414_ = 0;
struct lean_results_1 _res = {v___x_1413_, v_tag_1414_};
return _res;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_handleInlayHintsDidChange_updateOldInlayHints_spec__0___redArg___boxed(lean_object* v___x_1420_, lean_object* v___x_1421_, lean_object* v_as_1422_, lean_object* v_sz_1423_, lean_object* v_i_1424_, lean_object* v_b_1425_, lean_object* v___y_1426_){
_start:
{
size_t v_sz_boxed_1427_; size_t v_i_boxed_1428_; lean_object* v_res_1429_; 
v_sz_boxed_1427_ = lean_unbox_usize(v_sz_1423_);
lean_dec(v_sz_1423_);
v_i_boxed_1428_ = lean_unbox_usize(v_i_1424_);
lean_dec(v_i_1424_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_handleInlayHintsDidChange_updateOldInlayHints_spec__0___redArg(v___x_1420_, v___x_1421_, v_as_1422_, v_sz_boxed_1427_, v_i_boxed_1428_, v_b_1425_);
v_res_1429_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1429_, 0, _res.v0);
}
lean_dec_ref(v_as_1422_);
lean_dec_ref(v___x_1421_);
lean_dec_ref(v___x_1420_);
return v_res_1429_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_handleInlayHintsDidChange_updateOldInlayHints_spec__1(lean_object* v_p_1430_, lean_object* v___x_1431_, lean_object* v___x_1432_, lean_object* v_as_1433_, size_t v_sz_1434_, size_t v_i_1435_, lean_object* v_b_1436_, lean_object* v___y_1437_){
_start:
{
lean_object* v_a_1440_; uint8_t v___x_1445_; 
v___x_1445_ = lean_usize_dec_lt(v_i_1435_, v_sz_1434_);
if (v___x_1445_ == 0)
{
uint8_t v_tag_1446_; 
v_tag_1446_ = 0;
struct lean_results_1 _res = {v_b_1436_, v_tag_1446_};
return _res;
}
else
{
lean_object* v_snd_1447_; lean_object* v___x_1449_; uint8_t v_isShared_1450_; uint8_t v_isSharedCheck_1498_; 
v_snd_1447_ = lean_ctor_get(v_b_1436_, 1);
v_isSharedCheck_1498_ = !lean_is_exclusive(v_b_1436_);
if (v_isSharedCheck_1498_ == 0)
{
lean_object* v_unused_1499_; 
v_unused_1499_ = lean_ctor_get(v_b_1436_, 0);
lean_dec(v_unused_1499_);
v___x_1449_ = v_b_1436_;
v_isShared_1450_ = v_isSharedCheck_1498_;
goto v_resetjp_1448_;
}
else
{
lean_inc(v_snd_1447_);
lean_dec(v_b_1436_);
v___x_1449_ = lean_box(0);
v_isShared_1450_ = v_isSharedCheck_1498_;
goto v_resetjp_1448_;
}
v_resetjp_1448_:
{
lean_object* v_contentChanges_1451_; lean_object* v___x_1452_; lean_object* v_a_1453_; uint8_t v___x_1454_; lean_object* v___x_1455_; lean_object* v___x_1457_; 
v_contentChanges_1451_ = lean_ctor_get(v_p_1430_, 1);
v___x_1452_ = lean_box(0);
v_a_1453_ = lean_array_uget_borrowed(v_as_1433_, v_i_1435_);
v___x_1454_ = 0;
v___x_1455_ = lean_box(v___x_1454_);
lean_inc(v_a_1453_);
if (v_isShared_1450_ == 0)
{
lean_ctor_set(v___x_1449_, 1, v___x_1455_);
lean_ctor_set(v___x_1449_, 0, v_a_1453_);
v___x_1457_ = v___x_1449_;
goto v_reusejp_1456_;
}
else
{
lean_object* v_reuseFailAlloc_1497_; 
v_reuseFailAlloc_1497_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1497_, 0, v_a_1453_);
lean_ctor_set(v_reuseFailAlloc_1497_, 1, v___x_1455_);
v___x_1457_ = v_reuseFailAlloc_1497_;
goto v_reusejp_1456_;
}
v_reusejp_1456_:
{
lean_object* v___x_1458_; size_t v_sz_1459_; size_t v___x_1460_; lean_object* v___y_1461_; uint8_t v___y_1462_; 
v___x_1458_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1458_, 0, v___x_1452_);
lean_ctor_set(v___x_1458_, 1, v___x_1457_);
v_sz_1459_ = lean_array_size(v_contentChanges_1451_);
v___x_1460_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_handleInlayHintsDidChange_updateOldInlayHints_spec__0___redArg(v___x_1431_, v___x_1432_, v_contentChanges_1451_, v_sz_1459_, v___x_1460_, v___x_1458_);
v___y_1461_ = _res.v0;
v___y_1462_ = _res.v1;
}
if (v___y_1462_ == 0)
{
lean_object* v_fst_1463_; 
v_fst_1463_ = lean_ctor_get(v___y_1461_, 0);
if (!lean_is_scalar(v_fst_1463_))
{
lean_object* v___x_1487_; uint8_t v_isShared_1488_; uint8_t v_isSharedCheck_1493_; 
lean_inc_ref(v_fst_1463_);
v_isSharedCheck_1493_ = !lean_is_exclusive(v___y_1461_);
if (v_isSharedCheck_1493_ == 0)
{
lean_object* v_unused_1494_; lean_object* v_unused_1495_; 
v_unused_1494_ = lean_ctor_get(v___y_1461_, 1);
lean_dec(v_unused_1494_);
v_unused_1495_ = lean_ctor_get(v___y_1461_, 0);
lean_dec(v_unused_1495_);
v___x_1487_ = v___y_1461_;
v_isShared_1488_ = v_isSharedCheck_1493_;
goto v_resetjp_1486_;
}
else
{
lean_dec(v___y_1461_);
v___x_1487_ = lean_box(0);
v_isShared_1488_ = v_isSharedCheck_1493_;
goto v_resetjp_1486_;
}
v_resetjp_1486_:
{
lean_object* v___x_1490_; 
if (v_isShared_1488_ == 0)
{
lean_ctor_set(v___x_1487_, 1, v_snd_1447_);
v___x_1490_ = v___x_1487_;
goto v_reusejp_1489_;
}
else
{
lean_object* v_reuseFailAlloc_1492_; 
v_reuseFailAlloc_1492_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1492_, 0, v_fst_1463_);
lean_ctor_set(v_reuseFailAlloc_1492_, 1, v_snd_1447_);
v___x_1490_ = v_reuseFailAlloc_1492_;
goto v_reusejp_1489_;
}
v_reusejp_1489_:
{
uint8_t v_tag_1491_; 
v_tag_1491_ = 0;
struct lean_results_1 _res = {v___x_1490_, v_tag_1491_};
return _res;
}
}
}
else
{
lean_object* v_snd_1464_; lean_object* v_snd_1465_; uint8_t v___x_1466_; 
v_snd_1464_ = lean_ctor_get(v___y_1461_, 1);
lean_inc(v_snd_1464_);
lean_dec(v___y_1461_);
v_snd_1465_ = lean_ctor_get(v_snd_1464_, 1);
v___x_1466_ = lean_unbox(v_snd_1465_);
if (v___x_1466_ == 0)
{
lean_object* v_fst_1467_; lean_object* v___x_1469_; uint8_t v_isShared_1470_; uint8_t v_isSharedCheck_1475_; 
v_fst_1467_ = lean_ctor_get(v_snd_1464_, 0);
v_isSharedCheck_1475_ = !lean_is_exclusive(v_snd_1464_);
if (v_isSharedCheck_1475_ == 0)
{
lean_object* v_unused_1476_; 
v_unused_1476_ = lean_ctor_get(v_snd_1464_, 1);
lean_dec(v_unused_1476_);
v___x_1469_ = v_snd_1464_;
v_isShared_1470_ = v_isSharedCheck_1475_;
goto v_resetjp_1468_;
}
else
{
lean_inc(v_fst_1467_);
lean_dec(v_snd_1464_);
v___x_1469_ = lean_box(0);
v_isShared_1470_ = v_isSharedCheck_1475_;
goto v_resetjp_1468_;
}
v_resetjp_1468_:
{
lean_object* v___x_1471_; lean_object* v___x_1473_; 
v___x_1471_ = lean_array_push(v_snd_1447_, v_fst_1467_);
if (v_isShared_1470_ == 0)
{
lean_ctor_set(v___x_1469_, 1, v___x_1471_);
lean_ctor_set(v___x_1469_, 0, v___x_1452_);
v___x_1473_ = v___x_1469_;
goto v_reusejp_1472_;
}
else
{
lean_object* v_reuseFailAlloc_1474_; 
v_reuseFailAlloc_1474_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1474_, 0, v___x_1452_);
lean_ctor_set(v_reuseFailAlloc_1474_, 1, v___x_1471_);
v___x_1473_ = v_reuseFailAlloc_1474_;
goto v_reusejp_1472_;
}
v_reusejp_1472_:
{
v_a_1440_ = v___x_1473_;
goto v___jp_1439_;
}
}
}
else
{
lean_object* v___x_1478_; uint8_t v_isShared_1479_; uint8_t v_isSharedCheck_1483_; 
v_isSharedCheck_1483_ = !lean_is_exclusive(v_snd_1464_);
if (v_isSharedCheck_1483_ == 0)
{
lean_object* v_unused_1484_; lean_object* v_unused_1485_; 
v_unused_1484_ = lean_ctor_get(v_snd_1464_, 1);
lean_dec(v_unused_1484_);
v_unused_1485_ = lean_ctor_get(v_snd_1464_, 0);
lean_dec(v_unused_1485_);
v___x_1478_ = v_snd_1464_;
v_isShared_1479_ = v_isSharedCheck_1483_;
goto v_resetjp_1477_;
}
else
{
lean_dec(v_snd_1464_);
v___x_1478_ = lean_box(0);
v_isShared_1479_ = v_isSharedCheck_1483_;
goto v_resetjp_1477_;
}
v_resetjp_1477_:
{
lean_object* v___x_1481_; 
if (v_isShared_1479_ == 0)
{
lean_ctor_set(v___x_1478_, 1, v_snd_1447_);
lean_ctor_set(v___x_1478_, 0, v___x_1452_);
v___x_1481_ = v___x_1478_;
goto v_reusejp_1480_;
}
else
{
lean_object* v_reuseFailAlloc_1482_; 
v_reuseFailAlloc_1482_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1482_, 0, v___x_1452_);
lean_ctor_set(v_reuseFailAlloc_1482_, 1, v_snd_1447_);
v___x_1481_ = v_reuseFailAlloc_1482_;
goto v_reusejp_1480_;
}
v_reusejp_1480_:
{
v_a_1440_ = v___x_1481_;
goto v___jp_1439_;
}
}
}
}
}
else
{
uint8_t v_tag_1496_; 
lean_dec(v_snd_1447_);
v_tag_1496_ = 1;
struct lean_results_1 _res = {v___y_1461_, v_tag_1496_};
return _res;
}
}
}
}
v___jp_1439_:
{
size_t v___x_1441_; size_t v___x_1442_; 
v___x_1441_ = ((size_t)1ULL);
v___x_1442_ = lean_usize_add(v_i_1435_, v___x_1441_);
v_i_1435_ = v___x_1442_;
v_b_1436_ = v_a_1440_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_handleInlayHintsDidChange_updateOldInlayHints_spec__1___boxed(lean_object* v_p_1500_, lean_object* v___x_1501_, lean_object* v___x_1502_, lean_object* v_as_1503_, lean_object* v_sz_1504_, lean_object* v_i_1505_, lean_object* v_b_1506_, lean_object* v___y_1507_, lean_object* v___y_1508_){
_start:
{
size_t v_sz_boxed_1509_; size_t v_i_boxed_1510_; lean_object* v_res_1511_; 
v_sz_boxed_1509_ = lean_unbox_usize(v_sz_1504_);
lean_dec(v_sz_1504_);
v_i_boxed_1510_ = lean_unbox_usize(v_i_1505_);
lean_dec(v_i_1505_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_handleInlayHintsDidChange_updateOldInlayHints_spec__1(v_p_1500_, v___x_1501_, v___x_1502_, v_as_1503_, v_sz_boxed_1509_, v_i_boxed_1510_, v_b_1506_, v___y_1507_);
v_res_1511_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1511_, 0, _res.v0);
}
lean_dec_ref(v___y_1507_);
lean_dec_ref(v_as_1503_);
lean_dec_ref(v___x_1502_);
lean_dec_ref(v___x_1501_);
lean_dec_ref(v_p_1500_);
return v_res_1511_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_handleInlayHintsDidChange_updateOldInlayHints(lean_object* v_p_1515_, lean_object* v_oldInlayHints_1516_, lean_object* v_a_1517_){
_start:
{
lean_object* v_doc_1519_; lean_object* v_toEditableDocumentCore_1520_; lean_object* v_meta_1521_; lean_object* v_text_1522_; lean_object* v___x_1523_; size_t v_sz_1524_; size_t v___x_1525_; lean_object* v___y_1526_; uint8_t v___y_1527_; 
v_doc_1519_ = lean_ctor_get(v_a_1517_, 1);
v_toEditableDocumentCore_1520_ = lean_ctor_get(v_doc_1519_, 0);
v_meta_1521_ = lean_ctor_get(v_toEditableDocumentCore_1520_, 0);
v_text_1522_ = lean_ctor_get(v_meta_1521_, 3);
v___x_1523_ = ((lean_object*)(l___private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_handleInlayHintsDidChange_updateOldInlayHints___closed__0));
v_sz_1524_ = lean_array_size(v_oldInlayHints_1516_);
v___x_1525_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_handleInlayHintsDidChange_updateOldInlayHints_spec__1(v_p_1515_, v_text_1522_, v_meta_1521_, v_oldInlayHints_1516_, v_sz_1524_, v___x_1525_, v___x_1523_, v_a_1517_);
v___y_1526_ = _res.v0;
v___y_1527_ = _res.v1;
}
if (v___y_1527_ == 0)
{
lean_object* v_fst_1528_; 
v_fst_1528_ = lean_ctor_get(v___y_1526_, 0);
if (!lean_is_scalar(v_fst_1528_))
{
lean_object* v_val_1531_; uint8_t v_tag_1532_; 
lean_inc_ref(v_fst_1528_);
lean_dec(v___y_1526_);
v_val_1531_ = lean_ctor_get(v_fst_1528_, 0);
lean_inc(v_val_1531_);
lean_dec_ref_known(v_fst_1528_, 1);
v_tag_1532_ = 0;
struct lean_results_1 _res = {v_val_1531_, v_tag_1532_};
return _res;
}
else
{
lean_object* v_snd_1529_; uint8_t v_tag_1530_; 
v_snd_1529_ = lean_ctor_get(v___y_1526_, 1);
lean_inc(v_snd_1529_);
lean_dec(v___y_1526_);
v_tag_1530_ = 0;
struct lean_results_1 _res = {v_snd_1529_, v_tag_1530_};
return _res;
}
}
else
{
uint8_t v_tag_1533_; 
v_tag_1533_ = 1;
struct lean_results_1 _res = {v___y_1526_, v_tag_1533_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_handleInlayHintsDidChange_updateOldInlayHints___boxed(lean_object* v_p_1534_, lean_object* v_oldInlayHints_1535_, lean_object* v_a_1536_, lean_object* v_a_1537_){
_start:
{
lean_object* v_res_1538_; 
{
struct lean_results_1 _res = l___private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_handleInlayHintsDidChange_updateOldInlayHints(v_p_1534_, v_oldInlayHints_1535_, v_a_1536_);
v_res_1538_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1538_, 0, _res.v0);
}
lean_dec_ref(v_a_1536_);
lean_dec_ref(v_oldInlayHints_1535_);
lean_dec_ref(v_p_1534_);
return v_res_1538_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_handleInlayHintsDidChange_updateOldInlayHints_spec__0(lean_object* v___x_1539_, lean_object* v___x_1540_, lean_object* v_as_1541_, size_t v_sz_1542_, size_t v_i_1543_, lean_object* v_b_1544_, lean_object* v___y_1545_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_handleInlayHintsDidChange_updateOldInlayHints_spec__0___redArg(v___x_1539_, v___x_1540_, v_as_1541_, v_sz_1542_, v_i_1543_, v_b_1544_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_handleInlayHintsDidChange_updateOldInlayHints_spec__0___boxed(lean_object* v___x_1549_, lean_object* v___x_1550_, lean_object* v_as_1551_, lean_object* v_sz_1552_, lean_object* v_i_1553_, lean_object* v_b_1554_, lean_object* v___y_1555_, lean_object* v___y_1556_){
_start:
{
size_t v_sz_boxed_1557_; size_t v_i_boxed_1558_; lean_object* v_res_1559_; 
v_sz_boxed_1557_ = lean_unbox_usize(v_sz_1552_);
lean_dec(v_sz_1552_);
v_i_boxed_1558_ = lean_unbox_usize(v_i_1553_);
lean_dec(v_i_1553_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_handleInlayHintsDidChange_updateOldInlayHints_spec__0(v___x_1549_, v___x_1550_, v_as_1551_, v_sz_boxed_1557_, v_i_boxed_1558_, v_b_1554_, v___y_1555_);
v_res_1559_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1559_, 0, _res.v0);
}
lean_dec_ref(v___y_1555_);
lean_dec_ref(v_as_1551_);
lean_dec_ref(v___x_1550_);
lean_dec_ref(v___x_1549_);
return v_res_1559_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_handleInlayHintsDidChange_determineLastEditTimestamp_x3f_spec__0_spec__0(lean_object* v_a_1560_, lean_object* v_as_1561_, size_t v_i_1562_, size_t v_stop_1563_){
_start:
{
uint8_t v___x_1564_; 
v___x_1564_ = lean_usize_dec_eq(v_i_1562_, v_stop_1563_);
if (v___x_1564_ == 0)
{
lean_object* v___x_1565_; uint8_t v___x_1566_; 
v___x_1565_ = lean_array_uget_borrowed(v_as_1561_, v_i_1562_);
v___x_1566_ = l_Lean_Elab_instBEqInlayHintTextEdit_beq(v_a_1560_, v___x_1565_);
if (v___x_1566_ == 0)
{
size_t v___x_1567_; size_t v___x_1568_; 
v___x_1567_ = ((size_t)1ULL);
v___x_1568_ = lean_usize_add(v_i_1562_, v___x_1567_);
v_i_1562_ = v___x_1568_;
goto _start;
}
else
{
return v___x_1566_;
}
}
else
{
uint8_t v___x_1570_; 
v___x_1570_ = 0;
return v___x_1570_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_handleInlayHintsDidChange_determineLastEditTimestamp_x3f_spec__0_spec__0___boxed(lean_object* v_a_1571_, lean_object* v_as_1572_, lean_object* v_i_1573_, lean_object* v_stop_1574_){
_start:
{
size_t v_i_boxed_1575_; size_t v_stop_boxed_1576_; uint8_t v_res_1577_; lean_object* v_r_1578_; 
v_i_boxed_1575_ = lean_unbox_usize(v_i_1573_);
lean_dec(v_i_1573_);
v_stop_boxed_1576_ = lean_unbox_usize(v_stop_1574_);
lean_dec(v_stop_1574_);
v_res_1577_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_handleInlayHintsDidChange_determineLastEditTimestamp_x3f_spec__0_spec__0(v_a_1571_, v_as_1572_, v_i_boxed_1575_, v_stop_boxed_1576_);
lean_dec_ref(v_as_1572_);
lean_dec_ref(v_a_1571_);
v_r_1578_ = lean_box(v_res_1577_);
return v_r_1578_;
}
}
LEAN_EXPORT uint8_t l_Array_contains___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_handleInlayHintsDidChange_determineLastEditTimestamp_x3f_spec__0(lean_object* v_as_1579_, lean_object* v_a_1580_){
_start:
{
lean_object* v___x_1581_; lean_object* v___x_1582_; uint8_t v___x_1583_; 
v___x_1581_ = lean_unsigned_to_nat(0u);
v___x_1582_ = lean_array_get_size(v_as_1579_);
v___x_1583_ = lean_nat_dec_lt(v___x_1581_, v___x_1582_);
if (v___x_1583_ == 0)
{
return v___x_1583_;
}
else
{
size_t v___x_1584_; size_t v___x_1585_; uint8_t v___x_1586_; 
v___x_1584_ = ((size_t)0ULL);
v___x_1585_ = lean_usize_of_nat(v___x_1582_);
v___x_1586_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_handleInlayHintsDidChange_determineLastEditTimestamp_x3f_spec__0_spec__0(v_a_1580_, v_as_1579_, v___x_1584_, v___x_1585_);
return v___x_1586_;
}
}
}
LEAN_EXPORT lean_object* l_Array_contains___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_handleInlayHintsDidChange_determineLastEditTimestamp_x3f_spec__0___boxed(lean_object* v_as_1587_, lean_object* v_a_1588_){
_start:
{
uint8_t v_res_1589_; lean_object* v_r_1590_; 
v_res_1589_ = l_Array_contains___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_handleInlayHintsDidChange_determineLastEditTimestamp_x3f_spec__0(v_as_1587_, v_a_1588_);
lean_dec_ref(v_a_1588_);
lean_dec_ref(v_as_1587_);
v_r_1590_ = lean_box(v_res_1589_);
return v_r_1590_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_handleInlayHintsDidChange_determineLastEditTimestamp_x3f_spec__1(lean_object* v___x_1591_, lean_object* v_as_1592_, size_t v_i_1593_, size_t v_stop_1594_){
_start:
{
uint8_t v___x_1595_; 
v___x_1595_ = lean_usize_dec_eq(v_i_1593_, v_stop_1594_);
if (v___x_1595_ == 0)
{
lean_object* v___x_1596_; lean_object* v_textEdits_1597_; uint8_t v___x_1598_; 
v___x_1596_ = lean_array_uget_borrowed(v_as_1592_, v_i_1593_);
v_textEdits_1597_ = lean_ctor_get(v___x_1596_, 3);
v___x_1598_ = l_Array_contains___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_handleInlayHintsDidChange_determineLastEditTimestamp_x3f_spec__0(v_textEdits_1597_, v___x_1591_);
if (v___x_1598_ == 0)
{
size_t v___x_1599_; size_t v___x_1600_; 
v___x_1599_ = ((size_t)1ULL);
v___x_1600_ = lean_usize_add(v_i_1593_, v___x_1599_);
v_i_1593_ = v___x_1600_;
goto _start;
}
else
{
return v___x_1598_;
}
}
else
{
uint8_t v___x_1602_; 
v___x_1602_ = 0;
return v___x_1602_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_handleInlayHintsDidChange_determineLastEditTimestamp_x3f_spec__1___boxed(lean_object* v___x_1603_, lean_object* v_as_1604_, lean_object* v_i_1605_, lean_object* v_stop_1606_){
_start:
{
size_t v_i_boxed_1607_; size_t v_stop_boxed_1608_; uint8_t v_res_1609_; lean_object* v_r_1610_; 
v_i_boxed_1607_ = lean_unbox_usize(v_i_1605_);
lean_dec(v_i_1605_);
v_stop_boxed_1608_ = lean_unbox_usize(v_stop_1606_);
lean_dec(v_stop_1606_);
v_res_1609_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_handleInlayHintsDidChange_determineLastEditTimestamp_x3f_spec__1(v___x_1603_, v_as_1604_, v_i_boxed_1607_, v_stop_boxed_1608_);
lean_dec_ref(v_as_1604_);
lean_dec_ref(v___x_1603_);
v_r_1610_ = lean_box(v_res_1609_);
return v_r_1610_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_handleInlayHintsDidChange_determineLastEditTimestamp_x3f_spec__2(lean_object* v_oldInlayHints_1611_, lean_object* v___x_1612_, lean_object* v___x_1613_, lean_object* v_as_1614_, size_t v_i_1615_, size_t v_stop_1616_){
_start:
{
uint8_t v___x_1621_; 
v___x_1621_ = lean_usize_dec_eq(v_i_1615_, v_stop_1616_);
if (v___x_1621_ == 0)
{
lean_object* v___x_1622_; uint8_t v___x_1623_; uint8_t v___x_1624_; lean_object* v___x_1626_; 
v___x_1622_ = lean_unsigned_to_nat(0u);
v___x_1623_ = lean_nat_dec_lt(v___x_1622_, v___x_1612_);
v___x_1624_ = 1;
v___x_1626_ = lean_array_uget(v_as_1614_, v_i_1615_);
if (lean_obj_tag(v___x_1626_) == 0)
{
lean_object* v_range_1627_; lean_object* v_text_1628_; lean_object* v___x_1630_; uint8_t v_isShared_1631_; uint8_t v_isSharedCheck_1641_; 
v_range_1627_ = lean_ctor_get(v___x_1626_, 0);
v_text_1628_ = lean_ctor_get(v___x_1626_, 1);
v_isSharedCheck_1641_ = !lean_is_exclusive(v___x_1626_);
if (v_isSharedCheck_1641_ == 0)
{
v___x_1630_ = v___x_1626_;
v_isShared_1631_ = v_isSharedCheck_1641_;
goto v_resetjp_1629_;
}
else
{
lean_inc(v_text_1628_);
lean_inc(v_range_1627_);
lean_dec(v___x_1626_);
v___x_1630_ = lean_box(0);
v_isShared_1631_ = v_isSharedCheck_1641_;
goto v_resetjp_1629_;
}
v_resetjp_1629_:
{
lean_object* v___x_1632_; uint8_t v___x_1633_; 
v___x_1632_ = lean_array_get_size(v_oldInlayHints_1611_);
v___x_1633_ = lean_nat_dec_lt(v___x_1622_, v___x_1632_);
if (v___x_1633_ == 0)
{
lean_del_object(v___x_1630_);
lean_dec_ref(v_text_1628_);
lean_dec_ref(v_range_1627_);
goto v___jp_1625_;
}
else
{
if (v___x_1633_ == 0)
{
lean_del_object(v___x_1630_);
lean_dec_ref(v_text_1628_);
lean_dec_ref(v_range_1627_);
return v___x_1624_;
}
else
{
lean_object* v___x_1634_; lean_object* v___x_1636_; 
v___x_1634_ = l_Lean_FileMap_lspRangeToUtf8Range(v___x_1613_, v_range_1627_);
if (v_isShared_1631_ == 0)
{
lean_ctor_set(v___x_1630_, 0, v___x_1634_);
v___x_1636_ = v___x_1630_;
goto v_reusejp_1635_;
}
else
{
lean_object* v_reuseFailAlloc_1640_; 
v_reuseFailAlloc_1640_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1640_, 0, v___x_1634_);
lean_ctor_set(v_reuseFailAlloc_1640_, 1, v_text_1628_);
v___x_1636_ = v_reuseFailAlloc_1640_;
goto v_reusejp_1635_;
}
v_reusejp_1635_:
{
size_t v___x_1637_; size_t v___x_1638_; uint8_t v___x_1639_; 
v___x_1637_ = ((size_t)0ULL);
v___x_1638_ = lean_usize_of_nat(v___x_1632_);
v___x_1639_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_handleInlayHintsDidChange_determineLastEditTimestamp_x3f_spec__1(v___x_1636_, v_oldInlayHints_1611_, v___x_1637_, v___x_1638_);
lean_dec_ref(v___x_1636_);
if (v___x_1639_ == 0)
{
return v___x_1624_;
}
else
{
goto v___jp_1617_;
}
}
}
}
}
}
else
{
lean_dec(v___x_1626_);
goto v___jp_1625_;
}
v___jp_1625_:
{
if (v___x_1623_ == 0)
{
goto v___jp_1617_;
}
else
{
return v___x_1624_;
}
}
}
else
{
uint8_t v___x_1642_; 
v___x_1642_ = 0;
return v___x_1642_;
}
v___jp_1617_:
{
size_t v___x_1618_; size_t v___x_1619_; 
v___x_1618_ = ((size_t)1ULL);
v___x_1619_ = lean_usize_add(v_i_1615_, v___x_1618_);
v_i_1615_ = v___x_1619_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_handleInlayHintsDidChange_determineLastEditTimestamp_x3f_spec__2___boxed(lean_object* v_oldInlayHints_1643_, lean_object* v___x_1644_, lean_object* v___x_1645_, lean_object* v_as_1646_, lean_object* v_i_1647_, lean_object* v_stop_1648_){
_start:
{
size_t v_i_boxed_1649_; size_t v_stop_boxed_1650_; uint8_t v_res_1651_; lean_object* v_r_1652_; 
v_i_boxed_1649_ = lean_unbox_usize(v_i_1647_);
lean_dec(v_i_1647_);
v_stop_boxed_1650_ = lean_unbox_usize(v_stop_1648_);
lean_dec(v_stop_1648_);
v_res_1651_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_handleInlayHintsDidChange_determineLastEditTimestamp_x3f_spec__2(v_oldInlayHints_1643_, v___x_1644_, v___x_1645_, v_as_1646_, v_i_boxed_1649_, v_stop_boxed_1650_);
lean_dec_ref(v_as_1646_);
lean_dec_ref(v___x_1645_);
lean_dec(v___x_1644_);
lean_dec_ref(v_oldInlayHints_1643_);
v_r_1652_ = lean_box(v_res_1651_);
return v_r_1652_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_handleInlayHintsDidChange_determineLastEditTimestamp_x3f(lean_object* v_p_1653_, lean_object* v_oldInlayHints_1654_, lean_object* v_a_1655_){
_start:
{
uint8_t v___y_1658_; lean_object* v_contentChanges_1664_; lean_object* v___x_1665_; lean_object* v___x_1666_; uint8_t v___x_1667_; 
v_contentChanges_1664_ = lean_ctor_get(v_p_1653_, 1);
v___x_1665_ = lean_unsigned_to_nat(0u);
v___x_1666_ = lean_array_get_size(v_contentChanges_1664_);
v___x_1667_ = lean_nat_dec_lt(v___x_1665_, v___x_1666_);
if (v___x_1667_ == 0)
{
uint8_t v___x_1668_; 
v___x_1668_ = 1;
v___y_1658_ = v___x_1668_;
goto v___jp_1657_;
}
else
{
if (v___x_1667_ == 0)
{
v___y_1658_ = v___x_1667_;
goto v___jp_1657_;
}
else
{
lean_object* v_doc_1669_; lean_object* v_toEditableDocumentCore_1670_; lean_object* v_meta_1671_; lean_object* v_text_1672_; size_t v___x_1673_; size_t v___x_1674_; uint8_t v___x_1675_; 
v_doc_1669_ = lean_ctor_get(v_a_1655_, 1);
v_toEditableDocumentCore_1670_ = lean_ctor_get(v_doc_1669_, 0);
v_meta_1671_ = lean_ctor_get(v_toEditableDocumentCore_1670_, 0);
v_text_1672_ = lean_ctor_get(v_meta_1671_, 3);
v___x_1673_ = ((size_t)0ULL);
v___x_1674_ = lean_usize_of_nat(v___x_1666_);
v___x_1675_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_handleInlayHintsDidChange_determineLastEditTimestamp_x3f_spec__2(v_oldInlayHints_1654_, v___x_1666_, v_text_1672_, v_contentChanges_1664_, v___x_1673_, v___x_1674_);
if (v___x_1675_ == 0)
{
v___y_1658_ = v___x_1667_;
goto v___jp_1657_;
}
else
{
uint8_t v___x_1676_; 
v___x_1676_ = 0;
v___y_1658_ = v___x_1676_;
goto v___jp_1657_;
}
}
}
v___jp_1657_:
{
lean_object* v___x_1659_; 
v___x_1659_ = lean_io_mono_ms_now();
if (v___y_1658_ == 0)
{
lean_object* v___x_1660_; uint8_t v_tag_1661_; 
v___x_1660_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1660_, 0, v___x_1659_);
v_tag_1661_ = 0;
struct lean_results_1 _res = {v___x_1660_, v_tag_1661_};
return _res;
}
else
{
lean_object* v___x_1662_; uint8_t v_tag_1663_; 
lean_dec(v___x_1659_);
v___x_1662_ = lean_box(0);
v_tag_1663_ = 0;
struct lean_results_1 _res = {v___x_1662_, v_tag_1663_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_handleInlayHintsDidChange_determineLastEditTimestamp_x3f___boxed(lean_object* v_p_1677_, lean_object* v_oldInlayHints_1678_, lean_object* v_a_1679_, lean_object* v_a_1680_){
_start:
{
lean_object* v_res_1681_; 
{
struct lean_results_1 _res = l___private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_handleInlayHintsDidChange_determineLastEditTimestamp_x3f(v_p_1677_, v_oldInlayHints_1678_, v_a_1679_);
v_res_1681_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1681_, 0, _res.v0);
}
lean_dec_ref(v_a_1679_);
lean_dec_ref(v_oldInlayHints_1678_);
lean_dec_ref(v_p_1677_);
return v_res_1681_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_FileWorker_handleInlayHintsDidChange(lean_object* v_p_1682_, lean_object* v_a_1683_, lean_object* v_a_1684_){
_start:
{
lean_object* v_oldInlayHints_1686_; lean_object* v___x_1688_; uint8_t v_isShared_1689_; uint8_t v_isSharedCheck_1703_; 
v_oldInlayHints_1686_ = lean_ctor_get(v_a_1683_, 0);
v_isSharedCheck_1703_ = !lean_is_exclusive(v_a_1683_);
if (v_isSharedCheck_1703_ == 0)
{
lean_object* v_unused_1704_; lean_object* v_unused_1705_; 
v_unused_1704_ = lean_ctor_get(v_a_1683_, 2);
lean_dec(v_unused_1704_);
v_unused_1705_ = lean_ctor_get(v_a_1683_, 1);
lean_dec(v_unused_1705_);
v___x_1688_ = v_a_1683_;
v_isShared_1689_ = v_isSharedCheck_1703_;
goto v_resetjp_1687_;
}
else
{
lean_inc(v_oldInlayHints_1686_);
lean_dec(v_a_1683_);
v___x_1688_ = lean_box(0);
v_isShared_1689_ = v_isSharedCheck_1703_;
goto v_resetjp_1687_;
}
v_resetjp_1687_:
{
lean_object* v___y_1690_; uint8_t v___y_1691_; 
{
struct lean_results_1 _res = l___private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_handleInlayHintsDidChange_updateOldInlayHints(v_p_1682_, v_oldInlayHints_1686_, v_a_1684_);
v___y_1690_ = _res.v0;
v___y_1691_ = _res.v1;
}
if (v___y_1691_ == 0)
{
lean_object* v___y_1692_; uint8_t v___y_1693_; lean_object* v___x_1694_; uint8_t v___x_1695_; lean_object* v___x_1697_; 
{
struct lean_results_1 _res = l___private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_handleInlayHintsDidChange_determineLastEditTimestamp_x3f(v_p_1682_, v_oldInlayHints_1686_, v_a_1684_);
v___y_1692_ = _res.v0;
v___y_1693_ = _res.v1;
}
lean_dec_ref(v_oldInlayHints_1686_);
v___x_1694_ = lean_unsigned_to_nat(0u);
v___x_1695_ = 1;
if (v_isShared_1689_ == 0)
{
lean_ctor_set(v___x_1688_, 2, v___y_1692_);
lean_ctor_set(v___x_1688_, 1, v___x_1694_);
lean_ctor_set(v___x_1688_, 0, v___y_1690_);
v___x_1697_ = v___x_1688_;
goto v_reusejp_1696_;
}
else
{
lean_object* v_reuseFailAlloc_1701_; 
v_reuseFailAlloc_1701_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_1701_, 0, v___y_1690_);
lean_ctor_set(v_reuseFailAlloc_1701_, 1, v___x_1694_);
lean_ctor_set(v_reuseFailAlloc_1701_, 2, v___y_1692_);
v___x_1697_ = v_reuseFailAlloc_1701_;
goto v_reusejp_1696_;
}
v_reusejp_1696_:
{
lean_object* v___x_1698_; lean_object* v___x_1699_; uint8_t v_tag_1700_; 
lean_ctor_set_uint8(v___x_1697_, sizeof(void*)*3, v___x_1695_);
v___x_1698_ = lean_box(0);
v___x_1699_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1699_, 0, v___x_1698_);
lean_ctor_set(v___x_1699_, 1, v___x_1697_);
v_tag_1700_ = 0;
struct lean_results_1 _res = {v___x_1699_, v_tag_1700_};
return _res;
}
}
else
{
uint8_t v_tag_1702_; 
lean_del_object(v___x_1688_);
lean_dec_ref(v_oldInlayHints_1686_);
v_tag_1702_ = 1;
struct lean_results_1 _res = {v___y_1690_, v_tag_1702_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_handleInlayHintsDidChange___boxed(lean_object* v_p_1706_, lean_object* v_a_1707_, lean_object* v_a_1708_, lean_object* v_a_1709_){
_start:
{
lean_object* v_res_1710_; 
{
struct lean_results_1 _res = l_Lean_Server_FileWorker_handleInlayHintsDidChange(v_p_1706_, v_a_1707_, v_a_1708_);
v_res_1710_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1710_, 0, _res.v0);
}
lean_dec_ref(v_a_1708_);
lean_dec_ref(v_p_1706_);
return v_res_1710_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___lam__3(lean_object* v___x_1711_, lean_object* v_x_1712_){
_start:
{
return v___x_1711_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___lam__3___boxed(lean_object* v___x_1713_, lean_object* v_x_1714_){
_start:
{
lean_object* v_res_1715_; 
v_res_1715_ = l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___lam__3(v___x_1713_, v_x_1714_);
lean_dec_ref(v_x_1714_);
return v_res_1715_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__8_spec__11_spec__12_spec__13___redArg(lean_object* v_x_1716_, lean_object* v_x_1717_, lean_object* v_x_1718_, lean_object* v_x_1719_){
_start:
{
lean_object* v_ks_1720_; lean_object* v_vs_1721_; lean_object* v___x_1723_; uint8_t v_isShared_1724_; uint8_t v_isSharedCheck_1745_; 
v_ks_1720_ = lean_ctor_get(v_x_1716_, 0);
v_vs_1721_ = lean_ctor_get(v_x_1716_, 1);
v_isSharedCheck_1745_ = !lean_is_exclusive(v_x_1716_);
if (v_isSharedCheck_1745_ == 0)
{
v___x_1723_ = v_x_1716_;
v_isShared_1724_ = v_isSharedCheck_1745_;
goto v_resetjp_1722_;
}
else
{
lean_inc(v_vs_1721_);
lean_inc(v_ks_1720_);
lean_dec(v_x_1716_);
v___x_1723_ = lean_box(0);
v_isShared_1724_ = v_isSharedCheck_1745_;
goto v_resetjp_1722_;
}
v_resetjp_1722_:
{
lean_object* v___x_1725_; uint8_t v___x_1726_; 
v___x_1725_ = lean_array_get_size(v_ks_1720_);
v___x_1726_ = lean_nat_dec_lt(v_x_1717_, v___x_1725_);
if (v___x_1726_ == 0)
{
lean_object* v___x_1727_; lean_object* v___x_1728_; lean_object* v___x_1730_; 
lean_dec(v_x_1717_);
v___x_1727_ = lean_array_push(v_ks_1720_, v_x_1718_);
v___x_1728_ = lean_array_push(v_vs_1721_, v_x_1719_);
if (v_isShared_1724_ == 0)
{
lean_ctor_set(v___x_1723_, 1, v___x_1728_);
lean_ctor_set(v___x_1723_, 0, v___x_1727_);
v___x_1730_ = v___x_1723_;
goto v_reusejp_1729_;
}
else
{
lean_object* v_reuseFailAlloc_1731_; 
v_reuseFailAlloc_1731_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1731_, 0, v___x_1727_);
lean_ctor_set(v_reuseFailAlloc_1731_, 1, v___x_1728_);
v___x_1730_ = v_reuseFailAlloc_1731_;
goto v_reusejp_1729_;
}
v_reusejp_1729_:
{
return v___x_1730_;
}
}
else
{
lean_object* v_k_x27_1732_; uint8_t v___x_1733_; 
v_k_x27_1732_ = lean_array_fget_borrowed(v_ks_1720_, v_x_1717_);
v___x_1733_ = lean_string_dec_eq(v_x_1718_, v_k_x27_1732_);
if (v___x_1733_ == 0)
{
lean_object* v___x_1735_; 
if (v_isShared_1724_ == 0)
{
v___x_1735_ = v___x_1723_;
goto v_reusejp_1734_;
}
else
{
lean_object* v_reuseFailAlloc_1739_; 
v_reuseFailAlloc_1739_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1739_, 0, v_ks_1720_);
lean_ctor_set(v_reuseFailAlloc_1739_, 1, v_vs_1721_);
v___x_1735_ = v_reuseFailAlloc_1739_;
goto v_reusejp_1734_;
}
v_reusejp_1734_:
{
lean_object* v___x_1736_; lean_object* v___x_1737_; 
v___x_1736_ = lean_unsigned_to_nat(1u);
v___x_1737_ = lean_nat_add(v_x_1717_, v___x_1736_);
lean_dec(v_x_1717_);
v_x_1716_ = v___x_1735_;
v_x_1717_ = v___x_1737_;
goto _start;
}
}
else
{
lean_object* v___x_1740_; lean_object* v___x_1741_; lean_object* v___x_1743_; 
v___x_1740_ = lean_array_fset(v_ks_1720_, v_x_1717_, v_x_1718_);
v___x_1741_ = lean_array_fset(v_vs_1721_, v_x_1717_, v_x_1719_);
lean_dec(v_x_1717_);
if (v_isShared_1724_ == 0)
{
lean_ctor_set(v___x_1723_, 1, v___x_1741_);
lean_ctor_set(v___x_1723_, 0, v___x_1740_);
v___x_1743_ = v___x_1723_;
goto v_reusejp_1742_;
}
else
{
lean_object* v_reuseFailAlloc_1744_; 
v_reuseFailAlloc_1744_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1744_, 0, v___x_1740_);
lean_ctor_set(v_reuseFailAlloc_1744_, 1, v___x_1741_);
v___x_1743_ = v_reuseFailAlloc_1744_;
goto v_reusejp_1742_;
}
v_reusejp_1742_:
{
return v___x_1743_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__8_spec__11_spec__12___redArg(lean_object* v_n_1746_, lean_object* v_k_1747_, lean_object* v_v_1748_){
_start:
{
lean_object* v___x_1749_; lean_object* v___x_1750_; 
v___x_1749_ = lean_unsigned_to_nat(0u);
v___x_1750_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__8_spec__11_spec__12_spec__13___redArg(v_n_1746_, v___x_1749_, v_k_1747_, v_v_1748_);
return v___x_1750_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__8_spec__11___redArg___closed__0(void){
_start:
{
lean_object* v___x_1751_; 
v___x_1751_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_1751_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__8_spec__11___redArg(lean_object* v_x_1752_, size_t v_x_1753_, size_t v_x_1754_, lean_object* v_x_1755_, lean_object* v_x_1756_){
_start:
{
if (lean_ptr_tag(v_x_1752_) == 0)
{
lean_object* v_es_1757_; size_t v___x_1758_; size_t v___x_1759_; lean_object* v_j_1760_; lean_object* v___x_1761_; uint8_t v___x_1762_; 
v_es_1757_ = lean_ctor_get(v_x_1752_, 0);
v___x_1758_ = ((size_t)31ULL);
v___x_1759_ = lean_usize_land(v_x_1753_, v___x_1758_);
v_j_1760_ = lean_usize_to_nat(v___x_1759_);
v___x_1761_ = lean_array_get_size(v_es_1757_);
v___x_1762_ = lean_nat_dec_lt(v_j_1760_, v___x_1761_);
if (v___x_1762_ == 0)
{
lean_dec(v_j_1760_);
lean_dec(v_x_1756_);
lean_dec_ref(v_x_1755_);
return v_x_1752_;
}
else
{
lean_object* v___x_1764_; uint8_t v_isShared_1765_; uint8_t v_isSharedCheck_1802_; 
lean_inc_ref(v_es_1757_);
v_isSharedCheck_1802_ = !lean_is_exclusive(v_x_1752_);
if (v_isSharedCheck_1802_ == 0)
{
lean_object* v_unused_1803_; 
v_unused_1803_ = lean_ctor_get(v_x_1752_, 0);
lean_dec(v_unused_1803_);
v___x_1764_ = v_x_1752_;
v_isShared_1765_ = v_isSharedCheck_1802_;
goto v_resetjp_1763_;
}
else
{
lean_dec(v_x_1752_);
v___x_1764_ = lean_box(0);
v_isShared_1765_ = v_isSharedCheck_1802_;
goto v_resetjp_1763_;
}
v_resetjp_1763_:
{
lean_object* v_xs_1766_; lean_object* v_v_1767_; lean_object* v___x_1768_; lean_object* v_xs_x27_1769_; lean_object* v___y_1771_; 
v_xs_1766_ = lean_ensure_exclusive_array(v_es_1757_);
v_v_1767_ = lean_array_fget_borrowed(v_xs_1766_, v_j_1760_);
v___x_1768_ = lean_box(0);
v_xs_x27_1769_ = lean_array_fset_exclusive_no_dec(v_xs_1766_, v_j_1760_, v___x_1768_);
switch(lean_obj_tag(v_v_1767_))
{
case 0:
{
lean_object* v_key_1776_; lean_object* v_val_1777_; lean_object* v___x_1779_; uint8_t v_isShared_1780_; uint8_t v_isSharedCheck_1787_; 
v_key_1776_ = lean_ctor_get(v_v_1767_, 0);
v_val_1777_ = lean_ctor_get(v_v_1767_, 1);
v_isSharedCheck_1787_ = !lean_is_exclusive(v_v_1767_);
if (v_isSharedCheck_1787_ == 0)
{
v___x_1779_ = v_v_1767_;
v_isShared_1780_ = v_isSharedCheck_1787_;
goto v_resetjp_1778_;
}
else
{
lean_inc(v_val_1777_);
lean_inc(v_key_1776_);
lean_dec(v_v_1767_);
v___x_1779_ = lean_box(0);
v_isShared_1780_ = v_isSharedCheck_1787_;
goto v_resetjp_1778_;
}
v_resetjp_1778_:
{
uint8_t v___x_1781_; 
v___x_1781_ = lean_string_dec_eq(v_x_1755_, v_key_1776_);
if (v___x_1781_ == 0)
{
lean_object* v___x_1782_; lean_object* v___x_1783_; 
lean_del_object(v___x_1779_);
v___x_1782_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_1776_, v_val_1777_, v_x_1755_, v_x_1756_);
v___x_1783_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1783_, 0, v___x_1782_);
v___y_1771_ = v___x_1783_;
goto v___jp_1770_;
}
else
{
lean_object* v___x_1785_; 
lean_dec(v_val_1777_);
lean_dec(v_key_1776_);
if (v_isShared_1780_ == 0)
{
lean_ctor_set(v___x_1779_, 1, v_x_1756_);
lean_ctor_set(v___x_1779_, 0, v_x_1755_);
v___x_1785_ = v___x_1779_;
goto v_reusejp_1784_;
}
else
{
lean_object* v_reuseFailAlloc_1786_; 
v_reuseFailAlloc_1786_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1786_, 0, v_x_1755_);
lean_ctor_set(v_reuseFailAlloc_1786_, 1, v_x_1756_);
v___x_1785_ = v_reuseFailAlloc_1786_;
goto v_reusejp_1784_;
}
v_reusejp_1784_:
{
v___y_1771_ = v___x_1785_;
goto v___jp_1770_;
}
}
}
}
case 1:
{
lean_object* v_node_1788_; lean_object* v___x_1790_; uint8_t v_isShared_1791_; uint8_t v_isSharedCheck_1800_; 
v_node_1788_ = lean_ctor_get(v_v_1767_, 0);
v_isSharedCheck_1800_ = !lean_is_exclusive(v_v_1767_);
if (v_isSharedCheck_1800_ == 0)
{
v___x_1790_ = v_v_1767_;
v_isShared_1791_ = v_isSharedCheck_1800_;
goto v_resetjp_1789_;
}
else
{
lean_inc(v_node_1788_);
lean_dec(v_v_1767_);
v___x_1790_ = lean_box(0);
v_isShared_1791_ = v_isSharedCheck_1800_;
goto v_resetjp_1789_;
}
v_resetjp_1789_:
{
size_t v___x_1792_; size_t v___x_1793_; size_t v___x_1794_; size_t v___x_1795_; lean_object* v___x_1796_; lean_object* v___x_1798_; 
v___x_1792_ = ((size_t)5ULL);
v___x_1793_ = lean_usize_shift_right(v_x_1753_, v___x_1792_);
v___x_1794_ = ((size_t)1ULL);
v___x_1795_ = lean_usize_add(v_x_1754_, v___x_1794_);
v___x_1796_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__8_spec__11___redArg(v_node_1788_, v___x_1793_, v___x_1795_, v_x_1755_, v_x_1756_);
if (v_isShared_1791_ == 0)
{
lean_ctor_set(v___x_1790_, 0, v___x_1796_);
v___x_1798_ = v___x_1790_;
goto v_reusejp_1797_;
}
else
{
lean_object* v_reuseFailAlloc_1799_; 
v_reuseFailAlloc_1799_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1799_, 0, v___x_1796_);
v___x_1798_ = v_reuseFailAlloc_1799_;
goto v_reusejp_1797_;
}
v_reusejp_1797_:
{
v___y_1771_ = v___x_1798_;
goto v___jp_1770_;
}
}
}
case 2:
{
lean_object* v___x_1801_; 
v___x_1801_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1801_, 0, v_x_1755_);
lean_ctor_set(v___x_1801_, 1, v_x_1756_);
v___y_1771_ = v___x_1801_;
goto v___jp_1770_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1770_:
{
lean_object* v___x_1772_; lean_object* v___x_1774_; 
v___x_1772_ = lean_array_fset(v_xs_x27_1769_, v_j_1760_, v___y_1771_);
lean_dec(v_j_1760_);
if (v_isShared_1765_ == 0)
{
lean_ctor_set(v___x_1764_, 0, v___x_1772_);
v___x_1774_ = v___x_1764_;
goto v_reusejp_1773_;
}
else
{
lean_object* v_reuseFailAlloc_1775_; 
v_reuseFailAlloc_1775_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1775_, 0, v___x_1772_);
v___x_1774_ = v_reuseFailAlloc_1775_;
goto v_reusejp_1773_;
}
v_reusejp_1773_:
{
return v___x_1774_;
}
}
}
}
}
else
{
lean_object* v_ks_1804_; lean_object* v_vs_1805_; lean_object* v___x_1807_; uint8_t v_isShared_1808_; uint8_t v_isSharedCheck_1823_; 
v_ks_1804_ = lean_ctor_get(v_x_1752_, 0);
v_vs_1805_ = lean_ctor_get(v_x_1752_, 1);
v_isSharedCheck_1823_ = !lean_is_exclusive(v_x_1752_);
if (v_isSharedCheck_1823_ == 0)
{
v___x_1807_ = v_x_1752_;
v_isShared_1808_ = v_isSharedCheck_1823_;
goto v_resetjp_1806_;
}
else
{
lean_inc(v_vs_1805_);
lean_inc(v_ks_1804_);
lean_dec(v_x_1752_);
v___x_1807_ = lean_box(0);
v_isShared_1808_ = v_isSharedCheck_1823_;
goto v_resetjp_1806_;
}
v_resetjp_1806_:
{
lean_object* v___x_1810_; 
if (v_isShared_1808_ == 0)
{
v___x_1810_ = v___x_1807_;
goto v_reusejp_1809_;
}
else
{
lean_object* v_reuseFailAlloc_1822_; 
v_reuseFailAlloc_1822_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1822_, 0, v_ks_1804_);
lean_ctor_set(v_reuseFailAlloc_1822_, 1, v_vs_1805_);
v___x_1810_ = v_reuseFailAlloc_1822_;
goto v_reusejp_1809_;
}
v_reusejp_1809_:
{
lean_object* v_newNode_1811_; size_t v___x_1812_; uint8_t v___x_1813_; 
v_newNode_1811_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__8_spec__11_spec__12___redArg(v___x_1810_, v_x_1755_, v_x_1756_);
v___x_1812_ = ((size_t)7ULL);
v___x_1813_ = lean_usize_dec_le(v___x_1812_, v_x_1754_);
if (v___x_1813_ == 0)
{
lean_object* v___x_1814_; lean_object* v___x_1815_; uint8_t v___x_1816_; 
v___x_1814_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_1811_);
v___x_1815_ = lean_unsigned_to_nat(4u);
v___x_1816_ = lean_nat_dec_lt(v___x_1814_, v___x_1815_);
lean_dec(v___x_1814_);
if (v___x_1816_ == 0)
{
lean_object* v_ks_1817_; lean_object* v_vs_1818_; lean_object* v___x_1819_; lean_object* v___x_1820_; lean_object* v___x_1821_; 
v_ks_1817_ = lean_ctor_get(v_newNode_1811_, 0);
lean_inc_ref(v_ks_1817_);
v_vs_1818_ = lean_ctor_get(v_newNode_1811_, 1);
lean_inc_ref(v_vs_1818_);
lean_dec_ref(v_newNode_1811_);
v___x_1819_ = lean_unsigned_to_nat(0u);
v___x_1820_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__8_spec__11___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__8_spec__11___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__8_spec__11___redArg___closed__0);
v___x_1821_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__8_spec__11_spec__13___redArg(v_x_1754_, v_ks_1817_, v_vs_1818_, v___x_1819_, v___x_1820_);
lean_dec_ref(v_vs_1818_);
lean_dec_ref(v_ks_1817_);
return v___x_1821_;
}
else
{
return v_newNode_1811_;
}
}
else
{
return v_newNode_1811_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__8_spec__11_spec__13___redArg(size_t v_depth_1824_, lean_object* v_keys_1825_, lean_object* v_vals_1826_, lean_object* v_i_1827_, lean_object* v_entries_1828_){
_start:
{
lean_object* v___x_1829_; uint8_t v___x_1830_; 
v___x_1829_ = lean_array_get_size(v_keys_1825_);
v___x_1830_ = lean_nat_dec_lt(v_i_1827_, v___x_1829_);
if (v___x_1830_ == 0)
{
lean_dec(v_i_1827_);
return v_entries_1828_;
}
else
{
lean_object* v_k_1831_; lean_object* v_v_1832_; uint64_t v___x_1833_; size_t v_h_1834_; size_t v___x_1835_; lean_object* v___x_1836_; size_t v___x_1837_; size_t v___x_1838_; size_t v___x_1839_; size_t v_h_1840_; lean_object* v___x_1841_; lean_object* v___x_1842_; 
v_k_1831_ = lean_array_fget_borrowed(v_keys_1825_, v_i_1827_);
v_v_1832_ = lean_array_fget_borrowed(v_vals_1826_, v_i_1827_);
v___x_1833_ = lean_string_hash(v_k_1831_);
v_h_1834_ = lean_uint64_to_usize(v___x_1833_);
v___x_1835_ = ((size_t)5ULL);
v___x_1836_ = lean_unsigned_to_nat(1u);
v___x_1837_ = ((size_t)1ULL);
v___x_1838_ = lean_usize_sub(v_depth_1824_, v___x_1837_);
v___x_1839_ = lean_usize_mul(v___x_1835_, v___x_1838_);
v_h_1840_ = lean_usize_shift_right(v_h_1834_, v___x_1839_);
v___x_1841_ = lean_nat_add(v_i_1827_, v___x_1836_);
lean_dec(v_i_1827_);
lean_inc(v_v_1832_);
lean_inc(v_k_1831_);
v___x_1842_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__8_spec__11___redArg(v_entries_1828_, v_h_1840_, v_depth_1824_, v_k_1831_, v_v_1832_);
v_i_1827_ = v___x_1841_;
v_entries_1828_ = v___x_1842_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__8_spec__11_spec__13___redArg___boxed(lean_object* v_depth_1844_, lean_object* v_keys_1845_, lean_object* v_vals_1846_, lean_object* v_i_1847_, lean_object* v_entries_1848_){
_start:
{
size_t v_depth_boxed_1849_; lean_object* v_res_1850_; 
v_depth_boxed_1849_ = lean_unbox_usize(v_depth_1844_);
lean_dec(v_depth_1844_);
v_res_1850_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__8_spec__11_spec__13___redArg(v_depth_boxed_1849_, v_keys_1845_, v_vals_1846_, v_i_1847_, v_entries_1848_);
lean_dec_ref(v_vals_1846_);
lean_dec_ref(v_keys_1845_);
return v_res_1850_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__8_spec__11___redArg___boxed(lean_object* v_x_1851_, lean_object* v_x_1852_, lean_object* v_x_1853_, lean_object* v_x_1854_, lean_object* v_x_1855_){
_start:
{
size_t v_x_2302__boxed_1856_; size_t v_x_2303__boxed_1857_; lean_object* v_res_1858_; 
v_x_2302__boxed_1856_ = lean_unbox_usize(v_x_1852_);
lean_dec(v_x_1852_);
v_x_2303__boxed_1857_ = lean_unbox_usize(v_x_1853_);
lean_dec(v_x_1853_);
v_res_1858_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__8_spec__11___redArg(v_x_1851_, v_x_2302__boxed_1856_, v_x_2303__boxed_1857_, v_x_1854_, v_x_1855_);
return v_res_1858_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__8___redArg(lean_object* v_x_1859_, lean_object* v_x_1860_, lean_object* v_x_1861_){
_start:
{
uint64_t v___x_1862_; size_t v___x_1863_; size_t v___x_1864_; lean_object* v___x_1865_; 
v___x_1862_ = lean_string_hash(v_x_1860_);
v___x_1863_ = lean_uint64_to_usize(v___x_1862_);
v___x_1864_ = ((size_t)1ULL);
v___x_1865_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__8_spec__11___redArg(v_x_1859_, v___x_1863_, v___x_1864_, v_x_1860_, v_x_1861_);
return v___x_1865_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Mutex_atomically___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__7___redArg___lam__0(lean_object* v_mutex_1866_, lean_object* v_a_x3f_1867_){
_start:
{
lean_object* v___x_1869_; uint8_t v_tag_1870_; 
v___x_1869_ = lean_io_basemutex_unlock(v_mutex_1866_);
v_tag_1870_ = 0;
struct lean_results_1 _res = {v___x_1869_, v_tag_1870_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__7___redArg___lam__0___boxed(lean_object* v_mutex_1871_, lean_object* v_a_x3f_1872_, lean_object* v___y_1873_){
_start:
{
lean_object* v_res_1874_; 
{
struct lean_results_1 _res = l_Std_Mutex_atomically___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__7___redArg___lam__0(v_mutex_1871_, v_a_x3f_1872_);
v_res_1874_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1874_, 0, _res.v0);
}
lean_dec(v_a_x3f_1872_);
lean_dec(v_mutex_1871_);
return v_res_1874_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Mutex_atomically___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__7___redArg(lean_object* v_mutex_1875_, lean_object* v_k_1876_, lean_object* v___y_1877_){
_start:
{
lean_object* v_ref_1879_; lean_object* v_mutex_1880_; lean_object* v___x_1881_; lean_object* v___x_1882_; 
v_ref_1879_ = lean_ctor_get(v_mutex_1875_, 0);
lean_inc(v_ref_1879_);
v_mutex_1880_ = lean_ctor_get(v_mutex_1875_, 1);
lean_inc(v_mutex_1880_);
lean_dec_ref(v_mutex_1875_);
v___x_1881_ = lean_io_basemutex_lock(v_mutex_1880_);
lean_inc_ref(v___y_1877_);
v___x_1882_ = lean_apply_3(v_k_1876_, v_ref_1879_, v___y_1877_, lean_box(0));
if (lean_ptr_tag(v___x_1882_) == 0)
{
lean_object* v_a_1883_; lean_object* v___x_1885_; uint8_t v_isShared_1886_; uint8_t v_isSharedCheck_1893_; 
v_a_1883_ = lean_ctor_get(v___x_1882_, 0);
v_isSharedCheck_1893_ = !lean_is_exclusive(v___x_1882_);
if (v_isSharedCheck_1893_ == 0)
{
v___x_1885_ = v___x_1882_;
v_isShared_1886_ = v_isSharedCheck_1893_;
goto v_resetjp_1884_;
}
else
{
lean_inc(v_a_1883_);
lean_dec(v___x_1882_);
v___x_1885_ = lean_box(0);
v_isShared_1886_ = v_isSharedCheck_1893_;
goto v_resetjp_1884_;
}
v_resetjp_1884_:
{
lean_object* v___x_1888_; 
lean_inc(v_a_1883_);
if (v_isShared_1886_ == 0)
{
lean_ctor_set_tag(v___x_1885_, 1);
v___x_1888_ = v___x_1885_;
goto v_reusejp_1887_;
}
else
{
lean_object* v_reuseFailAlloc_1892_; 
v_reuseFailAlloc_1892_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1892_, 0, v_a_1883_);
v___x_1888_ = v_reuseFailAlloc_1892_;
goto v_reusejp_1887_;
}
v_reusejp_1887_:
{
lean_object* v___y_1889_; uint8_t v___y_1890_; uint8_t v_tag_1891_; 
{
struct lean_results_1 _res = l_Std_Mutex_atomically___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__7___redArg___lam__0(v_mutex_1880_, v___x_1888_);
v___y_1889_ = _res.v0;
v___y_1890_ = _res.v1;
}
lean_dec_ref(v___x_1888_);
lean_dec(v_mutex_1880_);
lean_dec(v___y_1889_);
v_tag_1891_ = 0;
struct lean_results_1 _res = {v_a_1883_, v_tag_1891_};
return _res;
}
}
}
else
{
lean_object* v_a_1894_; lean_object* v___x_1895_; lean_object* v___y_1896_; uint8_t v___y_1897_; uint8_t v_tag_1898_; 
v_a_1894_ = lean_ctor_get(v___x_1882_, 0);
lean_inc(v_a_1894_);
lean_dec_ref_known(v___x_1882_, 1);
v___x_1895_ = lean_box(0);
{
struct lean_results_1 _res = l_Std_Mutex_atomically___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__7___redArg___lam__0(v_mutex_1880_, v___x_1895_);
v___y_1896_ = _res.v0;
v___y_1897_ = _res.v1;
}
lean_dec(v_mutex_1880_);
lean_dec(v___y_1896_);
v_tag_1898_ = 1;
struct lean_results_1 _res = {v_a_1894_, v_tag_1898_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__7___redArg___boxed(lean_object* v_mutex_1899_, lean_object* v_k_1900_, lean_object* v___y_1901_, lean_object* v___y_1902_){
_start:
{
lean_object* v_res_1903_; 
{
struct lean_results_1 _res = l_Std_Mutex_atomically___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__7___redArg(v_mutex_1899_, v_k_1900_, v___y_1901_);
v_res_1903_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1903_, 0, _res.v0);
}
lean_dec_ref(v___y_1901_);
return v_res_1903_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___lam__8(lean_object* v_val_1904_, lean_object* v___f_1905_, lean_object* v_param_1906_, lean_object* v___x_1907_, lean_object* v_x_1908_, lean_object* v___y_1909_){
_start:
{
lean_object* v___x_1911_; lean_object* v___x_1912_; 
v___x_1911_ = lean_st_ref_get(v_val_1904_);
lean_inc_ref(v___y_1909_);
v___x_1912_ = lean_apply_4(v___f_1905_, v_param_1906_, v___x_1911_, v___y_1909_, lean_box(0));
if (lean_ptr_tag(v___x_1912_) == 0)
{
lean_object* v_a_1913_; lean_object* v_snd_1914_; lean_object* v___x_1915_; uint8_t v_tag_1916_; 
v_a_1913_ = lean_ctor_get(v___x_1912_, 0);
lean_inc(v_a_1913_);
lean_dec_ref_known(v___x_1912_, 1);
v_snd_1914_ = lean_ctor_get(v_a_1913_, 1);
lean_inc(v_snd_1914_);
lean_dec(v_a_1913_);
v___x_1915_ = lean_st_ref_swap(v_val_1904_, v_snd_1914_);
lean_dec(v___x_1915_);
v_tag_1916_ = 0;
struct lean_results_1 _res = {v___x_1907_, v_tag_1916_};
return _res;
}
else
{
lean_object* v_a_1917_; uint8_t v_tag_1918_; 
v_a_1917_ = lean_ctor_get(v___x_1912_, 0);
lean_inc(v_a_1917_);
lean_dec_ref_known(v___x_1912_, 1);
v_tag_1918_ = 1;
struct lean_results_1 _res = {v_a_1917_, v_tag_1918_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___lam__8___boxed(lean_object* v_val_1919_, lean_object* v___f_1920_, lean_object* v_param_1921_, lean_object* v___x_1922_, lean_object* v_x_1923_, lean_object* v___y_1924_, lean_object* v___y_1925_){
_start:
{
lean_object* v_res_1926_; 
{
struct lean_results_1 _res = l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___lam__8(v_val_1919_, v___f_1920_, v_param_1921_, v___x_1922_, v_x_1923_, v___y_1924_);
v_res_1926_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1926_, 0, _res.v0);
}
lean_dec_ref(v___y_1924_);
lean_dec(v_val_1919_);
return v_res_1926_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___lam__9(lean_object* v___f_1927_, lean_object* v___f_1928_, lean_object* v___x_1929_, lean_object* v___y_1930_, lean_object* v___y_1931_){
_start:
{
lean_object* v___x_1933_; lean_object* v___y_1934_; uint8_t v___y_1935_; 
v___x_1933_ = lean_st_ref_get(v___y_1930_);
{
struct lean_results_1 _res = l_Lean_Server_RequestM_mapTaskCostly___redArg(v___x_1933_, v___f_1927_, v___y_1931_);
v___y_1934_ = _res.v0;
v___y_1935_ = _res.v1;
}
if (v___y_1935_ == 0)
{
lean_object* v___x_1936_; lean_object* v___x_1937_; uint8_t v_tag_1938_; 
v___x_1936_ = l_Lean_Server_ServerTask_mapCheap___redArg(v___f_1928_, v___y_1934_);
v___x_1937_ = lean_st_ref_swap(v___y_1930_, v___x_1936_);
lean_dec(v___x_1937_);
v_tag_1938_ = 0;
struct lean_results_1 _res = {v___x_1929_, v_tag_1938_};
return _res;
}
else
{
uint8_t v_tag_1939_; 
lean_dec_ref(v___f_1928_);
v_tag_1939_ = 1;
struct lean_results_1 _res = {v___y_1934_, v_tag_1939_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___lam__9___boxed(lean_object* v___f_1940_, lean_object* v___f_1941_, lean_object* v___x_1942_, lean_object* v___y_1943_, lean_object* v___y_1944_, lean_object* v___y_1945_){
_start:
{
lean_object* v_res_1946_; 
{
struct lean_results_1 _res = l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___lam__9(v___f_1940_, v___f_1941_, v___x_1942_, v___y_1943_, v___y_1944_);
v_res_1946_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1946_, 0, _res.v0);
}
lean_dec_ref(v___y_1944_);
lean_dec(v___y_1943_);
return v_res_1946_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___lam__10(lean_object* v_val_1947_, lean_object* v___f_1948_, lean_object* v___x_1949_, lean_object* v___f_1950_, lean_object* v_val_1951_, lean_object* v_param_1952_, lean_object* v___y_1953_){
_start:
{
lean_object* v___f_1955_; lean_object* v___f_1956_; 
v___f_1955_ = lean_alloc_closure((void*)(l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___lam__8___boxed), 7, 4);
lean_closure_set(v___f_1955_, 0, v_val_1947_);
lean_closure_set(v___f_1955_, 1, v___f_1948_);
lean_closure_set(v___f_1955_, 2, v_param_1952_);
lean_closure_set(v___f_1955_, 3, v___x_1949_);
v___f_1956_ = lean_alloc_closure((void*)(l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___lam__9___boxed), 6, 3);
lean_closure_set(v___f_1956_, 0, v___f_1955_);
lean_closure_set(v___f_1956_, 1, v___f_1950_);
lean_closure_set(v___f_1956_, 2, v___x_1949_);
return l_Std_Mutex_atomically___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__7___redArg(v_val_1951_, v___f_1956_, v___y_1953_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___lam__10___boxed(lean_object* v_val_1959_, lean_object* v___f_1960_, lean_object* v___x_1961_, lean_object* v___f_1962_, lean_object* v_val_1963_, lean_object* v_param_1964_, lean_object* v___y_1965_, lean_object* v___y_1966_){
_start:
{
lean_object* v_res_1967_; 
{
struct lean_results_1 _res = l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___lam__10(v_val_1959_, v___f_1960_, v___x_1961_, v___f_1962_, v_val_1963_, v_param_1964_, v___y_1965_);
v_res_1967_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1967_, 0, _res.v0);
}
lean_dec_ref(v___y_1965_);
return v_res_1967_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___lam__4(lean_object* v___x_1968_, lean_object* v_x_1969_){
_start:
{
return v___x_1968_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___lam__4___boxed(lean_object* v___x_1970_, lean_object* v_x_1971_){
_start:
{
lean_object* v_res_1972_; 
v_res_1972_ = l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___lam__4(v___x_1970_, v_x_1971_);
lean_dec_ref(v_x_1971_);
return v_res_1972_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_parseRequestParams___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__4(lean_object* v_params_1975_){
_start:
{
lean_object* v___y_1976_; uint8_t v___y_1977_; 
{
struct lean_results_1 _res = l_Lean_Lsp_instFromJsonInlayHintParams_fromJson(v_params_1975_);
v___y_1976_ = _res.v0;
v___y_1977_ = _res.v1;
}
if (v___y_1977_ == 0)
{
uint8_t v___x_1978_; lean_object* v___x_1979_; lean_object* v___x_1980_; lean_object* v___x_1981_; lean_object* v___x_1982_; lean_object* v___x_1983_; lean_object* v___x_1984_; lean_object* v___x_1985_; uint8_t v_tag_1986_; 
v___x_1978_ = 3;
v___x_1979_ = ((lean_object*)(l_Lean_Server_parseRequestParams___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__4___closed__0));
v___x_1980_ = l_Lean_Json_compress(v_params_1975_);
v___x_1981_ = lean_string_append(v___x_1979_, v___x_1980_);
lean_dec_ref(v___x_1980_);
v___x_1982_ = ((lean_object*)(l_Lean_Server_parseRequestParams___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__4___closed__1));
v___x_1983_ = lean_string_append(v___x_1981_, v___x_1982_);
v___x_1984_ = lean_string_append(v___x_1983_, v___y_1976_);
lean_dec(v___y_1976_);
v___x_1985_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1985_, 0, v___x_1984_);
lean_ctor_set_uint8(v___x_1985_, sizeof(void*)*1, v___x_1978_);
v_tag_1986_ = 0;
struct lean_results_1 _res = {v___x_1985_, v_tag_1986_};
return _res;
}
else
{
uint8_t v_tag_1987_; 
lean_dec(v_params_1975_);
v_tag_1987_ = 1;
struct lean_results_1 _res = {v___y_1976_, v_tag_1987_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_parseRequestParams___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__4___boxed(lean_object* v_params_1988_){
_start:
{
lean_object* v_res_1989_; 
{
struct lean_results_1 _res = l_Lean_Server_parseRequestParams___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__4(v_params_1988_);
v_res_1989_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1989_, 0, _res.v0);
}
return v_res_1989_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___lam__0(lean_object* v_j_1990_){
_start:
{
lean_object* v___y_1991_; uint8_t v___y_1992_; 
{
struct lean_results_1 _res = l_Lean_Server_parseRequestParams___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__4(v_j_1990_);
v___y_1991_ = _res.v0;
v___y_1992_ = _res.v1;
}
if (v___y_1992_ == 0)
{
uint8_t v_tag_1993_; 
v_tag_1993_ = 0;
struct lean_results_1 _res = {v___y_1991_, v_tag_1993_};
return _res;
}
else
{
lean_object* v_textDocument_1994_; uint8_t v_tag_1995_; 
v_textDocument_1994_ = lean_ctor_get(v___y_1991_, 1);
lean_inc_ref(v_textDocument_1994_);
lean_dec(v___y_1991_);
v_tag_1995_ = 1;
struct lean_results_1 _res = {v_textDocument_1994_, v_tag_1995_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___lam__0___boxed(lean_object* v_j_1996_){
_start:
{
lean_object* v_res_1997_; 
{
struct lean_results_1 _res = l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___lam__0(v_j_1996_);
v_res_1997_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1997_, 0, _res.v0);
}
return v_res_1997_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___lam__2(lean_object* v_method_1998_, lean_object* v_inst_1999_, lean_object* v_onDidChange_2000_, lean_object* v_param_2001_, lean_object* v___y_2002_, lean_object* v___y_2003_){
_start:
{
lean_object* v___y_2005_; uint8_t v___y_2006_; 
{
struct lean_results_1 _res = l___private_Lean_Server_Requests_0__Lean_Server_getState_x21(v_method_1998_, v___y_2002_, lean_box(0), v_inst_1999_, v___y_2003_);
v___y_2005_ = _res.v0;
v___y_2006_ = _res.v1;
}
if (v___y_2006_ == 0)
{
lean_object* v___x_2007_; 
lean_inc_ref(v___y_2003_);
v___x_2007_ = lean_apply_4(v_onDidChange_2000_, v_param_2001_, v___y_2005_, v___y_2003_, lean_box(0));
if (lean_ptr_tag(v___x_2007_) == 0)
{
lean_object* v_a_2008_; lean_object* v_snd_2009_; lean_object* v___x_2011_; uint8_t v_isShared_2012_; uint8_t v_isSharedCheck_2019_; 
v_a_2008_ = lean_ctor_get(v___x_2007_, 0);
lean_inc(v_a_2008_);
lean_dec_ref_known(v___x_2007_, 1);
v_snd_2009_ = lean_ctor_get(v_a_2008_, 1);
v_isSharedCheck_2019_ = !lean_is_exclusive(v_a_2008_);
if (v_isSharedCheck_2019_ == 0)
{
lean_object* v_unused_2020_; 
v_unused_2020_ = lean_ctor_get(v_a_2008_, 0);
lean_dec(v_unused_2020_);
v___x_2011_ = v_a_2008_;
v_isShared_2012_ = v_isSharedCheck_2019_;
goto v_resetjp_2010_;
}
else
{
lean_inc(v_snd_2009_);
lean_dec(v_a_2008_);
v___x_2011_ = lean_box(0);
v_isShared_2012_ = v_isSharedCheck_2019_;
goto v_resetjp_2010_;
}
v_resetjp_2010_:
{
lean_object* v___x_2014_; 
if (v_isShared_2012_ == 0)
{
lean_ctor_set(v___x_2011_, 0, v_inst_1999_);
v___x_2014_ = v___x_2011_;
goto v_reusejp_2013_;
}
else
{
lean_object* v_reuseFailAlloc_2018_; 
v_reuseFailAlloc_2018_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2018_, 0, v_inst_1999_);
lean_ctor_set(v_reuseFailAlloc_2018_, 1, v_snd_2009_);
v___x_2014_ = v_reuseFailAlloc_2018_;
goto v_reusejp_2013_;
}
v_reusejp_2013_:
{
lean_object* v___x_2015_; lean_object* v___x_2016_; uint8_t v_tag_2017_; 
v___x_2015_ = lean_box(0);
v___x_2016_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2016_, 0, v___x_2015_);
lean_ctor_set(v___x_2016_, 1, v___x_2014_);
v_tag_2017_ = 0;
struct lean_results_1 _res = {v___x_2016_, v_tag_2017_};
return _res;
}
}
}
else
{
lean_object* v_a_2021_; uint8_t v_tag_2022_; 
lean_dec(v_inst_1999_);
v_a_2021_ = lean_ctor_get(v___x_2007_, 0);
lean_inc(v_a_2021_);
lean_dec_ref_known(v___x_2007_, 1);
v_tag_2022_ = 1;
struct lean_results_1 _res = {v_a_2021_, v_tag_2022_};
return _res;
}
}
else
{
uint8_t v_tag_2023_; 
lean_dec_ref(v_param_2001_);
lean_dec_ref(v_onDidChange_2000_);
lean_dec(v_inst_1999_);
v_tag_2023_ = 1;
struct lean_results_1 _res = {v___y_2005_, v_tag_2023_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___lam__2___boxed(lean_object* v_method_2024_, lean_object* v_inst_2025_, lean_object* v_onDidChange_2026_, lean_object* v_param_2027_, lean_object* v___y_2028_, lean_object* v___y_2029_, lean_object* v___y_2030_){
_start:
{
lean_object* v_res_2031_; 
{
struct lean_results_1 _res = l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___lam__2(v_method_2024_, v_inst_2025_, v_onDidChange_2026_, v_param_2027_, v___y_2028_, v___y_2029_);
v_res_2031_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2031_, 0, _res.v0);
}
lean_dec_ref(v___y_2029_);
lean_dec(v___y_2028_);
lean_dec_ref(v_method_2024_);
return v_res_2031_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__6_spec__8(size_t v_sz_2032_, size_t v_i_2033_, lean_object* v_bs_2034_){
_start:
{
uint8_t v___x_2035_; 
v___x_2035_ = lean_usize_dec_lt(v_i_2033_, v_sz_2032_);
if (v___x_2035_ == 0)
{
return v_bs_2034_;
}
else
{
lean_object* v_v_2036_; lean_object* v___x_2037_; lean_object* v_bs_x27_2038_; lean_object* v___x_2039_; size_t v___x_2040_; size_t v___x_2041_; lean_object* v___x_2042_; 
v_v_2036_ = lean_array_uget(v_bs_2034_, v_i_2033_);
v___x_2037_ = lean_unsigned_to_nat(0u);
v_bs_x27_2038_ = lean_array_uset(v_bs_2034_, v_i_2033_, v___x_2037_);
v___x_2039_ = l_Lean_Lsp_instToJsonInlayHint_toJson(v_v_2036_);
v___x_2040_ = ((size_t)1ULL);
v___x_2041_ = lean_usize_add(v_i_2033_, v___x_2040_);
v___x_2042_ = lean_array_uset(v_bs_x27_2038_, v_i_2033_, v___x_2039_);
v_i_2033_ = v___x_2041_;
v_bs_2034_ = v___x_2042_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__6_spec__8___boxed(lean_object* v_sz_2044_, lean_object* v_i_2045_, lean_object* v_bs_2046_){
_start:
{
size_t v_sz_boxed_2047_; size_t v_i_boxed_2048_; lean_object* v_res_2049_; 
v_sz_boxed_2047_ = lean_unbox_usize(v_sz_2044_);
lean_dec(v_sz_2044_);
v_i_boxed_2048_ = lean_unbox_usize(v_i_2045_);
lean_dec(v_i_2045_);
v_res_2049_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__6_spec__8(v_sz_boxed_2047_, v_i_boxed_2048_, v_bs_2046_);
return v_res_2049_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__6(lean_object* v_a_2050_){
_start:
{
size_t v_sz_2051_; size_t v___x_2052_; lean_object* v___x_2053_; lean_object* v___x_2054_; 
v_sz_2051_ = lean_array_size(v_a_2050_);
v___x_2052_ = ((size_t)0ULL);
v___x_2053_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__6_spec__8(v_sz_2051_, v___x_2052_, v_a_2050_);
v___x_2054_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_2054_, 0, v___x_2053_);
return v___x_2054_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_parseRequestParams___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__5___redArg(lean_object* v_params_2055_){
_start:
{
lean_object* v___y_2057_; uint8_t v___y_2058_; 
{
struct lean_results_1 _res = l_Lean_Server_parseRequestParams___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__4(v_params_2055_);
v___y_2057_ = _res.v0;
v___y_2058_ = _res.v1;
}
if (v___y_2058_ == 0)
{
uint8_t v_tag_2059_; 
v_tag_2059_ = 1;
struct lean_results_1 _res = {v___y_2057_, v_tag_2059_};
return _res;
}
else
{
uint8_t v_tag_2060_; 
v_tag_2060_ = 0;
struct lean_results_1 _res = {v___y_2057_, v_tag_2060_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_parseRequestParams___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__5___redArg___boxed(lean_object* v_params_2061_, lean_object* v_a_2062_){
_start:
{
lean_object* v_res_2063_; 
{
struct lean_results_1 _res = l_Lean_Server_RequestM_parseRequestParams___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__5___redArg(v_params_2061_);
v_res_2063_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2063_, 0, _res.v0);
}
return v_res_2063_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___lam__1(lean_object* v_method_2064_, lean_object* v_inst_2065_, lean_object* v_handler_2066_, lean_object* v_param_2067_, lean_object* v_state_2068_, lean_object* v___y_2069_){
_start:
{
lean_object* v___y_2071_; uint8_t v___y_2072_; 
{
struct lean_results_1 _res = l_Lean_Server_RequestM_parseRequestParams___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__5___redArg(v_param_2067_);
v___y_2071_ = _res.v0;
v___y_2072_ = _res.v1;
}
if (v___y_2072_ == 0)
{
lean_object* v___y_2073_; uint8_t v___y_2074_; 
{
struct lean_results_1 _res = l___private_Lean_Server_Requests_0__Lean_Server_getState_x21(v_method_2064_, v_state_2068_, lean_box(0), v_inst_2065_, v___y_2069_);
v___y_2073_ = _res.v0;
v___y_2074_ = _res.v1;
}
if (v___y_2074_ == 0)
{
lean_object* v___x_2075_; 
lean_inc_ref(v___y_2069_);
v___x_2075_ = lean_apply_4(v_handler_2066_, v___y_2071_, v___y_2073_, v___y_2069_, lean_box(0));
if (lean_ptr_tag(v___x_2075_) == 0)
{
lean_object* v_a_2076_; lean_object* v___x_2078_; uint8_t v_isShared_2079_; uint8_t v_isSharedCheck_2099_; 
v_a_2076_ = lean_ctor_get(v___x_2075_, 0);
v_isSharedCheck_2099_ = !lean_is_exclusive(v___x_2075_);
if (v_isSharedCheck_2099_ == 0)
{
v___x_2078_ = v___x_2075_;
v_isShared_2079_ = v_isSharedCheck_2099_;
goto v_resetjp_2077_;
}
else
{
lean_inc(v_a_2076_);
lean_dec(v___x_2075_);
v___x_2078_ = lean_box(0);
v_isShared_2079_ = v_isSharedCheck_2099_;
goto v_resetjp_2077_;
}
v_resetjp_2077_:
{
lean_object* v_fst_2080_; lean_object* v_snd_2081_; lean_object* v___x_2083_; uint8_t v_isShared_2084_; uint8_t v_isSharedCheck_2098_; 
v_fst_2080_ = lean_ctor_get(v_a_2076_, 0);
v_snd_2081_ = lean_ctor_get(v_a_2076_, 1);
v_isSharedCheck_2098_ = !lean_is_exclusive(v_a_2076_);
if (v_isSharedCheck_2098_ == 0)
{
v___x_2083_ = v_a_2076_;
v_isShared_2084_ = v_isSharedCheck_2098_;
goto v_resetjp_2082_;
}
else
{
lean_inc(v_snd_2081_);
lean_inc(v_fst_2080_);
lean_dec(v_a_2076_);
v___x_2083_ = lean_box(0);
v_isShared_2084_ = v_isSharedCheck_2098_;
goto v_resetjp_2082_;
}
v_resetjp_2082_:
{
lean_object* v_response_2085_; uint8_t v_isComplete_2086_; lean_object* v___x_2087_; lean_object* v___x_2089_; 
v_response_2085_ = lean_ctor_get(v_fst_2080_, 0);
lean_inc(v_response_2085_);
v_isComplete_2086_ = lean_ctor_get_uint8(v_fst_2080_, sizeof(void*)*1);
lean_dec(v_fst_2080_);
v___x_2087_ = l_Lean_Array_toJson___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__6(v_response_2085_);
lean_inc(v___x_2087_);
if (v_isShared_2079_ == 0)
{
lean_ctor_set_tag(v___x_2078_, 1);
lean_ctor_set(v___x_2078_, 0, v___x_2087_);
v___x_2089_ = v___x_2078_;
goto v_reusejp_2088_;
}
else
{
lean_object* v_reuseFailAlloc_2097_; 
v_reuseFailAlloc_2097_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2097_, 0, v___x_2087_);
v___x_2089_ = v_reuseFailAlloc_2097_;
goto v_reusejp_2088_;
}
v_reusejp_2088_:
{
lean_object* v___x_2090_; lean_object* v___x_2091_; lean_object* v___x_2093_; 
v___x_2090_ = l_Lean_Json_compress(v___x_2087_);
v___x_2091_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_2091_, 0, v___x_2089_);
lean_ctor_set(v___x_2091_, 1, v___x_2090_);
lean_ctor_set_uint8(v___x_2091_, sizeof(void*)*2, v_isComplete_2086_);
if (v_isShared_2084_ == 0)
{
lean_ctor_set(v___x_2083_, 0, v_inst_2065_);
v___x_2093_ = v___x_2083_;
goto v_reusejp_2092_;
}
else
{
lean_object* v_reuseFailAlloc_2096_; 
v_reuseFailAlloc_2096_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2096_, 0, v_inst_2065_);
lean_ctor_set(v_reuseFailAlloc_2096_, 1, v_snd_2081_);
v___x_2093_ = v_reuseFailAlloc_2096_;
goto v_reusejp_2092_;
}
v_reusejp_2092_:
{
lean_object* v___x_2094_; uint8_t v_tag_2095_; 
v___x_2094_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2094_, 0, v___x_2091_);
lean_ctor_set(v___x_2094_, 1, v___x_2093_);
v_tag_2095_ = 0;
struct lean_results_1 _res = {v___x_2094_, v_tag_2095_};
return _res;
}
}
}
}
}
else
{
lean_object* v_a_2100_; uint8_t v_tag_2101_; 
lean_dec(v_inst_2065_);
v_a_2100_ = lean_ctor_get(v___x_2075_, 0);
lean_inc(v_a_2100_);
lean_dec_ref_known(v___x_2075_, 1);
v_tag_2101_ = 1;
struct lean_results_1 _res = {v_a_2100_, v_tag_2101_};
return _res;
}
}
else
{
uint8_t v_tag_2102_; 
lean_dec(v___y_2071_);
lean_dec_ref(v_handler_2066_);
lean_dec(v_inst_2065_);
v_tag_2102_ = 1;
struct lean_results_1 _res = {v___y_2073_, v_tag_2102_};
return _res;
}
}
else
{
uint8_t v_tag_2103_; 
lean_dec_ref(v_handler_2066_);
lean_dec(v_inst_2065_);
v_tag_2103_ = 1;
struct lean_results_1 _res = {v___y_2071_, v_tag_2103_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___lam__1___boxed(lean_object* v_method_2104_, lean_object* v_inst_2105_, lean_object* v_handler_2106_, lean_object* v_param_2107_, lean_object* v_state_2108_, lean_object* v___y_2109_, lean_object* v___y_2110_){
_start:
{
lean_object* v_res_2111_; 
{
struct lean_results_1 _res = l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___lam__1(v_method_2104_, v_inst_2105_, v_handler_2106_, v_param_2107_, v_state_2108_, v___y_2109_);
v_res_2111_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2111_, 0, _res.v0);
}
lean_dec_ref(v___y_2109_);
lean_dec(v_state_2108_);
lean_dec_ref(v_method_2104_);
return v_res_2111_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___lam__6(lean_object* v___f_2112_, lean_object* v___f_2113_, lean_object* v___y_2114_, lean_object* v___y_2115_){
_start:
{
lean_object* v___x_2117_; lean_object* v___y_2118_; uint8_t v___y_2119_; 
v___x_2117_ = lean_st_ref_get(v___y_2114_);
{
struct lean_results_1 _res = l_Lean_Server_RequestM_mapTaskCostly___redArg(v___x_2117_, v___f_2112_, v___y_2115_);
v___y_2118_ = _res.v0;
v___y_2119_ = _res.v1;
}
if (v___y_2119_ == 0)
{
lean_object* v___x_2120_; lean_object* v___x_2121_; uint8_t v_tag_2122_; 
lean_inc(v___y_2118_);
v___x_2120_ = l_Lean_Server_ServerTask_mapCheap___redArg(v___f_2113_, v___y_2118_);
v___x_2121_ = lean_st_ref_swap(v___y_2114_, v___x_2120_);
lean_dec(v___x_2121_);
v_tag_2122_ = 0;
struct lean_results_1 _res = {v___y_2118_, v_tag_2122_};
return _res;
}
else
{
lean_dec_ref(v___f_2113_);
struct lean_results_1 _res = {v___y_2118_, v___y_2119_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___lam__6___boxed(lean_object* v___f_2123_, lean_object* v___f_2124_, lean_object* v___y_2125_, lean_object* v___y_2126_, lean_object* v___y_2127_){
_start:
{
lean_object* v_res_2128_; 
{
struct lean_results_1 _res = l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___lam__6(v___f_2123_, v___f_2124_, v___y_2125_, v___y_2126_);
v_res_2128_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2128_, 0, _res.v0);
}
lean_dec_ref(v___y_2126_);
lean_dec(v___y_2125_);
return v_res_2128_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___lam__5(lean_object* v_val_2129_, lean_object* v___f_2130_, lean_object* v_param_2131_, lean_object* v_x_2132_, lean_object* v___y_2133_){
_start:
{
lean_object* v___x_2135_; lean_object* v___x_2136_; 
v___x_2135_ = lean_st_ref_get(v_val_2129_);
lean_inc_ref(v___y_2133_);
v___x_2136_ = lean_apply_4(v___f_2130_, v_param_2131_, v___x_2135_, v___y_2133_, lean_box(0));
if (lean_ptr_tag(v___x_2136_) == 0)
{
lean_object* v_a_2137_; lean_object* v_fst_2138_; lean_object* v_snd_2139_; lean_object* v___x_2140_; uint8_t v_tag_2141_; 
v_a_2137_ = lean_ctor_get(v___x_2136_, 0);
lean_inc(v_a_2137_);
lean_dec_ref_known(v___x_2136_, 1);
v_fst_2138_ = lean_ctor_get(v_a_2137_, 0);
lean_inc(v_fst_2138_);
v_snd_2139_ = lean_ctor_get(v_a_2137_, 1);
lean_inc(v_snd_2139_);
lean_dec(v_a_2137_);
v___x_2140_ = lean_st_ref_swap(v_val_2129_, v_snd_2139_);
lean_dec(v___x_2140_);
v_tag_2141_ = 0;
struct lean_results_1 _res = {v_fst_2138_, v_tag_2141_};
return _res;
}
else
{
lean_object* v_a_2142_; uint8_t v_tag_2143_; 
v_a_2142_ = lean_ctor_get(v___x_2136_, 0);
lean_inc(v_a_2142_);
lean_dec_ref_known(v___x_2136_, 1);
v_tag_2143_ = 1;
struct lean_results_1 _res = {v_a_2142_, v_tag_2143_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___lam__5___boxed(lean_object* v_val_2144_, lean_object* v___f_2145_, lean_object* v_param_2146_, lean_object* v_x_2147_, lean_object* v___y_2148_, lean_object* v___y_2149_){
_start:
{
lean_object* v_res_2150_; 
{
struct lean_results_1 _res = l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___lam__5(v_val_2144_, v___f_2145_, v_param_2146_, v_x_2147_, v___y_2148_);
v_res_2150_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2150_, 0, _res.v0);
}
lean_dec_ref(v___y_2148_);
lean_dec(v_val_2144_);
return v_res_2150_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___lam__7(lean_object* v_val_2151_, lean_object* v___f_2152_, lean_object* v___f_2153_, lean_object* v_val_2154_, lean_object* v_param_2155_, lean_object* v___y_2156_){
_start:
{
lean_object* v___f_2158_; lean_object* v___f_2159_; 
v___f_2158_ = lean_alloc_closure((void*)(l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___lam__5___boxed), 6, 3);
lean_closure_set(v___f_2158_, 0, v_val_2151_);
lean_closure_set(v___f_2158_, 1, v___f_2152_);
lean_closure_set(v___f_2158_, 2, v_param_2155_);
v___f_2159_ = lean_alloc_closure((void*)(l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___lam__6___boxed), 5, 2);
lean_closure_set(v___f_2159_, 0, v___f_2158_);
lean_closure_set(v___f_2159_, 1, v___f_2153_);
return l_Std_Mutex_atomically___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__7___redArg(v_val_2154_, v___f_2159_, v___y_2156_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___lam__7___boxed(lean_object* v_val_2162_, lean_object* v___f_2163_, lean_object* v___f_2164_, lean_object* v_val_2165_, lean_object* v_param_2166_, lean_object* v___y_2167_, lean_object* v___y_2168_){
_start:
{
lean_object* v_res_2169_; 
{
struct lean_results_1 _res = l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___lam__7(v_val_2162_, v___f_2163_, v___f_2164_, v_val_2165_, v_param_2166_, v___y_2167_);
v_res_2169_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2169_, 0, _res.v0);
}
lean_dec_ref(v___y_2167_);
return v_res_2169_;
}
}
static lean_object* _init_l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___closed__5(void){
_start:
{
lean_object* v___x_2177_; lean_object* v___x_2178_; 
v___x_2177_ = lean_box(0);
v___x_2178_ = lean_task_pure(v___x_2177_);
return v___x_2178_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg(lean_object* v_method_2179_, lean_object* v_completeness_2180_, lean_object* v_inst_2181_, lean_object* v_initState_2182_, lean_object* v_handler_2183_, lean_object* v_onDidChange_2184_){
_start:
{
lean_object* v___f_2186_; lean_object* v___f_2187_; lean_object* v___f_2188_; uint8_t v___x_2189_; 
v___f_2186_ = ((lean_object*)(l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___closed__0));
lean_inc_n(v_inst_2181_, 2);
lean_inc_ref_n(v_method_2179_, 2);
v___f_2187_ = lean_alloc_closure((void*)(l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___lam__1___boxed), 7, 3);
lean_closure_set(v___f_2187_, 0, v_method_2179_);
lean_closure_set(v___f_2187_, 1, v_inst_2181_);
lean_closure_set(v___f_2187_, 2, v_handler_2183_);
v___f_2188_ = lean_alloc_closure((void*)(l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___lam__2___boxed), 7, 3);
lean_closure_set(v___f_2188_, 0, v_method_2179_);
lean_closure_set(v___f_2188_, 1, v_inst_2181_);
lean_closure_set(v___f_2188_, 2, v_onDidChange_2184_);
v___x_2189_ = l_Lean_initializing();
if (v___x_2189_ == 0)
{
lean_object* v___x_2190_; lean_object* v___x_2191_; lean_object* v___x_2192_; lean_object* v___x_2193_; lean_object* v___x_2194_; uint8_t v_tag_2195_; 
lean_dec_ref(v___f_2188_);
lean_dec_ref(v___f_2187_);
lean_dec(v_initState_2182_);
lean_dec(v_inst_2181_);
lean_dec(v_completeness_2180_);
v___x_2190_ = ((lean_object*)(l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___closed__1));
v___x_2191_ = lean_string_append(v___x_2190_, v_method_2179_);
lean_dec_ref(v_method_2179_);
v___x_2192_ = ((lean_object*)(l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___closed__2));
v___x_2193_ = lean_string_append(v___x_2191_, v___x_2192_);
v___x_2194_ = lean_mk_io_user_error(v___x_2193_);
v_tag_2195_ = 1;
struct lean_results_1 _res = {v___x_2194_, v_tag_2195_};
return _res;
}
else
{
lean_object* v___x_2196_; lean_object* v___f_2197_; lean_object* v___f_2198_; lean_object* v___x_2199_; lean_object* v___x_2200_; lean_object* v___x_2201_; lean_object* v___x_2202_; lean_object* v___f_2203_; lean_object* v___f_2204_; lean_object* v___x_2205_; lean_object* v___x_2206_; lean_object* v___x_2207_; lean_object* v___x_2208_; lean_object* v___x_2209_; uint8_t v_tag_2210_; 
v___x_2196_ = lean_box(0);
v___f_2197_ = ((lean_object*)(l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___closed__3));
v___f_2198_ = ((lean_object*)(l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___closed__4));
v___x_2199_ = lean_obj_once(&l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___closed__5, &l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___closed__5_once, _init_l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___closed__5);
v___x_2200_ = l_Std_Mutex_new___redArg(v___x_2199_);
v___x_2201_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2201_, 0, v_inst_2181_);
lean_ctor_set(v___x_2201_, 1, v_initState_2182_);
lean_inc_ref(v___x_2201_);
v___x_2202_ = lean_st_mk_ref(v___x_2201_);
lean_inc_ref_n(v___x_2200_, 2);
lean_inc_ref(v___f_2187_);
lean_inc_n(v___x_2202_, 2);
v___f_2203_ = lean_alloc_closure((void*)(l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___lam__7___boxed), 7, 4);
lean_closure_set(v___f_2203_, 0, v___x_2202_);
lean_closure_set(v___f_2203_, 1, v___f_2187_);
lean_closure_set(v___f_2203_, 2, v___f_2197_);
lean_closure_set(v___f_2203_, 3, v___x_2200_);
lean_inc_ref(v___f_2188_);
v___f_2204_ = lean_alloc_closure((void*)(l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___lam__10___boxed), 8, 5);
lean_closure_set(v___f_2204_, 0, v___x_2202_);
lean_closure_set(v___f_2204_, 1, v___f_2188_);
lean_closure_set(v___f_2204_, 2, v___x_2196_);
lean_closure_set(v___f_2204_, 3, v___f_2198_);
lean_closure_set(v___f_2204_, 4, v___x_2200_);
v___x_2205_ = l_Lean_Server_statefulRequestHandlers;
v___x_2206_ = lean_st_ref_take(v___x_2205_);
v___x_2207_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_2207_, 0, v___f_2186_);
lean_ctor_set(v___x_2207_, 1, v___f_2187_);
lean_ctor_set(v___x_2207_, 2, v___f_2203_);
lean_ctor_set(v___x_2207_, 3, v___f_2188_);
lean_ctor_set(v___x_2207_, 4, v___f_2204_);
lean_ctor_set(v___x_2207_, 5, v___x_2200_);
lean_ctor_set(v___x_2207_, 6, v___x_2201_);
lean_ctor_set(v___x_2207_, 7, v___x_2202_);
lean_ctor_set(v___x_2207_, 8, v_completeness_2180_);
v___x_2208_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__8___redArg(v___x_2206_, v_method_2179_, v___x_2207_);
v___x_2209_ = lean_st_ref_put(v___x_2205_, v___x_2208_);
v_tag_2210_ = 0;
struct lean_results_1 _res = {v___x_2209_, v_tag_2210_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_method_2211_, lean_object* v_completeness_2212_, lean_object* v_inst_2213_, lean_object* v_initState_2214_, lean_object* v_handler_2215_, lean_object* v_onDidChange_2216_, lean_object* v_a_2217_){
_start:
{
lean_object* v_res_2218_; 
{
struct lean_results_1 _res = l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg(v_method_2211_, v_completeness_2212_, v_inst_2213_, v_initState_2214_, v_handler_2215_, v_onDidChange_2216_);
v_res_2218_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2218_, 0, _res.v0);
}
return v_res_2218_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__2_spec__3___redArg(lean_object* v_keys_2219_, lean_object* v_k_2220_, uint8_t v_miss_2221_, size_t v_i_2222_){
_start:
{
size_t v___x_2223_; uint8_t v___x_2224_; 
v___x_2223_ = lean_array_size(v_keys_2219_);
v___x_2224_ = lean_usize_dec_lt(v_i_2222_, v___x_2223_);
if (v___x_2224_ == 0)
{
return v_miss_2221_;
}
else
{
lean_object* v_key_2225_; uint8_t v___x_2226_; 
v_key_2225_ = lean_array_uget_borrowed(v_keys_2219_, v_i_2222_);
v___x_2226_ = lean_string_dec_eq(v_k_2220_, v_key_2225_);
if (v___x_2226_ == 0)
{
size_t v___x_2227_; size_t v___x_2228_; 
v___x_2227_ = ((size_t)1ULL);
v___x_2228_ = lean_usize_add(v_i_2222_, v___x_2227_);
v_i_2222_ = v___x_2228_;
goto _start;
}
else
{
return v___x_2226_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__2_spec__3___redArg___boxed(lean_object* v_keys_2230_, lean_object* v_k_2231_, lean_object* v_miss_2232_, lean_object* v_i_2233_){
_start:
{
uint8_t v_miss_boxed_2234_; size_t v_i_boxed_2235_; uint8_t v_res_2236_; lean_object* v_r_2237_; 
v_miss_boxed_2234_ = lean_unbox(v_miss_2232_);
v_i_boxed_2235_ = lean_unbox_usize(v_i_2233_);
lean_dec(v_i_2233_);
v_res_2236_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__2_spec__3___redArg(v_keys_2230_, v_k_2231_, v_miss_boxed_2234_, v_i_boxed_2235_);
lean_dec_ref(v_k_2231_);
lean_dec_ref(v_keys_2230_);
v_r_2237_ = lean_box(v_res_2236_);
return v_r_2237_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_x_2238_, size_t v_x_2239_, lean_object* v_x_2240_){
_start:
{
if (lean_ptr_tag(v_x_2238_) == 0)
{
lean_object* v_es_2241_; lean_object* v___x_2242_; size_t v___x_2243_; size_t v___x_2244_; lean_object* v_j_2245_; lean_object* v___x_2246_; 
v_es_2241_ = lean_ctor_get(v_x_2238_, 0);
v___x_2242_ = lean_box(2);
v___x_2243_ = ((size_t)31ULL);
v___x_2244_ = lean_usize_land(v_x_2239_, v___x_2243_);
v_j_2245_ = lean_usize_to_nat(v___x_2244_);
v___x_2246_ = lean_array_get_borrowed(v___x_2242_, v_es_2241_, v_j_2245_);
lean_dec(v_j_2245_);
switch(lean_obj_tag(v___x_2246_))
{
case 0:
{
lean_object* v_key_2247_; uint8_t v___x_2248_; 
v_key_2247_ = lean_ctor_get(v___x_2246_, 0);
v___x_2248_ = lean_string_dec_eq(v_x_2240_, v_key_2247_);
return v___x_2248_;
}
case 1:
{
lean_object* v_node_2249_; size_t v___x_2250_; size_t v___x_2251_; 
v_node_2249_ = lean_ctor_get(v___x_2246_, 0);
v___x_2250_ = ((size_t)5ULL);
v___x_2251_ = lean_usize_shift_right(v_x_2239_, v___x_2250_);
v_x_2238_ = v_node_2249_;
v_x_2239_ = v___x_2251_;
goto _start;
}
case 2:
{
uint8_t v___x_2253_; 
v___x_2253_ = 0;
return v___x_2253_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_2254_; uint8_t v___x_2255_; size_t v_i_2256_; uint8_t v___x_2257_; 
v_ks_2254_ = lean_ctor_get(v_x_2238_, 0);
v___x_2255_ = 0;
v_i_2256_ = ((size_t)0ULL);
v___x_2257_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__2_spec__3___redArg(v_ks_2254_, v_x_2240_, v___x_2255_, v_i_2256_);
return v___x_2257_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_x_2258_, lean_object* v_x_2259_, lean_object* v_x_2260_){
_start:
{
size_t v_x_3042__boxed_2261_; uint8_t v_res_2262_; lean_object* v_r_2263_; 
v_x_3042__boxed_2261_ = lean_unbox_usize(v_x_2259_);
lean_dec(v_x_2259_);
v_res_2262_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__2___redArg(v_x_2258_, v_x_3042__boxed_2261_, v_x_2260_);
lean_dec_ref(v_x_2260_);
lean_dec_ref(v_x_2258_);
v_r_2263_ = lean_box(v_res_2262_);
return v_r_2263_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__1___redArg(lean_object* v_x_2264_, lean_object* v_x_2265_){
_start:
{
uint64_t v___x_2266_; size_t v___x_2267_; uint8_t v___x_2268_; 
v___x_2266_ = lean_string_hash(v_x_2265_);
v___x_2267_ = lean_uint64_to_usize(v___x_2266_);
v___x_2268_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__2___redArg(v_x_2264_, v___x_2267_, v_x_2265_);
return v___x_2268_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_x_2269_, lean_object* v_x_2270_){
_start:
{
uint8_t v_res_2271_; lean_object* v_r_2272_; 
v_res_2271_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__1___redArg(v_x_2269_, v_x_2270_);
lean_dec_ref(v_x_2270_);
lean_dec_ref(v_x_2269_);
v_r_2272_ = lean_box(v_res_2271_);
return v_r_2272_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0___redArg(lean_object* v_method_2274_, lean_object* v_completeness_2275_, lean_object* v_inst_2276_, lean_object* v_initState_2277_, lean_object* v_handler_2278_, lean_object* v_onDidChange_2279_){
_start:
{
lean_object* v___x_2281_; lean_object* v___x_2282_; uint8_t v___x_2283_; 
v___x_2281_ = l_Lean_Server_requestHandlers;
v___x_2282_ = lean_st_ref_get(v___x_2281_);
v___x_2283_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__1___redArg(v___x_2282_, v_method_2274_);
lean_dec(v___x_2282_);
if (v___x_2283_ == 0)
{
return l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg(v_method_2274_, v_completeness_2275_, v_inst_2276_, v_initState_2277_, v_handler_2278_, v_onDidChange_2279_);
}
else
{
lean_object* v___x_2286_; lean_object* v___x_2287_; lean_object* v___x_2288_; lean_object* v___x_2289_; lean_object* v___x_2290_; uint8_t v_tag_2291_; 
lean_dec_ref(v_onDidChange_2279_);
lean_dec_ref(v_handler_2278_);
lean_dec(v_initState_2277_);
lean_dec(v_inst_2276_);
lean_dec(v_completeness_2275_);
v___x_2286_ = ((lean_object*)(l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg___closed__1));
v___x_2287_ = lean_string_append(v___x_2286_, v_method_2274_);
lean_dec_ref(v_method_2274_);
v___x_2288_ = ((lean_object*)(l___private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__0));
v___x_2289_ = lean_string_append(v___x_2287_, v___x_2288_);
v___x_2290_ = lean_mk_io_user_error(v___x_2289_);
v_tag_2291_ = 1;
struct lean_results_1 _res = {v___x_2290_, v_tag_2291_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0___redArg___boxed(lean_object* v_method_2292_, lean_object* v_completeness_2293_, lean_object* v_inst_2294_, lean_object* v_initState_2295_, lean_object* v_handler_2296_, lean_object* v_onDidChange_2297_, lean_object* v_a_2298_){
_start:
{
lean_object* v_res_2299_; 
{
struct lean_results_1 _res = l___private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0___redArg(v_method_2292_, v_completeness_2293_, v_inst_2294_, v_initState_2295_, v_handler_2296_, v_onDidChange_2297_);
v_res_2299_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2299_, 0, _res.v0);
}
return v_res_2299_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0___redArg(lean_object* v_method_2300_, lean_object* v_refreshMethod_2301_, lean_object* v_refreshIntervalMs_2302_, lean_object* v_inst_2303_, lean_object* v_initState_2304_, lean_object* v_handler_2305_, lean_object* v_onDidChange_2306_){
_start:
{
lean_object* v___x_2308_; 
v___x_2308_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2308_, 0, v_refreshMethod_2301_);
lean_ctor_set(v___x_2308_, 1, v_refreshIntervalMs_2302_);
return l___private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0___redArg(v_method_2300_, v___x_2308_, v_inst_2303_, v_initState_2304_, v_handler_2305_, v_onDidChange_2306_);
}
}
LEAN_EXPORT lean_object* l_Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0___redArg___boxed(lean_object* v_method_2311_, lean_object* v_refreshMethod_2312_, lean_object* v_refreshIntervalMs_2313_, lean_object* v_inst_2314_, lean_object* v_initState_2315_, lean_object* v_handler_2316_, lean_object* v_onDidChange_2317_, lean_object* v_a_2318_){
_start:
{
lean_object* v_res_2319_; 
{
struct lean_results_1 _res = l_Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0___redArg(v_method_2311_, v_refreshMethod_2312_, v_refreshIntervalMs_2313_, v_inst_2314_, v_initState_2315_, v_handler_2316_, v_onDidChange_2317_);
v_res_2319_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2319_, 0, _res.v0);
}
return v_res_2319_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_2325_; lean_object* v___x_2326_; lean_object* v___x_2327_; lean_object* v___x_2328_; lean_object* v___x_2329_; lean_object* v___x_2330_; lean_object* v___x_2331_; 
v___x_2325_ = ((lean_object*)(l_Lean_Server_FileWorker_instImpl_00___x40_Lean_Server_FileWorker_InlayHints_3310298766____hygCtx___hyg_13_));
v___x_2326_ = ((lean_object*)(l___private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn___closed__0_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2_));
v___x_2327_ = ((lean_object*)(l___private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn___closed__1_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2_));
v___x_2328_ = lean_unsigned_to_nat(500u);
v___x_2329_ = ((lean_object*)(l_Lean_Server_FileWorker_InlayHintState_init));
v___x_2330_ = ((lean_object*)(l___private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn___closed__2_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2_));
v___x_2331_ = ((lean_object*)(l___private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn___closed__3_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2_));
return l_Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0___redArg(v___x_2326_, v___x_2327_, v___x_2328_, v___x_2325_, v___x_2329_, v___x_2330_, v___x_2331_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2____boxed(lean_object* v_a_2334_){
_start:
{
lean_object* v_res_2335_; 
{
struct lean_results_1 _res = l___private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2_();
v_res_2335_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2335_, 0, _res.v0);
}
return v_res_2335_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0(lean_object* v_method_2336_, lean_object* v_refreshMethod_2337_, lean_object* v_refreshIntervalMs_2338_, lean_object* v_stateType_2339_, lean_object* v_inst_2340_, lean_object* v_initState_2341_, lean_object* v_handler_2342_, lean_object* v_onDidChange_2343_){
_start:
{
return l_Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0___redArg(v_method_2336_, v_refreshMethod_2337_, v_refreshIntervalMs_2338_, v_inst_2340_, v_initState_2341_, v_handler_2342_, v_onDidChange_2343_);
}
}
LEAN_EXPORT lean_object* l_Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0___boxed(lean_object* v_method_2347_, lean_object* v_refreshMethod_2348_, lean_object* v_refreshIntervalMs_2349_, lean_object* v_stateType_2350_, lean_object* v_inst_2351_, lean_object* v_initState_2352_, lean_object* v_handler_2353_, lean_object* v_onDidChange_2354_, lean_object* v_a_2355_){
_start:
{
lean_object* v_res_2356_; 
{
struct lean_results_1 _res = l_Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0(v_method_2347_, v_refreshMethod_2348_, v_refreshIntervalMs_2349_, v_stateType_2350_, v_inst_2351_, v_initState_2352_, v_handler_2353_, v_onDidChange_2354_);
v_res_2356_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2356_, 0, _res.v0);
}
return v_res_2356_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0(lean_object* v_method_2357_, lean_object* v_completeness_2358_, lean_object* v_stateType_2359_, lean_object* v_inst_2360_, lean_object* v_initState_2361_, lean_object* v_handler_2362_, lean_object* v_onDidChange_2363_){
_start:
{
return l___private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0___redArg(v_method_2357_, v_completeness_2358_, v_inst_2360_, v_initState_2361_, v_handler_2362_, v_onDidChange_2363_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object* v_method_2367_, lean_object* v_completeness_2368_, lean_object* v_stateType_2369_, lean_object* v_inst_2370_, lean_object* v_initState_2371_, lean_object* v_handler_2372_, lean_object* v_onDidChange_2373_, lean_object* v_a_2374_){
_start:
{
lean_object* v_res_2375_; 
{
struct lean_results_1 _res = l___private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0(v_method_2367_, v_completeness_2368_, v_stateType_2369_, v_inst_2370_, v_initState_2371_, v_handler_2372_, v_onDidChange_2373_);
v_res_2375_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2375_, 0, _res.v0);
}
return v_res_2375_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__1(lean_object* v_00_u03b2_2376_, lean_object* v_x_2377_, lean_object* v_x_2378_){
_start:
{
uint8_t v___x_2379_; 
v___x_2379_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__1___redArg(v_x_2377_, v_x_2378_);
return v___x_2379_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_2380_, lean_object* v_x_2381_, lean_object* v_x_2382_){
_start:
{
uint8_t v_res_2383_; lean_object* v_r_2384_; 
v_res_2383_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__1(v_00_u03b2_2380_, v_x_2381_, v_x_2382_);
lean_dec_ref(v_x_2382_);
lean_dec_ref(v_x_2381_);
v_r_2384_ = lean_box(v_res_2383_);
return v_r_2384_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Mutex_atomically___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__7(lean_object* v_00_u03b1_2385_, lean_object* v_00_u03b2_2386_, lean_object* v_mutex_2387_, lean_object* v_k_2388_, lean_object* v___y_2389_){
_start:
{
return l_Std_Mutex_atomically___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__7___redArg(v_mutex_2387_, v_k_2388_, v___y_2389_);
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__7___boxed(lean_object* v_00_u03b1_2393_, lean_object* v_00_u03b2_2394_, lean_object* v_mutex_2395_, lean_object* v_k_2396_, lean_object* v___y_2397_, lean_object* v___y_2398_){
_start:
{
lean_object* v_res_2399_; 
{
struct lean_results_1 _res = l_Std_Mutex_atomically___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__7(v_00_u03b1_2393_, v_00_u03b2_2394_, v_mutex_2395_, v_k_2396_, v___y_2397_);
v_res_2399_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2399_, 0, _res.v0);
}
lean_dec_ref(v___y_2397_);
return v_res_2399_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2(lean_object* v_method_2400_, lean_object* v_completeness_2401_, lean_object* v_stateType_2402_, lean_object* v_inst_2403_, lean_object* v_initState_2404_, lean_object* v_handler_2405_, lean_object* v_onDidChange_2406_){
_start:
{
return l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___redArg(v_method_2400_, v_completeness_2401_, v_inst_2403_, v_initState_2404_, v_handler_2405_, v_onDidChange_2406_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2___boxed(lean_object* v_method_2410_, lean_object* v_completeness_2411_, lean_object* v_stateType_2412_, lean_object* v_inst_2413_, lean_object* v_initState_2414_, lean_object* v_handler_2415_, lean_object* v_onDidChange_2416_, lean_object* v_a_2417_){
_start:
{
lean_object* v_res_2418_; 
{
struct lean_results_1 _res = l___private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2(v_method_2410_, v_completeness_2411_, v_stateType_2412_, v_inst_2413_, v_initState_2414_, v_handler_2415_, v_onDidChange_2416_);
v_res_2418_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2418_, 0, _res.v0);
}
return v_res_2418_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_2419_, lean_object* v_x_2420_, size_t v_x_2421_, lean_object* v_x_2422_){
_start:
{
uint8_t v___x_2423_; 
v___x_2423_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__2___redArg(v_x_2420_, v_x_2421_, v_x_2422_);
return v___x_2423_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b2_2424_, lean_object* v_x_2425_, lean_object* v_x_2426_, lean_object* v_x_2427_){
_start:
{
size_t v_x_3235__boxed_2428_; uint8_t v_res_2429_; lean_object* v_r_2430_; 
v_x_3235__boxed_2428_ = lean_unbox_usize(v_x_2426_);
lean_dec(v_x_2426_);
v_res_2429_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__2(v_00_u03b2_2424_, v_x_2425_, v_x_3235__boxed_2428_, v_x_2427_);
lean_dec_ref(v_x_2427_);
lean_dec_ref(v_x_2425_);
v_r_2430_ = lean_box(v_res_2429_);
return v_r_2430_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_parseRequestParams___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__5(lean_object* v_params_2431_, lean_object* v_a_2432_){
_start:
{
return l_Lean_Server_RequestM_parseRequestParams___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__5___redArg(v_params_2431_);
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_parseRequestParams___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__5___boxed(lean_object* v_params_2436_, lean_object* v_a_2437_, lean_object* v_a_2438_){
_start:
{
lean_object* v_res_2439_; 
{
struct lean_results_1 _res = l_Lean_Server_RequestM_parseRequestParams___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__5(v_params_2436_, v_a_2437_);
v_res_2439_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2439_, 0, _res.v0);
}
lean_dec_ref(v_a_2437_);
return v_res_2439_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__8(lean_object* v_00_u03b2_2440_, lean_object* v_x_2441_, lean_object* v_x_2442_, lean_object* v_x_2443_){
_start:
{
lean_object* v___x_2444_; 
v___x_2444_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__8___redArg(v_x_2441_, v_x_2442_, v_x_2443_);
return v___x_2444_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_2445_, lean_object* v_keys_2446_, lean_object* v_vals_2447_, lean_object* v_heq_2448_, lean_object* v_k_2449_, uint8_t v_miss_2450_, size_t v_i_2451_){
_start:
{
uint8_t v___x_2452_; 
v___x_2452_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__2_spec__3___redArg(v_keys_2446_, v_k_2449_, v_miss_2450_, v_i_2451_);
return v___x_2452_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__2_spec__3___boxed(lean_object* v_00_u03b2_2453_, lean_object* v_keys_2454_, lean_object* v_vals_2455_, lean_object* v_heq_2456_, lean_object* v_k_2457_, lean_object* v_miss_2458_, lean_object* v_i_2459_){
_start:
{
uint8_t v_miss_boxed_2460_; size_t v_i_boxed_2461_; uint8_t v_res_2462_; lean_object* v_r_2463_; 
v_miss_boxed_2460_ = lean_unbox(v_miss_2458_);
v_i_boxed_2461_ = lean_unbox_usize(v_i_2459_);
lean_dec(v_i_2459_);
v_res_2462_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__2_spec__3(v_00_u03b2_2453_, v_keys_2454_, v_vals_2455_, v_heq_2456_, v_k_2457_, v_miss_boxed_2460_, v_i_boxed_2461_);
lean_dec_ref(v_k_2457_);
lean_dec_ref(v_vals_2455_);
lean_dec_ref(v_keys_2454_);
v_r_2463_ = lean_box(v_res_2462_);
return v_r_2463_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__8_spec__11(lean_object* v_00_u03b2_2464_, lean_object* v_x_2465_, size_t v_x_2466_, size_t v_x_2467_, lean_object* v_x_2468_, lean_object* v_x_2469_){
_start:
{
lean_object* v___x_2470_; 
v___x_2470_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__8_spec__11___redArg(v_x_2465_, v_x_2466_, v_x_2467_, v_x_2468_, v_x_2469_);
return v___x_2470_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__8_spec__11___boxed(lean_object* v_00_u03b2_2471_, lean_object* v_x_2472_, lean_object* v_x_2473_, lean_object* v_x_2474_, lean_object* v_x_2475_, lean_object* v_x_2476_){
_start:
{
size_t v_x_3265__boxed_2477_; size_t v_x_3266__boxed_2478_; lean_object* v_res_2479_; 
v_x_3265__boxed_2477_ = lean_unbox_usize(v_x_2473_);
lean_dec(v_x_2473_);
v_x_3266__boxed_2478_ = lean_unbox_usize(v_x_2474_);
lean_dec(v_x_2474_);
v_res_2479_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__8_spec__11(v_00_u03b2_2471_, v_x_2472_, v_x_3265__boxed_2477_, v_x_3266__boxed_2478_, v_x_2475_, v_x_2476_);
return v_res_2479_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__8_spec__11_spec__12(lean_object* v_00_u03b2_2480_, lean_object* v_n_2481_, lean_object* v_k_2482_, lean_object* v_v_2483_){
_start:
{
lean_object* v___x_2484_; 
v___x_2484_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__8_spec__11_spec__12___redArg(v_n_2481_, v_k_2482_, v_v_2483_);
return v___x_2484_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__8_spec__11_spec__13(lean_object* v_00_u03b2_2485_, size_t v_depth_2486_, lean_object* v_keys_2487_, lean_object* v_vals_2488_, lean_object* v_heq_2489_, lean_object* v_i_2490_, lean_object* v_entries_2491_){
_start:
{
lean_object* v___x_2492_; 
v___x_2492_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__8_spec__11_spec__13___redArg(v_depth_2486_, v_keys_2487_, v_vals_2488_, v_i_2490_, v_entries_2491_);
return v___x_2492_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__8_spec__11_spec__13___boxed(lean_object* v_00_u03b2_2493_, lean_object* v_depth_2494_, lean_object* v_keys_2495_, lean_object* v_vals_2496_, lean_object* v_heq_2497_, lean_object* v_i_2498_, lean_object* v_entries_2499_){
_start:
{
size_t v_depth_boxed_2500_; lean_object* v_res_2501_; 
v_depth_boxed_2500_ = lean_unbox_usize(v_depth_2494_);
lean_dec(v_depth_2494_);
v_res_2501_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__8_spec__11_spec__13(v_00_u03b2_2493_, v_depth_boxed_2500_, v_keys_2495_, v_vals_2496_, v_heq_2497_, v_i_2498_, v_entries_2499_);
lean_dec_ref(v_vals_2496_);
lean_dec_ref(v_keys_2495_);
return v_res_2501_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__8_spec__11_spec__12_spec__13(lean_object* v_00_u03b2_2502_, lean_object* v_x_2503_, lean_object* v_x_2504_, lean_object* v_x_2505_, lean_object* v_x_2506_){
_start:
{
lean_object* v___x_2507_; 
v___x_2507_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Server_Requests_0__Lean_Server_overrideStatefulLspRequestHandler___at___00__private_Lean_Server_Requests_0__Lean_Server_registerStatefulLspRequestHandler___at___00Lean_Server_registerPartialStatefulLspRequestHandler___at___00__private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2__spec__0_spec__0_spec__2_spec__8_spec__11_spec__12_spec__13___redArg(v_x_2503_, v_x_2504_, v_x_2505_, v_x_2506_);
return v___x_2507_;
}
}
lean_object* runtime_initialize_Lean_Server_GoTo(uint8_t builtin);
lean_object* runtime_initialize_Lean_Server_Requests(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Server_FileWorker_InlayHints(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Server_GoTo(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Server_Requests(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Server_FileWorker_InlayHints_0__Lean_Server_FileWorker_initFn_00___x40_Lean_Server_FileWorker_InlayHints_453813542____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Server_FileWorker_InlayHints(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Server_GoTo(uint8_t builtin);
lean_object* initialize_Lean_Server_Requests(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Server_FileWorker_InlayHints(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Server_GoTo(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Server_Requests(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Server_FileWorker_InlayHints(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Server_FileWorker_InlayHints(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Server_FileWorker_InlayHints(builtin);
}
#ifdef __cplusplus
}
#endif
