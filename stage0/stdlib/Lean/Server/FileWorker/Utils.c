// Lean compiler output
// Module: Lean.Server.FileWorker.Utils
// Imports: public import Lean.Language.Lean.Types public import Lean.Server.Snapshots public import Lean.Server.AsyncList public import Std.Sync.Mutex import Init.Data.ByteArray.Extra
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
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_io_basemutex_lock(lean_object*);
lean_object* lean_io_basemutex_unlock(lean_object*);
lean_object* l_Lean_instInhabitedPersistentArrayNode_default___redArg();
size_t lean_usize_shift_right(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_left(size_t, size_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Lean_Widget_TaggedText_stripTags___redArg(lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_PersistentArray_append___redArg(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_st_ref_swap(lean_object*, lean_object*);
lean_object* l_Lean_Widget_InteractiveDiagnostic_toDiagnostic(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Server_ServerTask_bindCheap___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Server_ServerTask_mapCheap___redArg(lean_object*, lean_object*);
lean_object* lean_task_pure(lean_object*);
lean_object* l_Lean_Server_mkPublishDiagnosticsNotification(lean_object*, lean_object*, lean_object*);
lean_object* lean_io_mono_ms_now();
lean_object* l_Std_Mutex_new___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_io_get_random_bytes(size_t);
uint64_t l_ByteArray_toUInt64LE_x21(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_FileWorker_Utils_0__Lean_Server_FileWorker_mkCmdSnaps_go___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_FileWorker_Utils_0__Lean_Server_FileWorker_mkCmdSnaps_go___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_FileWorker_Utils_0__Lean_Server_FileWorker_mkCmdSnaps_go(lean_object*);
static const lean_closure_object l___private_Lean_Server_FileWorker_Utils_0__Lean_Server_FileWorker_mkCmdSnaps___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Server_FileWorker_Utils_0__Lean_Server_FileWorker_mkCmdSnaps_go, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Server_FileWorker_Utils_0__Lean_Server_FileWorker_mkCmdSnaps___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Server_FileWorker_Utils_0__Lean_Server_FileWorker_mkCmdSnaps___lam__0___closed__0_value;
static const lean_ctor_object l___private_Lean_Server_FileWorker_Utils_0__Lean_Server_FileWorker_mkCmdSnaps___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1))}};
static const lean_object* l___private_Lean_Server_FileWorker_Utils_0__Lean_Server_FileWorker_mkCmdSnaps___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Server_FileWorker_Utils_0__Lean_Server_FileWorker_mkCmdSnaps___lam__0___closed__1_value;
static lean_once_cell_t l___private_Lean_Server_FileWorker_Utils_0__Lean_Server_FileWorker_mkCmdSnaps___lam__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Server_FileWorker_Utils_0__Lean_Server_FileWorker_mkCmdSnaps___lam__0___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Server_FileWorker_Utils_0__Lean_Server_FileWorker_mkCmdSnaps___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_FileWorker_Utils_0__Lean_Server_FileWorker_mkCmdSnaps(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_EditableDocumentCore___private__1(lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00Lean_Server_FileWorker_EditableDocumentCore_appendDiagnostics_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00Lean_Server_FileWorker_EditableDocumentCore_appendDiagnostics_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00Lean_Server_FileWorker_EditableDocumentCore_appendDiagnostics_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00Lean_Server_FileWorker_EditableDocumentCore_appendDiagnostics_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_FileWorker_EditableDocumentCore_appendDiagnostics_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_FileWorker_EditableDocumentCore_appendDiagnostics_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_EditableDocumentCore_appendDiagnostics___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_EditableDocumentCore_appendDiagnostics___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_EditableDocumentCore_appendDiagnostics(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_EditableDocumentCore_appendDiagnostics___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_appendStickyDiagnostic_spec__0_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_appendStickyDiagnostic_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_appendStickyDiagnostic_spec__0_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_appendStickyDiagnostic_spec__0_spec__0_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_appendStickyDiagnostic_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_appendStickyDiagnostic_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_appendStickyDiagnostic_spec__0_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_appendStickyDiagnostic_spec__0_spec__0___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_appendStickyDiagnostic_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_appendStickyDiagnostic_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_appendStickyDiagnostic_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_appendStickyDiagnostic_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Server_FileWorker_EditableDocumentCore_appendStickyDiagnostic___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_FileWorker_EditableDocumentCore_appendStickyDiagnostic___lam__0___closed__0;
static lean_once_cell_t l_Lean_Server_FileWorker_EditableDocumentCore_appendStickyDiagnostic___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_FileWorker_EditableDocumentCore_appendStickyDiagnostic___lam__0___closed__1;
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_EditableDocumentCore_appendStickyDiagnostic___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_EditableDocumentCore_appendStickyDiagnostic___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_EditableDocumentCore_appendStickyDiagnostic(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_EditableDocumentCore_appendStickyDiagnostic___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_EditableDocumentCore_collectCurrentDiagnostics___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_EditableDocumentCore_collectCurrentDiagnostics___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Server_FileWorker_EditableDocumentCore_collectCurrentDiagnostics___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Server_FileWorker_EditableDocumentCore_collectCurrentDiagnostics___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Server_FileWorker_EditableDocumentCore_collectCurrentDiagnostics___closed__0 = (const lean_object*)&l_Lean_Server_FileWorker_EditableDocumentCore_collectCurrentDiagnostics___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_EditableDocumentCore_collectCurrentDiagnostics(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_EditableDocumentCore_collectCurrentDiagnostics___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_EditableDocumentCore_update___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_EditableDocumentCore_update___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Server_FileWorker_EditableDocumentCore_update___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Server_FileWorker_EditableDocumentCore_update___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Server_FileWorker_EditableDocumentCore_update___closed__0 = (const lean_object*)&l_Lean_Server_FileWorker_EditableDocumentCore_update___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_EditableDocumentCore_update(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_EditableDocumentCore_update___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_publishDiagnostics_spec__0_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_publishDiagnostics_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_publishDiagnostics_spec__0_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_publishDiagnostics_spec__0_spec__0_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_publishDiagnostics_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_publishDiagnostics_spec__0_spec__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_publishDiagnostics_spec__0_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_publishDiagnostics_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_publishDiagnostics_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_publishDiagnostics_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_publishDiagnostics_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_publishDiagnostics_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Server_FileWorker_EditableDocumentCore_publishDiagnostics___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Server_FileWorker_EditableDocumentCore_publishDiagnostics___lam__0___closed__0 = (const lean_object*)&l_Lean_Server_FileWorker_EditableDocumentCore_publishDiagnostics___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_EditableDocumentCore_publishDiagnostics___lam__0(lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_EditableDocumentCore_publishDiagnostics___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_EditableDocumentCore_publishDiagnostics(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_EditableDocumentCore_publishDiagnostics___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_EditableDocument_versionedIdentifier(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_RpcSession_keepAliveTimeMs;
static lean_once_cell_t l_Lean_Server_FileWorker_RpcSession_new___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_FileWorker_RpcSession_new___closed__0;
static lean_once_cell_t l_Lean_Server_FileWorker_RpcSession_new___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_FileWorker_RpcSession_new___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Server_FileWorker_RpcSession_new(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_RpcSession_new___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_RpcSession_keptAlive(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_RpcSession_keptAlive___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_FileWorker_RpcSession_hasExpired(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_RpcSession_hasExpired___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_FileWorker_Utils_0__Lean_Server_FileWorker_mkCmdSnaps_go___lam__0(lean_object* v_stx_1_, lean_object* v_parserState_2_, lean_object* v_nextCmdSnap_x3f_3_, lean_object* v_result_4_){
_start:
{
lean_object* v_cmdState_5_; lean_object* v___x_7_; uint8_t v_isShared_8_; uint8_t v_isSharedCheck_28_; 
v_cmdState_5_ = lean_ctor_get(v_result_4_, 1);
v_isSharedCheck_28_ = !lean_is_exclusive(v_result_4_);
if (v_isSharedCheck_28_ == 0)
{
lean_object* v_unused_29_; lean_object* v_unused_30_; 
v_unused_29_ = lean_ctor_get(v_result_4_, 2);
lean_dec(v_unused_29_);
v_unused_30_ = lean_ctor_get(v_result_4_, 0);
lean_dec(v_unused_30_);
v___x_7_ = v_result_4_;
v_isShared_8_ = v_isSharedCheck_28_;
goto v_resetjp_6_;
}
else
{
lean_inc(v_cmdState_5_);
lean_dec(v_result_4_);
v___x_7_ = lean_box(0);
v_isShared_8_ = v_isSharedCheck_28_;
goto v_resetjp_6_;
}
v_resetjp_6_:
{
lean_object* v___x_10_; 
if (v_isShared_8_ == 0)
{
lean_ctor_set(v___x_7_, 2, v_cmdState_5_);
lean_ctor_set(v___x_7_, 1, v_parserState_2_);
lean_ctor_set(v___x_7_, 0, v_stx_1_);
v___x_10_ = v___x_7_;
goto v_reusejp_9_;
}
else
{
lean_object* v_reuseFailAlloc_27_; 
v_reuseFailAlloc_27_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_27_, 0, v_stx_1_);
lean_ctor_set(v_reuseFailAlloc_27_, 1, v_parserState_2_);
lean_ctor_set(v_reuseFailAlloc_27_, 2, v_cmdState_5_);
v___x_10_ = v_reuseFailAlloc_27_;
goto v_reusejp_9_;
}
v_reusejp_9_:
{
lean_object* v___y_12_; 
if (!lean_is_scalar(v_nextCmdSnap_x3f_3_))
{
lean_object* v_val_16_; lean_object* v___x_18_; uint8_t v_isShared_19_; uint8_t v_isSharedCheck_26_; 
v_val_16_ = lean_ctor_get(v_nextCmdSnap_x3f_3_, 0);
v_isSharedCheck_26_ = !lean_is_exclusive(v_nextCmdSnap_x3f_3_);
if (v_isSharedCheck_26_ == 0)
{
v___x_18_ = v_nextCmdSnap_x3f_3_;
v_isShared_19_ = v_isSharedCheck_26_;
goto v_resetjp_17_;
}
else
{
lean_inc(v_val_16_);
lean_dec(v_nextCmdSnap_x3f_3_);
v___x_18_ = lean_box(0);
v_isShared_19_ = v_isSharedCheck_26_;
goto v_resetjp_17_;
}
v_resetjp_17_:
{
lean_object* v_task_20_; lean_object* v___x_21_; lean_object* v___x_22_; lean_object* v___x_24_; 
v_task_20_ = lean_ctor_get(v_val_16_, 3);
lean_inc_ref(v_task_20_);
lean_dec(v_val_16_);
v___x_21_ = lean_alloc_closure((void*)(l___private_Lean_Server_FileWorker_Utils_0__Lean_Server_FileWorker_mkCmdSnaps_go), 1, 0);
v___x_22_ = l_Lean_Server_ServerTask_bindCheap___redArg(v_task_20_, v___x_21_);
if (v_isShared_19_ == 0)
{
lean_ctor_set(v___x_18_, 0, v___x_22_);
v___x_24_ = v___x_18_;
goto v_reusejp_23_;
}
else
{
lean_object* v_reuseFailAlloc_25_; 
v_reuseFailAlloc_25_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_25_, 0, v___x_22_);
v___x_24_ = v_reuseFailAlloc_25_;
goto v_reusejp_23_;
}
v_reusejp_23_:
{
v___y_12_ = v___x_24_;
goto v___jp_11_;
}
}
}
else
{
lean_object* v___x_15_; 
v___x_15_ = lean_box(2);
v___y_12_ = v___x_15_;
goto v___jp_11_;
}
v___jp_11_:
{
lean_object* v___x_13_; uint8_t v_tag_14_; 
v___x_13_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_13_, 0, v___x_10_);
lean_ctor_set(v___x_13_, 1, v___y_12_);
v_tag_14_ = 1;
struct lean_results_1 _res = {v___x_13_, v_tag_14_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_FileWorker_Utils_0__Lean_Server_FileWorker_mkCmdSnaps_go___lam__0___boxed(lean_object* v_stx_31_, lean_object* v_parserState_32_, lean_object* v_nextCmdSnap_x3f_33_, lean_object* v_result_34_){
_start:
{
lean_object* v_res_35_; 
{
struct lean_results_1 _res = l___private_Lean_Server_FileWorker_Utils_0__Lean_Server_FileWorker_mkCmdSnaps_go___lam__0(v_stx_31_, v_parserState_32_, v_nextCmdSnap_x3f_33_, v_result_34_);
v_res_35_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_35_, 0, _res.v0);
}
return v_res_35_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_FileWorker_Utils_0__Lean_Server_FileWorker_mkCmdSnaps_go(lean_object* v_cmdParsed_36_){
_start:
{
lean_object* v_elabSnap_37_; lean_object* v_resultSnap_38_; lean_object* v_stx_39_; lean_object* v_parserState_40_; lean_object* v_nextCmdSnap_x3f_41_; lean_object* v_task_42_; lean_object* v___f_43_; lean_object* v___x_44_; 
v_elabSnap_37_ = lean_ctor_get(v_cmdParsed_36_, 3);
v_resultSnap_38_ = lean_ctor_get(v_elabSnap_37_, 2);
lean_inc_ref(v_resultSnap_38_);
v_stx_39_ = lean_ctor_get(v_cmdParsed_36_, 1);
lean_inc(v_stx_39_);
v_parserState_40_ = lean_ctor_get(v_cmdParsed_36_, 2);
lean_inc_ref(v_parserState_40_);
v_nextCmdSnap_x3f_41_ = lean_ctor_get(v_cmdParsed_36_, 4);
lean_inc(v_nextCmdSnap_x3f_41_);
lean_dec_ref(v_cmdParsed_36_);
v_task_42_ = lean_ctor_get(v_resultSnap_38_, 3);
lean_inc_ref(v_task_42_);
lean_dec_ref(v_resultSnap_38_);
v___f_43_ = lean_alloc_closure((void*)(l___private_Lean_Server_FileWorker_Utils_0__Lean_Server_FileWorker_mkCmdSnaps_go___lam__0___boxed), 4, 3);
lean_closure_set(v___f_43_, 0, v_stx_39_);
lean_closure_set(v___f_43_, 1, v_parserState_40_);
lean_closure_set(v___f_43_, 2, v_nextCmdSnap_x3f_41_);
v___x_44_ = l_Lean_Server_ServerTask_mapCheap___redArg(v___f_43_, v_task_42_);
return v___x_44_;
}
}
static lean_object* _init_l___private_Lean_Server_FileWorker_Utils_0__Lean_Server_FileWorker_mkCmdSnaps___lam__0___closed__2(void){
_start:
{
lean_object* v___x_48_; lean_object* v___x_49_; 
v___x_48_ = ((lean_object*)(l___private_Lean_Server_FileWorker_Utils_0__Lean_Server_FileWorker_mkCmdSnaps___lam__0___closed__1));
v___x_49_ = lean_task_pure(v___x_48_);
return v___x_49_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_FileWorker_Utils_0__Lean_Server_FileWorker_mkCmdSnaps___lam__0(lean_object* v_stx_50_, lean_object* v_parserState_51_, lean_object* v_headerProcessed_52_){
_start:
{
lean_object* v_result_x3f_53_; lean_object* v___x_55_; uint8_t v_isShared_56_; uint8_t v_isSharedCheck_83_; 
v_result_x3f_53_ = lean_ctor_get(v_headerProcessed_52_, 2);
v_isSharedCheck_83_ = !lean_is_exclusive(v_headerProcessed_52_);
if (v_isSharedCheck_83_ == 0)
{
lean_object* v_unused_84_; lean_object* v_unused_85_; 
v_unused_84_ = lean_ctor_get(v_headerProcessed_52_, 1);
lean_dec(v_unused_84_);
v_unused_85_ = lean_ctor_get(v_headerProcessed_52_, 0);
lean_dec(v_unused_85_);
v___x_55_ = v_headerProcessed_52_;
v_isShared_56_ = v_isSharedCheck_83_;
goto v_resetjp_54_;
}
else
{
lean_inc(v_result_x3f_53_);
lean_dec(v_headerProcessed_52_);
v___x_55_ = lean_box(0);
v_isShared_56_ = v_isSharedCheck_83_;
goto v_resetjp_54_;
}
v_resetjp_54_:
{
if (lean_obj_tag(v_result_x3f_53_) == 1)
{
lean_object* v_val_57_; lean_object* v___x_59_; uint8_t v_isShared_60_; uint8_t v_isSharedCheck_81_; 
v_val_57_ = lean_ctor_get(v_result_x3f_53_, 0);
v_isSharedCheck_81_ = !lean_is_exclusive(v_result_x3f_53_);
if (v_isSharedCheck_81_ == 0)
{
v___x_59_ = v_result_x3f_53_;
v_isShared_60_ = v_isSharedCheck_81_;
goto v_resetjp_58_;
}
else
{
lean_inc(v_val_57_);
lean_dec(v_result_x3f_53_);
v___x_59_ = lean_box(0);
v_isShared_60_ = v_isSharedCheck_81_;
goto v_resetjp_58_;
}
v_resetjp_58_:
{
lean_object* v_firstCmdSnap_61_; lean_object* v_cmdState_62_; lean_object* v___x_64_; uint8_t v_isShared_65_; uint8_t v_isSharedCheck_80_; 
v_firstCmdSnap_61_ = lean_ctor_get(v_val_57_, 1);
v_cmdState_62_ = lean_ctor_get(v_val_57_, 0);
v_isSharedCheck_80_ = !lean_is_exclusive(v_val_57_);
if (v_isSharedCheck_80_ == 0)
{
v___x_64_ = v_val_57_;
v_isShared_65_ = v_isSharedCheck_80_;
goto v_resetjp_63_;
}
else
{
lean_inc(v_firstCmdSnap_61_);
lean_inc(v_cmdState_62_);
lean_dec(v_val_57_);
v___x_64_ = lean_box(0);
v_isShared_65_ = v_isSharedCheck_80_;
goto v_resetjp_63_;
}
v_resetjp_63_:
{
lean_object* v_task_66_; lean_object* v___x_68_; 
v_task_66_ = lean_ctor_get(v_firstCmdSnap_61_, 3);
lean_inc_ref(v_task_66_);
lean_dec_ref(v_firstCmdSnap_61_);
if (v_isShared_56_ == 0)
{
lean_ctor_set(v___x_55_, 2, v_cmdState_62_);
lean_ctor_set(v___x_55_, 1, v_parserState_51_);
lean_ctor_set(v___x_55_, 0, v_stx_50_);
v___x_68_ = v___x_55_;
goto v_reusejp_67_;
}
else
{
lean_object* v_reuseFailAlloc_79_; 
v_reuseFailAlloc_79_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_79_, 0, v_stx_50_);
lean_ctor_set(v_reuseFailAlloc_79_, 1, v_parserState_51_);
lean_ctor_set(v_reuseFailAlloc_79_, 2, v_cmdState_62_);
v___x_68_ = v_reuseFailAlloc_79_;
goto v_reusejp_67_;
}
v_reusejp_67_:
{
lean_object* v___x_69_; lean_object* v___x_70_; lean_object* v___x_72_; 
v___x_69_ = ((lean_object*)(l___private_Lean_Server_FileWorker_Utils_0__Lean_Server_FileWorker_mkCmdSnaps___lam__0___closed__0));
v___x_70_ = l_Lean_Server_ServerTask_bindCheap___redArg(v_task_66_, v___x_69_);
if (v_isShared_60_ == 0)
{
lean_ctor_set(v___x_59_, 0, v___x_70_);
v___x_72_ = v___x_59_;
goto v_reusejp_71_;
}
else
{
lean_object* v_reuseFailAlloc_78_; 
v_reuseFailAlloc_78_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_78_, 0, v___x_70_);
v___x_72_ = v_reuseFailAlloc_78_;
goto v_reusejp_71_;
}
v_reusejp_71_:
{
lean_object* v___x_74_; 
if (v_isShared_65_ == 0)
{
lean_ctor_set(v___x_64_, 1, v___x_72_);
lean_ctor_set(v___x_64_, 0, v___x_68_);
v___x_74_ = v___x_64_;
goto v_reusejp_73_;
}
else
{
lean_object* v_reuseFailAlloc_77_; 
v_reuseFailAlloc_77_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_77_, 0, v___x_68_);
lean_ctor_set(v_reuseFailAlloc_77_, 1, v___x_72_);
v___x_74_ = v_reuseFailAlloc_77_;
goto v_reusejp_73_;
}
v_reusejp_73_:
{
lean_object* v___x_75_; lean_object* v___x_76_; 
v___x_75_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_75_, 0, v___x_74_);
v___x_76_ = lean_task_pure(v___x_75_);
return v___x_76_;
}
}
}
}
}
}
else
{
lean_object* v___x_82_; 
lean_del_object(v___x_55_);
lean_dec(v_result_x3f_53_);
lean_dec_ref(v_parserState_51_);
lean_dec(v_stx_50_);
v___x_82_ = lean_obj_once(&l___private_Lean_Server_FileWorker_Utils_0__Lean_Server_FileWorker_mkCmdSnaps___lam__0___closed__2, &l___private_Lean_Server_FileWorker_Utils_0__Lean_Server_FileWorker_mkCmdSnaps___lam__0___closed__2_once, _init_l___private_Lean_Server_FileWorker_Utils_0__Lean_Server_FileWorker_mkCmdSnaps___lam__0___closed__2);
return v___x_82_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_FileWorker_Utils_0__Lean_Server_FileWorker_mkCmdSnaps(lean_object* v_initSnap_86_){
_start:
{
lean_object* v_result_x3f_87_; 
v_result_x3f_87_ = lean_ctor_get(v_initSnap_86_, 4);
lean_inc(v_result_x3f_87_);
if (lean_obj_tag(v_result_x3f_87_) == 1)
{
lean_object* v_val_88_; lean_object* v___x_90_; uint8_t v_isShared_91_; uint8_t v_isSharedCheck_101_; 
v_val_88_ = lean_ctor_get(v_result_x3f_87_, 0);
v_isSharedCheck_101_ = !lean_is_exclusive(v_result_x3f_87_);
if (v_isSharedCheck_101_ == 0)
{
v___x_90_ = v_result_x3f_87_;
v_isShared_91_ = v_isSharedCheck_101_;
goto v_resetjp_89_;
}
else
{
lean_inc(v_val_88_);
lean_dec(v_result_x3f_87_);
v___x_90_ = lean_box(0);
v_isShared_91_ = v_isSharedCheck_101_;
goto v_resetjp_89_;
}
v_resetjp_89_:
{
lean_object* v_processedSnap_92_; lean_object* v_stx_93_; lean_object* v_parserState_94_; lean_object* v_task_95_; lean_object* v___f_96_; lean_object* v___x_97_; lean_object* v___x_99_; 
v_processedSnap_92_ = lean_ctor_get(v_val_88_, 1);
lean_inc_ref(v_processedSnap_92_);
v_stx_93_ = lean_ctor_get(v_initSnap_86_, 3);
lean_inc(v_stx_93_);
lean_dec_ref(v_initSnap_86_);
v_parserState_94_ = lean_ctor_get(v_val_88_, 0);
lean_inc_ref(v_parserState_94_);
lean_dec(v_val_88_);
v_task_95_ = lean_ctor_get(v_processedSnap_92_, 3);
lean_inc_ref(v_task_95_);
lean_dec_ref(v_processedSnap_92_);
v___f_96_ = lean_alloc_closure((void*)(l___private_Lean_Server_FileWorker_Utils_0__Lean_Server_FileWorker_mkCmdSnaps___lam__0), 3, 2);
lean_closure_set(v___f_96_, 0, v_stx_93_);
lean_closure_set(v___f_96_, 1, v_parserState_94_);
v___x_97_ = l_Lean_Server_ServerTask_bindCheap___redArg(v_task_95_, v___f_96_);
if (v_isShared_91_ == 0)
{
lean_ctor_set(v___x_90_, 0, v___x_97_);
v___x_99_ = v___x_90_;
goto v_reusejp_98_;
}
else
{
lean_object* v_reuseFailAlloc_100_; 
v_reuseFailAlloc_100_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_100_, 0, v___x_97_);
v___x_99_ = v_reuseFailAlloc_100_;
goto v_reusejp_98_;
}
v_reusejp_98_:
{
return v___x_99_;
}
}
}
else
{
lean_object* v___x_102_; 
lean_dec(v_result_x3f_87_);
lean_dec_ref(v_initSnap_86_);
v___x_102_ = lean_box(2);
return v___x_102_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_EditableDocumentCore___private__1(lean_object* v_initSnap_103_){
_start:
{
lean_object* v___x_104_; 
v___x_104_ = l___private_Lean_Server_FileWorker_Utils_0__Lean_Server_FileWorker_mkCmdSnaps(v_initSnap_103_);
return v___x_104_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00Lean_Server_FileWorker_EditableDocumentCore_appendDiagnostics_spec__1___redArg(lean_object* v_mutex_105_, lean_object* v_k_106_){
_start:
{
lean_object* v_ref_108_; lean_object* v_mutex_109_; lean_object* v___x_110_; lean_object* v___x_111_; lean_object* v___x_112_; 
v_ref_108_ = lean_ctor_get(v_mutex_105_, 0);
lean_inc(v_ref_108_);
v_mutex_109_ = lean_ctor_get(v_mutex_105_, 1);
lean_inc(v_mutex_109_);
lean_dec_ref(v_mutex_105_);
v___x_110_ = lean_io_basemutex_lock(v_mutex_109_);
v___x_111_ = lean_apply_2(v_k_106_, v_ref_108_, lean_box(0));
v___x_112_ = lean_io_basemutex_unlock(v_mutex_109_);
lean_dec(v_mutex_109_);
return v___x_111_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00Lean_Server_FileWorker_EditableDocumentCore_appendDiagnostics_spec__1___redArg___boxed(lean_object* v_mutex_113_, lean_object* v_k_114_, lean_object* v___y_115_){
_start:
{
lean_object* v_res_116_; 
v_res_116_ = l_Std_Mutex_atomically___at___00Lean_Server_FileWorker_EditableDocumentCore_appendDiagnostics_spec__1___redArg(v_mutex_113_, v_k_114_);
return v_res_116_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00Lean_Server_FileWorker_EditableDocumentCore_appendDiagnostics_spec__1(lean_object* v_00_u03b1_117_, lean_object* v_00_u03b2_118_, lean_object* v_mutex_119_, lean_object* v_k_120_){
_start:
{
lean_object* v___x_122_; 
v___x_122_ = l_Std_Mutex_atomically___at___00Lean_Server_FileWorker_EditableDocumentCore_appendDiagnostics_spec__1___redArg(v_mutex_119_, v_k_120_);
return v___x_122_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00Lean_Server_FileWorker_EditableDocumentCore_appendDiagnostics_spec__1___boxed(lean_object* v_00_u03b1_123_, lean_object* v_00_u03b2_124_, lean_object* v_mutex_125_, lean_object* v_k_126_, lean_object* v___y_127_){
_start:
{
lean_object* v_res_128_; 
v_res_128_ = l_Std_Mutex_atomically___at___00Lean_Server_FileWorker_EditableDocumentCore_appendDiagnostics_spec__1(v_00_u03b1_123_, v_00_u03b2_124_, v_mutex_125_, v_k_126_);
return v_res_128_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_FileWorker_EditableDocumentCore_appendDiagnostics_spec__0(lean_object* v_as_129_, size_t v_i_130_, size_t v_stop_131_, lean_object* v_b_132_){
_start:
{
uint8_t v___x_133_; 
v___x_133_ = lean_usize_dec_eq(v_i_130_, v_stop_131_);
if (v___x_133_ == 0)
{
lean_object* v___x_134_; lean_object* v___x_135_; size_t v___x_136_; size_t v___x_137_; 
v___x_134_ = lean_array_uget_borrowed(v_as_129_, v_i_130_);
lean_inc(v___x_134_);
v___x_135_ = l_Lean_PersistentArray_push___redArg(v_b_132_, v___x_134_);
v___x_136_ = ((size_t)1ULL);
v___x_137_ = lean_usize_add(v_i_130_, v___x_136_);
v_i_130_ = v___x_137_;
v_b_132_ = v___x_135_;
goto _start;
}
else
{
return v_b_132_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_FileWorker_EditableDocumentCore_appendDiagnostics_spec__0___boxed(lean_object* v_as_139_, lean_object* v_i_140_, lean_object* v_stop_141_, lean_object* v_b_142_){
_start:
{
size_t v_i_boxed_143_; size_t v_stop_boxed_144_; lean_object* v_res_145_; 
v_i_boxed_143_ = lean_unbox_usize(v_i_140_);
lean_dec(v_i_140_);
v_stop_boxed_144_ = lean_unbox_usize(v_stop_141_);
lean_dec(v_stop_141_);
v_res_145_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_FileWorker_EditableDocumentCore_appendDiagnostics_spec__0(v_as_139_, v_i_boxed_143_, v_stop_boxed_144_, v_b_142_);
lean_dec_ref(v_as_139_);
return v_res_145_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_EditableDocumentCore_appendDiagnostics___lam__0(lean_object* v_diags_146_, lean_object* v___y_147_){
_start:
{
lean_object* v___x_149_; lean_object* v_stickyDiagsRef_150_; lean_object* v_diags_151_; uint8_t v_isIncremental_152_; lean_object* v_publishedDiagsAmount_153_; lean_object* v___x_155_; uint8_t v_isShared_156_; uint8_t v_isSharedCheck_170_; 
v___x_149_ = lean_st_ref_take(v___y_147_);
v_stickyDiagsRef_150_ = lean_ctor_get(v___x_149_, 0);
v_diags_151_ = lean_ctor_get(v___x_149_, 1);
v_isIncremental_152_ = lean_ctor_get_uint8(v___x_149_, sizeof(void*)*3);
v_publishedDiagsAmount_153_ = lean_ctor_get(v___x_149_, 2);
v_isSharedCheck_170_ = !lean_is_exclusive(v___x_149_);
if (v_isSharedCheck_170_ == 0)
{
v___x_155_ = v___x_149_;
v_isShared_156_ = v_isSharedCheck_170_;
goto v_resetjp_154_;
}
else
{
lean_inc(v_publishedDiagsAmount_153_);
lean_inc(v_diags_151_);
lean_inc(v_stickyDiagsRef_150_);
lean_dec(v___x_149_);
v___x_155_ = lean_box(0);
v_isShared_156_ = v_isSharedCheck_170_;
goto v_resetjp_154_;
}
v_resetjp_154_:
{
lean_object* v___x_157_; lean_object* v___y_159_; lean_object* v___x_164_; lean_object* v___x_165_; uint8_t v___x_166_; 
v___x_157_ = lean_box(0);
v___x_164_ = lean_unsigned_to_nat(0u);
v___x_165_ = lean_array_get_size(v_diags_146_);
v___x_166_ = lean_nat_dec_lt(v___x_164_, v___x_165_);
if (v___x_166_ == 0)
{
v___y_159_ = v_diags_151_;
goto v___jp_158_;
}
else
{
size_t v___x_167_; size_t v___x_168_; lean_object* v___x_169_; 
v___x_167_ = ((size_t)0ULL);
v___x_168_ = lean_usize_of_nat(v___x_165_);
v___x_169_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_FileWorker_EditableDocumentCore_appendDiagnostics_spec__0(v_diags_146_, v___x_167_, v___x_168_, v_diags_151_);
v___y_159_ = v___x_169_;
goto v___jp_158_;
}
v___jp_158_:
{
lean_object* v___x_161_; 
if (v_isShared_156_ == 0)
{
lean_ctor_set(v___x_155_, 1, v___y_159_);
v___x_161_ = v___x_155_;
goto v_reusejp_160_;
}
else
{
lean_object* v_reuseFailAlloc_163_; 
v_reuseFailAlloc_163_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_163_, 0, v_stickyDiagsRef_150_);
lean_ctor_set(v_reuseFailAlloc_163_, 1, v___y_159_);
lean_ctor_set(v_reuseFailAlloc_163_, 2, v_publishedDiagsAmount_153_);
lean_ctor_set_uint8(v_reuseFailAlloc_163_, sizeof(void*)*3, v_isIncremental_152_);
v___x_161_ = v_reuseFailAlloc_163_;
goto v_reusejp_160_;
}
v_reusejp_160_:
{
lean_object* v___x_162_; 
v___x_162_ = lean_st_ref_put(v___y_147_, v___x_161_);
return v___x_157_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_EditableDocumentCore_appendDiagnostics___lam__0___boxed(lean_object* v_diags_171_, lean_object* v___y_172_, lean_object* v___y_173_){
_start:
{
lean_object* v_res_174_; 
v_res_174_ = l_Lean_Server_FileWorker_EditableDocumentCore_appendDiagnostics___lam__0(v_diags_171_, v___y_172_);
lean_dec(v___y_172_);
lean_dec_ref(v_diags_171_);
return v_res_174_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_EditableDocumentCore_appendDiagnostics(lean_object* v_doc_175_, lean_object* v_diags_176_){
_start:
{
lean_object* v_diagnosticsMutex_178_; lean_object* v___f_179_; lean_object* v___x_180_; 
v_diagnosticsMutex_178_ = lean_ctor_get(v_doc_175_, 3);
lean_inc_ref(v_diagnosticsMutex_178_);
lean_dec_ref(v_doc_175_);
v___f_179_ = lean_alloc_closure((void*)(l_Lean_Server_FileWorker_EditableDocumentCore_appendDiagnostics___lam__0___boxed), 3, 1);
lean_closure_set(v___f_179_, 0, v_diags_176_);
v___x_180_ = l_Std_Mutex_atomically___at___00Lean_Server_FileWorker_EditableDocumentCore_appendDiagnostics_spec__1___redArg(v_diagnosticsMutex_178_, v___f_179_);
return v___x_180_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_EditableDocumentCore_appendDiagnostics___boxed(lean_object* v_doc_181_, lean_object* v_diags_182_, lean_object* v_a_183_){
_start:
{
lean_object* v_res_184_; 
v_res_184_ = l_Lean_Server_FileWorker_EditableDocumentCore_appendDiagnostics(v_doc_181_, v_diags_182_);
return v_res_184_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_appendStickyDiagnostic_spec__0_spec__1(lean_object* v_diagnostic_185_, lean_object* v_as_186_, size_t v_i_187_, size_t v_stop_188_, lean_object* v_b_189_){
_start:
{
lean_object* v___y_191_; uint8_t v___x_195_; 
v___x_195_ = lean_usize_dec_eq(v_i_187_, v_stop_188_);
if (v___x_195_ == 0)
{
lean_object* v___x_196_; lean_object* v_message_197_; lean_object* v_message_198_; lean_object* v___x_199_; lean_object* v___x_200_; uint8_t v___x_201_; 
v___x_196_ = lean_array_uget_borrowed(v_as_186_, v_i_187_);
v_message_197_ = lean_ctor_get(v___x_196_, 6);
v_message_198_ = lean_ctor_get(v_diagnostic_185_, 6);
lean_inc(v_message_197_);
v___x_199_ = l_Lean_Widget_TaggedText_stripTags___redArg(v_message_197_);
lean_inc(v_message_198_);
v___x_200_ = l_Lean_Widget_TaggedText_stripTags___redArg(v_message_198_);
v___x_201_ = lean_string_dec_eq(v___x_199_, v___x_200_);
lean_dec_ref(v___x_200_);
lean_dec_ref(v___x_199_);
if (v___x_201_ == 0)
{
lean_object* v___x_202_; 
lean_inc(v___x_196_);
v___x_202_ = l_Lean_PersistentArray_push___redArg(v_b_189_, v___x_196_);
v___y_191_ = v___x_202_;
goto v___jp_190_;
}
else
{
v___y_191_ = v_b_189_;
goto v___jp_190_;
}
}
else
{
lean_dec_ref(v_diagnostic_185_);
return v_b_189_;
}
v___jp_190_:
{
size_t v___x_192_; size_t v___x_193_; 
v___x_192_ = ((size_t)1ULL);
v___x_193_ = lean_usize_add(v_i_187_, v___x_192_);
v_i_187_ = v___x_193_;
v_b_189_ = v___y_191_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_appendStickyDiagnostic_spec__0_spec__1___boxed(lean_object* v_diagnostic_203_, lean_object* v_as_204_, lean_object* v_i_205_, lean_object* v_stop_206_, lean_object* v_b_207_){
_start:
{
size_t v_i_boxed_208_; size_t v_stop_boxed_209_; lean_object* v_res_210_; 
v_i_boxed_208_ = lean_unbox_usize(v_i_205_);
lean_dec(v_i_205_);
v_stop_boxed_209_ = lean_unbox_usize(v_stop_206_);
lean_dec(v_stop_206_);
v_res_210_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_appendStickyDiagnostic_spec__0_spec__1(v_diagnostic_203_, v_as_204_, v_i_boxed_208_, v_stop_boxed_209_, v_b_207_);
lean_dec_ref(v_as_204_);
return v_res_210_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_appendStickyDiagnostic_spec__0_spec__2(lean_object* v_diagnostic_211_, lean_object* v_x_212_, lean_object* v_x_213_){
_start:
{
if (lean_ptr_tag(v_x_212_) == 0)
{
lean_object* v_cs_214_; lean_object* v___x_215_; lean_object* v___x_216_; uint8_t v___x_217_; 
v_cs_214_ = lean_ctor_get(v_x_212_, 0);
v___x_215_ = lean_unsigned_to_nat(0u);
v___x_216_ = lean_array_get_size(v_cs_214_);
v___x_217_ = lean_nat_dec_lt(v___x_215_, v___x_216_);
if (v___x_217_ == 0)
{
lean_dec_ref(v_diagnostic_211_);
return v_x_213_;
}
else
{
size_t v___x_218_; size_t v___x_219_; lean_object* v___x_220_; 
v___x_218_ = ((size_t)0ULL);
v___x_219_ = lean_usize_of_nat(v___x_216_);
v___x_220_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_appendStickyDiagnostic_spec__0_spec__0_spec__1(v_diagnostic_211_, v_cs_214_, v___x_218_, v___x_219_, v_x_213_);
return v___x_220_;
}
}
else
{
lean_object* v_vs_221_; lean_object* v___x_222_; lean_object* v___x_223_; uint8_t v___x_224_; 
v_vs_221_ = lean_ctor_get(v_x_212_, 0);
v___x_222_ = lean_unsigned_to_nat(0u);
v___x_223_ = lean_array_get_size(v_vs_221_);
v___x_224_ = lean_nat_dec_lt(v___x_222_, v___x_223_);
if (v___x_224_ == 0)
{
lean_dec_ref(v_diagnostic_211_);
return v_x_213_;
}
else
{
size_t v___x_225_; size_t v___x_226_; lean_object* v___x_227_; 
v___x_225_ = ((size_t)0ULL);
v___x_226_ = lean_usize_of_nat(v___x_223_);
v___x_227_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_appendStickyDiagnostic_spec__0_spec__1(v_diagnostic_211_, v_vs_221_, v___x_225_, v___x_226_, v_x_213_);
return v___x_227_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_appendStickyDiagnostic_spec__0_spec__0_spec__1(lean_object* v_diagnostic_228_, lean_object* v_as_229_, size_t v_i_230_, size_t v_stop_231_, lean_object* v_b_232_){
_start:
{
uint8_t v___x_233_; 
v___x_233_ = lean_usize_dec_eq(v_i_230_, v_stop_231_);
if (v___x_233_ == 0)
{
lean_object* v___x_234_; lean_object* v___x_235_; size_t v___x_236_; size_t v___x_237_; 
v___x_234_ = lean_array_uget_borrowed(v_as_229_, v_i_230_);
lean_inc_ref(v_diagnostic_228_);
v___x_235_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_appendStickyDiagnostic_spec__0_spec__2(v_diagnostic_228_, v___x_234_, v_b_232_);
v___x_236_ = ((size_t)1ULL);
v___x_237_ = lean_usize_add(v_i_230_, v___x_236_);
v_i_230_ = v___x_237_;
v_b_232_ = v___x_235_;
goto _start;
}
else
{
lean_dec_ref(v_diagnostic_228_);
return v_b_232_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_appendStickyDiagnostic_spec__0_spec__0_spec__1___boxed(lean_object* v_diagnostic_239_, lean_object* v_as_240_, lean_object* v_i_241_, lean_object* v_stop_242_, lean_object* v_b_243_){
_start:
{
size_t v_i_boxed_244_; size_t v_stop_boxed_245_; lean_object* v_res_246_; 
v_i_boxed_244_ = lean_unbox_usize(v_i_241_);
lean_dec(v_i_241_);
v_stop_boxed_245_ = lean_unbox_usize(v_stop_242_);
lean_dec(v_stop_242_);
v_res_246_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_appendStickyDiagnostic_spec__0_spec__0_spec__1(v_diagnostic_239_, v_as_240_, v_i_boxed_244_, v_stop_boxed_245_, v_b_243_);
lean_dec_ref(v_as_240_);
return v_res_246_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_appendStickyDiagnostic_spec__0_spec__2___boxed(lean_object* v_diagnostic_247_, lean_object* v_x_248_, lean_object* v_x_249_){
_start:
{
lean_object* v_res_250_; 
v_res_250_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_appendStickyDiagnostic_spec__0_spec__2(v_diagnostic_247_, v_x_248_, v_x_249_);
lean_dec_ref(v_x_248_);
return v_res_250_;
}
}
static lean_object* _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_appendStickyDiagnostic_spec__0_spec__0___closed__0(void){
_start:
{
lean_object* v___x_251_; 
v___x_251_ = l_Lean_instInhabitedPersistentArrayNode_default___redArg();
return v___x_251_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_appendStickyDiagnostic_spec__0_spec__0(lean_object* v_diagnostic_252_, lean_object* v_x_253_, size_t v_x_254_, size_t v_x_255_, lean_object* v_x_256_){
_start:
{
if (lean_ptr_tag(v_x_253_) == 0)
{
lean_object* v_cs_257_; lean_object* v___x_258_; size_t v___x_259_; lean_object* v_j_260_; lean_object* v___x_261_; size_t v___x_262_; size_t v___x_263_; size_t v___x_264_; size_t v___x_265_; size_t v___x_266_; size_t v___x_267_; lean_object* v___x_268_; lean_object* v___x_269_; lean_object* v___x_270_; lean_object* v___x_271_; uint8_t v___x_272_; 
v_cs_257_ = lean_ctor_get(v_x_253_, 0);
v___x_258_ = lean_obj_once(&l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_appendStickyDiagnostic_spec__0_spec__0___closed__0, &l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_appendStickyDiagnostic_spec__0_spec__0___closed__0_once, _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_appendStickyDiagnostic_spec__0_spec__0___closed__0);
v___x_259_ = lean_usize_shift_right(v_x_254_, v_x_255_);
v_j_260_ = lean_usize_to_nat(v___x_259_);
v___x_261_ = lean_array_get_borrowed(v___x_258_, v_cs_257_, v_j_260_);
v___x_262_ = ((size_t)1ULL);
v___x_263_ = lean_usize_shift_left(v___x_262_, v_x_255_);
v___x_264_ = lean_usize_sub(v___x_263_, v___x_262_);
v___x_265_ = lean_usize_land(v_x_254_, v___x_264_);
v___x_266_ = ((size_t)5ULL);
v___x_267_ = lean_usize_sub(v_x_255_, v___x_266_);
lean_inc_ref(v_diagnostic_252_);
v___x_268_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_appendStickyDiagnostic_spec__0_spec__0(v_diagnostic_252_, v___x_261_, v___x_265_, v___x_267_, v_x_256_);
v___x_269_ = lean_unsigned_to_nat(1u);
v___x_270_ = lean_nat_add(v_j_260_, v___x_269_);
lean_dec(v_j_260_);
v___x_271_ = lean_array_get_size(v_cs_257_);
v___x_272_ = lean_nat_dec_lt(v___x_270_, v___x_271_);
if (v___x_272_ == 0)
{
lean_dec(v___x_270_);
lean_dec_ref(v_diagnostic_252_);
return v___x_268_;
}
else
{
size_t v___x_273_; size_t v___x_274_; lean_object* v___x_275_; 
v___x_273_ = lean_usize_of_nat(v___x_270_);
lean_dec(v___x_270_);
v___x_274_ = lean_usize_of_nat(v___x_271_);
v___x_275_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_appendStickyDiagnostic_spec__0_spec__0_spec__1(v_diagnostic_252_, v_cs_257_, v___x_273_, v___x_274_, v___x_268_);
return v___x_275_;
}
}
else
{
lean_object* v_vs_276_; lean_object* v___x_277_; lean_object* v___x_278_; uint8_t v___x_279_; 
v_vs_276_ = lean_ctor_get(v_x_253_, 0);
v___x_277_ = lean_usize_to_nat(v_x_254_);
v___x_278_ = lean_array_get_size(v_vs_276_);
v___x_279_ = lean_nat_dec_lt(v___x_277_, v___x_278_);
if (v___x_279_ == 0)
{
lean_dec(v___x_277_);
lean_dec_ref(v_diagnostic_252_);
return v_x_256_;
}
else
{
size_t v___x_280_; size_t v___x_281_; lean_object* v___x_282_; 
v___x_280_ = lean_usize_of_nat(v___x_277_);
lean_dec(v___x_277_);
v___x_281_ = lean_usize_of_nat(v___x_278_);
v___x_282_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_appendStickyDiagnostic_spec__0_spec__1(v_diagnostic_252_, v_vs_276_, v___x_280_, v___x_281_, v_x_256_);
return v___x_282_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_appendStickyDiagnostic_spec__0_spec__0___boxed(lean_object* v_diagnostic_283_, lean_object* v_x_284_, lean_object* v_x_285_, lean_object* v_x_286_, lean_object* v_x_287_){
_start:
{
size_t v_x_1099__boxed_288_; size_t v_x_1100__boxed_289_; lean_object* v_res_290_; 
v_x_1099__boxed_288_ = lean_unbox_usize(v_x_285_);
lean_dec(v_x_285_);
v_x_1100__boxed_289_ = lean_unbox_usize(v_x_286_);
lean_dec(v_x_286_);
v_res_290_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_appendStickyDiagnostic_spec__0_spec__0(v_diagnostic_283_, v_x_284_, v_x_1099__boxed_288_, v_x_1100__boxed_289_, v_x_287_);
lean_dec_ref(v_x_284_);
return v_res_290_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_appendStickyDiagnostic_spec__0(lean_object* v_diagnostic_291_, lean_object* v_t_292_, lean_object* v_init_293_, lean_object* v_start_294_){
_start:
{
lean_object* v___x_295_; uint8_t v___x_296_; 
v___x_295_ = lean_unsigned_to_nat(0u);
v___x_296_ = lean_nat_dec_eq(v_start_294_, v___x_295_);
if (v___x_296_ == 0)
{
lean_object* v_root_297_; lean_object* v_tail_298_; size_t v_shift_299_; lean_object* v_tailOff_300_; uint8_t v___x_301_; 
v_root_297_ = lean_ctor_get(v_t_292_, 0);
v_tail_298_ = lean_ctor_get(v_t_292_, 1);
v_shift_299_ = lean_ctor_get_usize(v_t_292_, 4);
v_tailOff_300_ = lean_ctor_get(v_t_292_, 3);
v___x_301_ = lean_nat_dec_le(v_tailOff_300_, v_start_294_);
if (v___x_301_ == 0)
{
size_t v___x_302_; lean_object* v___x_303_; lean_object* v___x_304_; uint8_t v___x_305_; 
v___x_302_ = lean_usize_of_nat(v_start_294_);
lean_inc_ref(v_diagnostic_291_);
v___x_303_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_appendStickyDiagnostic_spec__0_spec__0(v_diagnostic_291_, v_root_297_, v___x_302_, v_shift_299_, v_init_293_);
v___x_304_ = lean_array_get_size(v_tail_298_);
v___x_305_ = lean_nat_dec_lt(v___x_295_, v___x_304_);
if (v___x_305_ == 0)
{
lean_dec_ref(v_diagnostic_291_);
return v___x_303_;
}
else
{
size_t v___x_306_; size_t v___x_307_; lean_object* v___x_308_; 
v___x_306_ = ((size_t)0ULL);
v___x_307_ = lean_usize_of_nat(v___x_304_);
v___x_308_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_appendStickyDiagnostic_spec__0_spec__1(v_diagnostic_291_, v_tail_298_, v___x_306_, v___x_307_, v___x_303_);
return v___x_308_;
}
}
else
{
lean_object* v___x_309_; lean_object* v___x_310_; uint8_t v___x_311_; 
v___x_309_ = lean_nat_sub(v_start_294_, v_tailOff_300_);
v___x_310_ = lean_array_get_size(v_tail_298_);
v___x_311_ = lean_nat_dec_lt(v___x_309_, v___x_310_);
if (v___x_311_ == 0)
{
lean_dec(v___x_309_);
lean_dec_ref(v_diagnostic_291_);
return v_init_293_;
}
else
{
size_t v___x_312_; size_t v___x_313_; lean_object* v___x_314_; 
v___x_312_ = lean_usize_of_nat(v___x_309_);
lean_dec(v___x_309_);
v___x_313_ = lean_usize_of_nat(v___x_310_);
v___x_314_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_appendStickyDiagnostic_spec__0_spec__1(v_diagnostic_291_, v_tail_298_, v___x_312_, v___x_313_, v_init_293_);
return v___x_314_;
}
}
}
else
{
lean_object* v_root_315_; lean_object* v_tail_316_; lean_object* v___x_317_; lean_object* v___x_318_; uint8_t v___x_319_; 
v_root_315_ = lean_ctor_get(v_t_292_, 0);
v_tail_316_ = lean_ctor_get(v_t_292_, 1);
lean_inc_ref(v_diagnostic_291_);
v___x_317_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_appendStickyDiagnostic_spec__0_spec__2(v_diagnostic_291_, v_root_315_, v_init_293_);
v___x_318_ = lean_array_get_size(v_tail_316_);
v___x_319_ = lean_nat_dec_lt(v___x_295_, v___x_318_);
if (v___x_319_ == 0)
{
lean_dec_ref(v_diagnostic_291_);
return v___x_317_;
}
else
{
size_t v___x_320_; size_t v___x_321_; lean_object* v___x_322_; 
v___x_320_ = ((size_t)0ULL);
v___x_321_ = lean_usize_of_nat(v___x_318_);
v___x_322_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_appendStickyDiagnostic_spec__0_spec__1(v_diagnostic_291_, v_tail_316_, v___x_320_, v___x_321_, v___x_317_);
return v___x_322_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_appendStickyDiagnostic_spec__0___boxed(lean_object* v_diagnostic_323_, lean_object* v_t_324_, lean_object* v_init_325_, lean_object* v_start_326_){
_start:
{
lean_object* v_res_327_; 
v_res_327_ = l_Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_appendStickyDiagnostic_spec__0(v_diagnostic_323_, v_t_324_, v_init_325_, v_start_326_);
lean_dec(v_start_326_);
lean_dec_ref(v_t_324_);
return v_res_327_;
}
}
static lean_object* _init_l_Lean_Server_FileWorker_EditableDocumentCore_appendStickyDiagnostic___lam__0___closed__0(void){
_start:
{
lean_object* v___x_328_; lean_object* v___x_329_; lean_object* v___x_330_; 
v___x_328_ = lean_unsigned_to_nat(32u);
v___x_329_ = lean_mk_empty_array_with_capacity(v___x_328_);
v___x_330_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_330_, 0, v___x_329_);
return v___x_330_;
}
}
static lean_object* _init_l_Lean_Server_FileWorker_EditableDocumentCore_appendStickyDiagnostic___lam__0___closed__1(void){
_start:
{
size_t v___x_331_; lean_object* v___x_332_; lean_object* v___x_333_; lean_object* v___x_334_; lean_object* v___x_335_; lean_object* v___x_336_; 
v___x_331_ = ((size_t)5ULL);
v___x_332_ = lean_unsigned_to_nat(0u);
v___x_333_ = lean_unsigned_to_nat(32u);
v___x_334_ = lean_mk_empty_array_with_capacity(v___x_333_);
v___x_335_ = lean_obj_once(&l_Lean_Server_FileWorker_EditableDocumentCore_appendStickyDiagnostic___lam__0___closed__0, &l_Lean_Server_FileWorker_EditableDocumentCore_appendStickyDiagnostic___lam__0___closed__0_once, _init_l_Lean_Server_FileWorker_EditableDocumentCore_appendStickyDiagnostic___lam__0___closed__0);
v___x_336_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_336_, 0, v___x_335_);
lean_ctor_set(v___x_336_, 1, v___x_334_);
lean_ctor_set(v___x_336_, 2, v___x_332_);
lean_ctor_set(v___x_336_, 3, v___x_332_);
lean_ctor_set_usize(v___x_336_, 4, v___x_331_);
return v___x_336_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_EditableDocumentCore_appendStickyDiagnostic___lam__0(lean_object* v_diagnostic_337_, lean_object* v___y_338_){
_start:
{
lean_object* v___x_340_; lean_object* v_stickyDiagsRef_341_; lean_object* v_diags_342_; lean_object* v_publishedDiagsAmount_343_; lean_object* v___x_345_; uint8_t v_isShared_346_; uint8_t v_isSharedCheck_359_; 
v___x_340_ = lean_st_ref_get(v___y_338_);
v_stickyDiagsRef_341_ = lean_ctor_get(v___x_340_, 0);
v_diags_342_ = lean_ctor_get(v___x_340_, 1);
v_publishedDiagsAmount_343_ = lean_ctor_get(v___x_340_, 2);
v_isSharedCheck_359_ = !lean_is_exclusive(v___x_340_);
if (v_isSharedCheck_359_ == 0)
{
v___x_345_ = v___x_340_;
v_isShared_346_ = v_isSharedCheck_359_;
goto v_resetjp_344_;
}
else
{
lean_inc(v_publishedDiagsAmount_343_);
lean_inc(v_diags_342_);
lean_inc(v_stickyDiagsRef_341_);
lean_dec(v___x_340_);
v___x_345_ = lean_box(0);
v_isShared_346_ = v_isSharedCheck_359_;
goto v_resetjp_344_;
}
v_resetjp_344_:
{
lean_object* v___x_347_; lean_object* v___x_348_; lean_object* v___x_349_; lean_object* v_stickyDiags_350_; lean_object* v___x_351_; lean_object* v___x_352_; uint8_t v___x_353_; lean_object* v___x_355_; 
v___x_347_ = lean_st_ref_take(v_stickyDiagsRef_341_);
v___x_348_ = lean_unsigned_to_nat(0u);
v___x_349_ = lean_obj_once(&l_Lean_Server_FileWorker_EditableDocumentCore_appendStickyDiagnostic___lam__0___closed__1, &l_Lean_Server_FileWorker_EditableDocumentCore_appendStickyDiagnostic___lam__0___closed__1_once, _init_l_Lean_Server_FileWorker_EditableDocumentCore_appendStickyDiagnostic___lam__0___closed__1);
lean_inc_ref(v_diagnostic_337_);
v_stickyDiags_350_ = l_Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_appendStickyDiagnostic_spec__0(v_diagnostic_337_, v___x_347_, v___x_349_, v___x_348_);
lean_dec(v___x_347_);
v___x_351_ = l_Lean_PersistentArray_push___redArg(v_stickyDiags_350_, v_diagnostic_337_);
v___x_352_ = lean_st_ref_put(v_stickyDiagsRef_341_, v___x_351_);
v___x_353_ = 0;
if (v_isShared_346_ == 0)
{
v___x_355_ = v___x_345_;
goto v_reusejp_354_;
}
else
{
lean_object* v_reuseFailAlloc_358_; 
v_reuseFailAlloc_358_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_358_, 0, v_stickyDiagsRef_341_);
lean_ctor_set(v_reuseFailAlloc_358_, 1, v_diags_342_);
lean_ctor_set(v_reuseFailAlloc_358_, 2, v_publishedDiagsAmount_343_);
v___x_355_ = v_reuseFailAlloc_358_;
goto v_reusejp_354_;
}
v_reusejp_354_:
{
lean_object* v___x_356_; lean_object* v___x_357_; 
lean_ctor_set_uint8(v___x_355_, sizeof(void*)*3, v___x_353_);
v___x_356_ = lean_box(0);
v___x_357_ = lean_st_ref_swap(v___y_338_, v___x_355_);
lean_dec(v___x_357_);
return v___x_356_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_EditableDocumentCore_appendStickyDiagnostic___lam__0___boxed(lean_object* v_diagnostic_360_, lean_object* v___y_361_, lean_object* v___y_362_){
_start:
{
lean_object* v_res_363_; 
v_res_363_ = l_Lean_Server_FileWorker_EditableDocumentCore_appendStickyDiagnostic___lam__0(v_diagnostic_360_, v___y_361_);
lean_dec(v___y_361_);
return v_res_363_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_EditableDocumentCore_appendStickyDiagnostic(lean_object* v_doc_364_, lean_object* v_diagnostic_365_){
_start:
{
lean_object* v_diagnosticsMutex_367_; lean_object* v___f_368_; lean_object* v___x_369_; 
v_diagnosticsMutex_367_ = lean_ctor_get(v_doc_364_, 3);
lean_inc_ref(v_diagnosticsMutex_367_);
lean_dec_ref(v_doc_364_);
v___f_368_ = lean_alloc_closure((void*)(l_Lean_Server_FileWorker_EditableDocumentCore_appendStickyDiagnostic___lam__0___boxed), 3, 1);
lean_closure_set(v___f_368_, 0, v_diagnostic_365_);
v___x_369_ = l_Std_Mutex_atomically___at___00Lean_Server_FileWorker_EditableDocumentCore_appendDiagnostics_spec__1___redArg(v_diagnosticsMutex_367_, v___f_368_);
return v___x_369_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_EditableDocumentCore_appendStickyDiagnostic___boxed(lean_object* v_doc_370_, lean_object* v_diagnostic_371_, lean_object* v_a_372_){
_start:
{
lean_object* v_res_373_; 
v_res_373_ = l_Lean_Server_FileWorker_EditableDocumentCore_appendStickyDiagnostic(v_doc_370_, v_diagnostic_371_);
return v_res_373_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_EditableDocumentCore_collectCurrentDiagnostics___lam__0(lean_object* v___y_374_){
_start:
{
lean_object* v___x_376_; lean_object* v_stickyDiagsRef_377_; lean_object* v_diags_378_; lean_object* v___x_379_; lean_object* v___x_380_; 
v___x_376_ = lean_st_ref_get(v___y_374_);
v_stickyDiagsRef_377_ = lean_ctor_get(v___x_376_, 0);
lean_inc(v_stickyDiagsRef_377_);
v_diags_378_ = lean_ctor_get(v___x_376_, 1);
lean_inc_ref(v_diags_378_);
lean_dec(v___x_376_);
v___x_379_ = lean_st_ref_get(v_stickyDiagsRef_377_);
lean_dec(v_stickyDiagsRef_377_);
v___x_380_ = l_Lean_PersistentArray_append___redArg(v___x_379_, v_diags_378_);
lean_dec_ref(v_diags_378_);
return v___x_380_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_EditableDocumentCore_collectCurrentDiagnostics___lam__0___boxed(lean_object* v___y_381_, lean_object* v___y_382_){
_start:
{
lean_object* v_res_383_; 
v_res_383_ = l_Lean_Server_FileWorker_EditableDocumentCore_collectCurrentDiagnostics___lam__0(v___y_381_);
lean_dec(v___y_381_);
return v_res_383_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_EditableDocumentCore_collectCurrentDiagnostics(lean_object* v_doc_385_){
_start:
{
lean_object* v_diagnosticsMutex_387_; lean_object* v___f_388_; lean_object* v___x_389_; 
v_diagnosticsMutex_387_ = lean_ctor_get(v_doc_385_, 3);
lean_inc_ref(v_diagnosticsMutex_387_);
lean_dec_ref(v_doc_385_);
v___f_388_ = ((lean_object*)(l_Lean_Server_FileWorker_EditableDocumentCore_collectCurrentDiagnostics___closed__0));
v___x_389_ = l_Std_Mutex_atomically___at___00Lean_Server_FileWorker_EditableDocumentCore_appendDiagnostics_spec__1___redArg(v_diagnosticsMutex_387_, v___f_388_);
return v___x_389_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_EditableDocumentCore_collectCurrentDiagnostics___boxed(lean_object* v_doc_390_, lean_object* v_a_391_){
_start:
{
lean_object* v_res_392_; 
v_res_392_ = l_Lean_Server_FileWorker_EditableDocumentCore_collectCurrentDiagnostics(v_doc_390_);
return v_res_392_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_EditableDocumentCore_update___lam__0(lean_object* v___y_393_){
_start:
{
lean_object* v___x_395_; lean_object* v_stickyDiagsRef_396_; 
v___x_395_ = lean_st_ref_get(v___y_393_);
v_stickyDiagsRef_396_ = lean_ctor_get(v___x_395_, 0);
lean_inc(v_stickyDiagsRef_396_);
lean_dec(v___x_395_);
return v_stickyDiagsRef_396_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_EditableDocumentCore_update___lam__0___boxed(lean_object* v___y_397_, lean_object* v___y_398_){
_start:
{
lean_object* v_res_399_; 
v_res_399_ = l_Lean_Server_FileWorker_EditableDocumentCore_update___lam__0(v___y_397_);
lean_dec(v___y_397_);
return v_res_399_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_EditableDocumentCore_update(lean_object* v_doc_401_, lean_object* v_newMeta_402_, lean_object* v_newInitSnap_403_){
_start:
{
lean_object* v_diagnosticsMutex_405_; lean_object* v___x_407_; uint8_t v_isShared_408_; uint8_t v_isSharedCheck_420_; 
v_diagnosticsMutex_405_ = lean_ctor_get(v_doc_401_, 3);
v_isSharedCheck_420_ = !lean_is_exclusive(v_doc_401_);
if (v_isSharedCheck_420_ == 0)
{
lean_object* v_unused_421_; lean_object* v_unused_422_; lean_object* v_unused_423_; 
v_unused_421_ = lean_ctor_get(v_doc_401_, 2);
lean_dec(v_unused_421_);
v_unused_422_ = lean_ctor_get(v_doc_401_, 1);
lean_dec(v_unused_422_);
v_unused_423_ = lean_ctor_get(v_doc_401_, 0);
lean_dec(v_unused_423_);
v___x_407_ = v_doc_401_;
v_isShared_408_ = v_isSharedCheck_420_;
goto v_resetjp_406_;
}
else
{
lean_inc(v_diagnosticsMutex_405_);
lean_dec(v_doc_401_);
v___x_407_ = lean_box(0);
v_isShared_408_ = v_isSharedCheck_420_;
goto v_resetjp_406_;
}
v_resetjp_406_:
{
lean_object* v___f_409_; lean_object* v___x_410_; lean_object* v___x_411_; lean_object* v___x_412_; uint8_t v___x_413_; lean_object* v___x_414_; lean_object* v___x_415_; lean_object* v___x_416_; lean_object* v___x_418_; 
v___f_409_ = ((lean_object*)(l_Lean_Server_FileWorker_EditableDocumentCore_update___closed__0));
v___x_410_ = l_Std_Mutex_atomically___at___00Lean_Server_FileWorker_EditableDocumentCore_appendDiagnostics_spec__1___redArg(v_diagnosticsMutex_405_, v___f_409_);
v___x_411_ = lean_unsigned_to_nat(0u);
v___x_412_ = lean_obj_once(&l_Lean_Server_FileWorker_EditableDocumentCore_appendStickyDiagnostic___lam__0___closed__1, &l_Lean_Server_FileWorker_EditableDocumentCore_appendStickyDiagnostic___lam__0___closed__1_once, _init_l_Lean_Server_FileWorker_EditableDocumentCore_appendStickyDiagnostic___lam__0___closed__1);
v___x_413_ = 0;
v___x_414_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_414_, 0, v___x_410_);
lean_ctor_set(v___x_414_, 1, v___x_412_);
lean_ctor_set(v___x_414_, 2, v___x_411_);
lean_ctor_set_uint8(v___x_414_, sizeof(void*)*3, v___x_413_);
v___x_415_ = l_Std_Mutex_new___redArg(v___x_414_);
lean_inc_ref(v_newInitSnap_403_);
v___x_416_ = l___private_Lean_Server_FileWorker_Utils_0__Lean_Server_FileWorker_mkCmdSnaps(v_newInitSnap_403_);
if (v_isShared_408_ == 0)
{
lean_ctor_set(v___x_407_, 3, v___x_415_);
lean_ctor_set(v___x_407_, 2, v___x_416_);
lean_ctor_set(v___x_407_, 1, v_newInitSnap_403_);
lean_ctor_set(v___x_407_, 0, v_newMeta_402_);
v___x_418_ = v___x_407_;
goto v_reusejp_417_;
}
else
{
lean_object* v_reuseFailAlloc_419_; 
v_reuseFailAlloc_419_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_419_, 0, v_newMeta_402_);
lean_ctor_set(v_reuseFailAlloc_419_, 1, v_newInitSnap_403_);
lean_ctor_set(v_reuseFailAlloc_419_, 2, v___x_416_);
lean_ctor_set(v_reuseFailAlloc_419_, 3, v___x_415_);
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
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_EditableDocumentCore_update___boxed(lean_object* v_doc_424_, lean_object* v_newMeta_425_, lean_object* v_newInitSnap_426_, lean_object* v_a_427_){
_start:
{
lean_object* v_res_428_; 
v_res_428_ = l_Lean_Server_FileWorker_EditableDocumentCore_update(v_doc_424_, v_newMeta_425_, v_newInitSnap_426_);
return v_res_428_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_publishDiagnostics_spec__0_spec__1(lean_object* v_as_429_, size_t v_i_430_, size_t v_stop_431_, lean_object* v_b_432_){
_start:
{
uint8_t v___x_433_; 
v___x_433_ = lean_usize_dec_eq(v_i_430_, v_stop_431_);
if (v___x_433_ == 0)
{
lean_object* v___x_434_; lean_object* v___x_435_; lean_object* v___x_436_; size_t v___x_437_; size_t v___x_438_; 
v___x_434_ = lean_array_uget_borrowed(v_as_429_, v_i_430_);
lean_inc(v___x_434_);
v___x_435_ = l_Lean_Widget_InteractiveDiagnostic_toDiagnostic(v___x_434_);
v___x_436_ = lean_array_push(v_b_432_, v___x_435_);
v___x_437_ = ((size_t)1ULL);
v___x_438_ = lean_usize_add(v_i_430_, v___x_437_);
v_i_430_ = v___x_438_;
v_b_432_ = v___x_436_;
goto _start;
}
else
{
return v_b_432_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_publishDiagnostics_spec__0_spec__1___boxed(lean_object* v_as_440_, lean_object* v_i_441_, lean_object* v_stop_442_, lean_object* v_b_443_){
_start:
{
size_t v_i_boxed_444_; size_t v_stop_boxed_445_; lean_object* v_res_446_; 
v_i_boxed_444_ = lean_unbox_usize(v_i_441_);
lean_dec(v_i_441_);
v_stop_boxed_445_ = lean_unbox_usize(v_stop_442_);
lean_dec(v_stop_442_);
v_res_446_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_publishDiagnostics_spec__0_spec__1(v_as_440_, v_i_boxed_444_, v_stop_boxed_445_, v_b_443_);
lean_dec_ref(v_as_440_);
return v_res_446_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_publishDiagnostics_spec__0_spec__2(lean_object* v_x_447_, lean_object* v_x_448_){
_start:
{
if (lean_ptr_tag(v_x_447_) == 0)
{
lean_object* v_cs_449_; lean_object* v___x_450_; lean_object* v___x_451_; uint8_t v___x_452_; 
v_cs_449_ = lean_ctor_get(v_x_447_, 0);
v___x_450_ = lean_unsigned_to_nat(0u);
v___x_451_ = lean_array_get_size(v_cs_449_);
v___x_452_ = lean_nat_dec_lt(v___x_450_, v___x_451_);
if (v___x_452_ == 0)
{
return v_x_448_;
}
else
{
size_t v___x_453_; size_t v___x_454_; lean_object* v___x_455_; 
v___x_453_ = ((size_t)0ULL);
v___x_454_ = lean_usize_of_nat(v___x_451_);
v___x_455_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_publishDiagnostics_spec__0_spec__0_spec__1(v_cs_449_, v___x_453_, v___x_454_, v_x_448_);
return v___x_455_;
}
}
else
{
lean_object* v_vs_456_; lean_object* v___x_457_; lean_object* v___x_458_; uint8_t v___x_459_; 
v_vs_456_ = lean_ctor_get(v_x_447_, 0);
v___x_457_ = lean_unsigned_to_nat(0u);
v___x_458_ = lean_array_get_size(v_vs_456_);
v___x_459_ = lean_nat_dec_lt(v___x_457_, v___x_458_);
if (v___x_459_ == 0)
{
return v_x_448_;
}
else
{
size_t v___x_460_; size_t v___x_461_; lean_object* v___x_462_; 
v___x_460_ = ((size_t)0ULL);
v___x_461_ = lean_usize_of_nat(v___x_458_);
v___x_462_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_publishDiagnostics_spec__0_spec__1(v_vs_456_, v___x_460_, v___x_461_, v_x_448_);
return v___x_462_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_publishDiagnostics_spec__0_spec__0_spec__1(lean_object* v_as_463_, size_t v_i_464_, size_t v_stop_465_, lean_object* v_b_466_){
_start:
{
uint8_t v___x_467_; 
v___x_467_ = lean_usize_dec_eq(v_i_464_, v_stop_465_);
if (v___x_467_ == 0)
{
lean_object* v___x_468_; lean_object* v___x_469_; size_t v___x_470_; size_t v___x_471_; 
v___x_468_ = lean_array_uget_borrowed(v_as_463_, v_i_464_);
v___x_469_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_publishDiagnostics_spec__0_spec__2(v___x_468_, v_b_466_);
v___x_470_ = ((size_t)1ULL);
v___x_471_ = lean_usize_add(v_i_464_, v___x_470_);
v_i_464_ = v___x_471_;
v_b_466_ = v___x_469_;
goto _start;
}
else
{
return v_b_466_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_publishDiagnostics_spec__0_spec__0_spec__1___boxed(lean_object* v_as_473_, lean_object* v_i_474_, lean_object* v_stop_475_, lean_object* v_b_476_){
_start:
{
size_t v_i_boxed_477_; size_t v_stop_boxed_478_; lean_object* v_res_479_; 
v_i_boxed_477_ = lean_unbox_usize(v_i_474_);
lean_dec(v_i_474_);
v_stop_boxed_478_ = lean_unbox_usize(v_stop_475_);
lean_dec(v_stop_475_);
v_res_479_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_publishDiagnostics_spec__0_spec__0_spec__1(v_as_473_, v_i_boxed_477_, v_stop_boxed_478_, v_b_476_);
lean_dec_ref(v_as_473_);
return v_res_479_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_publishDiagnostics_spec__0_spec__2___boxed(lean_object* v_x_480_, lean_object* v_x_481_){
_start:
{
lean_object* v_res_482_; 
v_res_482_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_publishDiagnostics_spec__0_spec__2(v_x_480_, v_x_481_);
lean_dec_ref(v_x_480_);
return v_res_482_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_publishDiagnostics_spec__0_spec__0(lean_object* v_x_483_, size_t v_x_484_, size_t v_x_485_, lean_object* v_x_486_){
_start:
{
if (lean_ptr_tag(v_x_483_) == 0)
{
lean_object* v_cs_487_; lean_object* v___x_488_; size_t v___x_489_; lean_object* v_j_490_; lean_object* v___x_491_; size_t v___x_492_; size_t v___x_493_; size_t v___x_494_; size_t v___x_495_; size_t v___x_496_; size_t v___x_497_; lean_object* v___x_498_; lean_object* v___x_499_; lean_object* v___x_500_; lean_object* v___x_501_; uint8_t v___x_502_; 
v_cs_487_ = lean_ctor_get(v_x_483_, 0);
v___x_488_ = lean_obj_once(&l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_appendStickyDiagnostic_spec__0_spec__0___closed__0, &l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_appendStickyDiagnostic_spec__0_spec__0___closed__0_once, _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_appendStickyDiagnostic_spec__0_spec__0___closed__0);
v___x_489_ = lean_usize_shift_right(v_x_484_, v_x_485_);
v_j_490_ = lean_usize_to_nat(v___x_489_);
v___x_491_ = lean_array_get_borrowed(v___x_488_, v_cs_487_, v_j_490_);
v___x_492_ = ((size_t)1ULL);
v___x_493_ = lean_usize_shift_left(v___x_492_, v_x_485_);
v___x_494_ = lean_usize_sub(v___x_493_, v___x_492_);
v___x_495_ = lean_usize_land(v_x_484_, v___x_494_);
v___x_496_ = ((size_t)5ULL);
v___x_497_ = lean_usize_sub(v_x_485_, v___x_496_);
v___x_498_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_publishDiagnostics_spec__0_spec__0(v___x_491_, v___x_495_, v___x_497_, v_x_486_);
v___x_499_ = lean_unsigned_to_nat(1u);
v___x_500_ = lean_nat_add(v_j_490_, v___x_499_);
lean_dec(v_j_490_);
v___x_501_ = lean_array_get_size(v_cs_487_);
v___x_502_ = lean_nat_dec_lt(v___x_500_, v___x_501_);
if (v___x_502_ == 0)
{
lean_dec(v___x_500_);
return v___x_498_;
}
else
{
size_t v___x_503_; size_t v___x_504_; lean_object* v___x_505_; 
v___x_503_ = lean_usize_of_nat(v___x_500_);
lean_dec(v___x_500_);
v___x_504_ = lean_usize_of_nat(v___x_501_);
v___x_505_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_publishDiagnostics_spec__0_spec__0_spec__1(v_cs_487_, v___x_503_, v___x_504_, v___x_498_);
return v___x_505_;
}
}
else
{
lean_object* v_vs_506_; lean_object* v___x_507_; lean_object* v___x_508_; uint8_t v___x_509_; 
v_vs_506_ = lean_ctor_get(v_x_483_, 0);
v___x_507_ = lean_usize_to_nat(v_x_484_);
v___x_508_ = lean_array_get_size(v_vs_506_);
v___x_509_ = lean_nat_dec_lt(v___x_507_, v___x_508_);
if (v___x_509_ == 0)
{
lean_dec(v___x_507_);
return v_x_486_;
}
else
{
size_t v___x_510_; size_t v___x_511_; lean_object* v___x_512_; 
v___x_510_ = lean_usize_of_nat(v___x_507_);
lean_dec(v___x_507_);
v___x_511_ = lean_usize_of_nat(v___x_508_);
v___x_512_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_publishDiagnostics_spec__0_spec__1(v_vs_506_, v___x_510_, v___x_511_, v_x_486_);
return v___x_512_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_publishDiagnostics_spec__0_spec__0___boxed(lean_object* v_x_513_, lean_object* v_x_514_, lean_object* v_x_515_, lean_object* v_x_516_){
_start:
{
size_t v_x_1735__boxed_517_; size_t v_x_1736__boxed_518_; lean_object* v_res_519_; 
v_x_1735__boxed_517_ = lean_unbox_usize(v_x_514_);
lean_dec(v_x_514_);
v_x_1736__boxed_518_ = lean_unbox_usize(v_x_515_);
lean_dec(v_x_515_);
v_res_519_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_publishDiagnostics_spec__0_spec__0(v_x_513_, v_x_1735__boxed_517_, v_x_1736__boxed_518_, v_x_516_);
lean_dec_ref(v_x_513_);
return v_res_519_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_publishDiagnostics_spec__1(lean_object* v_t_520_, lean_object* v_init_521_, lean_object* v_start_522_){
_start:
{
lean_object* v___x_523_; uint8_t v___x_524_; 
v___x_523_ = lean_unsigned_to_nat(0u);
v___x_524_ = lean_nat_dec_eq(v_start_522_, v___x_523_);
if (v___x_524_ == 0)
{
lean_object* v_root_525_; lean_object* v_tail_526_; size_t v_shift_527_; lean_object* v_tailOff_528_; uint8_t v___x_529_; 
v_root_525_ = lean_ctor_get(v_t_520_, 0);
v_tail_526_ = lean_ctor_get(v_t_520_, 1);
v_shift_527_ = lean_ctor_get_usize(v_t_520_, 4);
v_tailOff_528_ = lean_ctor_get(v_t_520_, 3);
v___x_529_ = lean_nat_dec_le(v_tailOff_528_, v_start_522_);
if (v___x_529_ == 0)
{
size_t v___x_530_; lean_object* v___x_531_; lean_object* v___x_532_; uint8_t v___x_533_; 
v___x_530_ = lean_usize_of_nat(v_start_522_);
v___x_531_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_publishDiagnostics_spec__0_spec__0(v_root_525_, v___x_530_, v_shift_527_, v_init_521_);
v___x_532_ = lean_array_get_size(v_tail_526_);
v___x_533_ = lean_nat_dec_lt(v___x_523_, v___x_532_);
if (v___x_533_ == 0)
{
return v___x_531_;
}
else
{
size_t v___x_534_; size_t v___x_535_; lean_object* v___x_536_; 
v___x_534_ = ((size_t)0ULL);
v___x_535_ = lean_usize_of_nat(v___x_532_);
v___x_536_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_publishDiagnostics_spec__0_spec__1(v_tail_526_, v___x_534_, v___x_535_, v___x_531_);
return v___x_536_;
}
}
else
{
lean_object* v___x_537_; lean_object* v___x_538_; uint8_t v___x_539_; 
v___x_537_ = lean_nat_sub(v_start_522_, v_tailOff_528_);
v___x_538_ = lean_array_get_size(v_tail_526_);
v___x_539_ = lean_nat_dec_lt(v___x_537_, v___x_538_);
if (v___x_539_ == 0)
{
lean_dec(v___x_537_);
return v_init_521_;
}
else
{
size_t v___x_540_; size_t v___x_541_; lean_object* v___x_542_; 
v___x_540_ = lean_usize_of_nat(v___x_537_);
lean_dec(v___x_537_);
v___x_541_ = lean_usize_of_nat(v___x_538_);
v___x_542_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_publishDiagnostics_spec__0_spec__1(v_tail_526_, v___x_540_, v___x_541_, v_init_521_);
return v___x_542_;
}
}
}
else
{
lean_object* v_root_543_; lean_object* v_tail_544_; lean_object* v___x_545_; lean_object* v___x_546_; uint8_t v___x_547_; 
v_root_543_ = lean_ctor_get(v_t_520_, 0);
v_tail_544_ = lean_ctor_get(v_t_520_, 1);
v___x_545_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_publishDiagnostics_spec__0_spec__2(v_root_543_, v_init_521_);
v___x_546_ = lean_array_get_size(v_tail_544_);
v___x_547_ = lean_nat_dec_lt(v___x_523_, v___x_546_);
if (v___x_547_ == 0)
{
return v___x_545_;
}
else
{
size_t v___x_548_; size_t v___x_549_; lean_object* v___x_550_; 
v___x_548_ = ((size_t)0ULL);
v___x_549_ = lean_usize_of_nat(v___x_546_);
v___x_550_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_publishDiagnostics_spec__0_spec__1(v_tail_544_, v___x_548_, v___x_549_, v___x_545_);
return v___x_550_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_publishDiagnostics_spec__1___boxed(lean_object* v_t_551_, lean_object* v_init_552_, lean_object* v_start_553_){
_start:
{
lean_object* v_res_554_; 
v_res_554_ = l_Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_publishDiagnostics_spec__1(v_t_551_, v_init_552_, v_start_553_);
lean_dec(v_start_553_);
lean_dec_ref(v_t_551_);
return v_res_554_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_publishDiagnostics_spec__0(lean_object* v_t_555_, lean_object* v_init_556_, lean_object* v_start_557_){
_start:
{
lean_object* v___x_558_; uint8_t v___x_559_; 
v___x_558_ = lean_unsigned_to_nat(0u);
v___x_559_ = lean_nat_dec_eq(v_start_557_, v___x_558_);
if (v___x_559_ == 0)
{
lean_object* v_root_560_; lean_object* v_tail_561_; size_t v_shift_562_; lean_object* v_tailOff_563_; uint8_t v___x_564_; 
v_root_560_ = lean_ctor_get(v_t_555_, 0);
v_tail_561_ = lean_ctor_get(v_t_555_, 1);
v_shift_562_ = lean_ctor_get_usize(v_t_555_, 4);
v_tailOff_563_ = lean_ctor_get(v_t_555_, 3);
v___x_564_ = lean_nat_dec_le(v_tailOff_563_, v_start_557_);
if (v___x_564_ == 0)
{
size_t v___x_565_; lean_object* v___x_566_; lean_object* v___x_567_; uint8_t v___x_568_; 
v___x_565_ = lean_usize_of_nat(v_start_557_);
v___x_566_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_publishDiagnostics_spec__0_spec__0(v_root_560_, v___x_565_, v_shift_562_, v_init_556_);
v___x_567_ = lean_array_get_size(v_tail_561_);
v___x_568_ = lean_nat_dec_lt(v___x_558_, v___x_567_);
if (v___x_568_ == 0)
{
return v___x_566_;
}
else
{
size_t v___x_569_; size_t v___x_570_; lean_object* v___x_571_; 
v___x_569_ = ((size_t)0ULL);
v___x_570_ = lean_usize_of_nat(v___x_567_);
v___x_571_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_publishDiagnostics_spec__0_spec__1(v_tail_561_, v___x_569_, v___x_570_, v___x_566_);
return v___x_571_;
}
}
else
{
lean_object* v___x_572_; lean_object* v___x_573_; uint8_t v___x_574_; 
v___x_572_ = lean_nat_sub(v_start_557_, v_tailOff_563_);
v___x_573_ = lean_array_get_size(v_tail_561_);
v___x_574_ = lean_nat_dec_lt(v___x_572_, v___x_573_);
if (v___x_574_ == 0)
{
lean_dec(v___x_572_);
return v_init_556_;
}
else
{
size_t v___x_575_; size_t v___x_576_; lean_object* v___x_577_; 
v___x_575_ = lean_usize_of_nat(v___x_572_);
lean_dec(v___x_572_);
v___x_576_ = lean_usize_of_nat(v___x_573_);
v___x_577_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_publishDiagnostics_spec__0_spec__1(v_tail_561_, v___x_575_, v___x_576_, v_init_556_);
return v___x_577_;
}
}
}
else
{
lean_object* v_root_578_; lean_object* v_tail_579_; lean_object* v___x_580_; lean_object* v___x_581_; uint8_t v___x_582_; 
v_root_578_ = lean_ctor_get(v_t_555_, 0);
v_tail_579_ = lean_ctor_get(v_t_555_, 1);
v___x_580_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_publishDiagnostics_spec__0_spec__2(v_root_578_, v_init_556_);
v___x_581_ = lean_array_get_size(v_tail_579_);
v___x_582_ = lean_nat_dec_lt(v___x_558_, v___x_581_);
if (v___x_582_ == 0)
{
return v___x_580_;
}
else
{
size_t v___x_583_; size_t v___x_584_; lean_object* v___x_585_; 
v___x_583_ = ((size_t)0ULL);
v___x_584_ = lean_usize_of_nat(v___x_581_);
v___x_585_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_publishDiagnostics_spec__0_spec__1(v_tail_579_, v___x_583_, v___x_584_, v___x_580_);
return v___x_585_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_publishDiagnostics_spec__0___boxed(lean_object* v_t_586_, lean_object* v_init_587_, lean_object* v_start_588_){
_start:
{
lean_object* v_res_589_; 
v_res_589_ = l_Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_publishDiagnostics_spec__0(v_t_586_, v_init_587_, v_start_588_);
lean_dec(v_start_588_);
lean_dec_ref(v_t_586_);
return v_res_589_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_EditableDocumentCore_publishDiagnostics___lam__0(lean_object* v_meta_592_, lean_object* v_writeDiagnostics_593_, uint8_t v_incrementalDiagnosticSupport_594_, lean_object* v___y_595_){
_start:
{
lean_object* v___y_598_; lean_object* v___y_599_; lean_object* v_fst_603_; uint8_t v_snd_604_; lean_object* v___x_608_; uint8_t v___y_610_; 
v___x_608_ = lean_st_ref_get(v___y_595_);
if (v_incrementalDiagnosticSupport_594_ == 0)
{
v___y_610_ = v_incrementalDiagnosticSupport_594_;
goto v___jp_609_;
}
else
{
uint8_t v_isIncremental_631_; 
v_isIncremental_631_ = lean_ctor_get_uint8(v___x_608_, sizeof(void*)*3);
v___y_610_ = v_isIncremental_631_;
goto v___jp_609_;
}
v___jp_597_:
{
lean_object* v___x_600_; lean_object* v___x_601_; 
v___x_600_ = l_Lean_Server_mkPublishDiagnosticsNotification(v_meta_592_, v___y_598_, v___y_599_);
v___x_601_ = lean_apply_2(v_writeDiagnostics_593_, v___x_600_, lean_box(0));
return v___x_601_;
}
v___jp_602_:
{
if (v_incrementalDiagnosticSupport_594_ == 0)
{
lean_object* v___x_605_; 
v___x_605_ = lean_box(0);
v___y_598_ = v_fst_603_;
v___y_599_ = v___x_605_;
goto v___jp_597_;
}
else
{
lean_object* v___x_606_; lean_object* v___x_607_; 
v___x_606_ = lean_box(v_snd_604_);
v___x_607_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_607_, 0, v___x_606_);
v___y_598_ = v_fst_603_;
v___y_599_ = v___x_607_;
goto v___jp_597_;
}
}
v___jp_609_:
{
lean_object* v_stickyDiagsRef_611_; lean_object* v_diags_612_; lean_object* v_publishedDiagsAmount_613_; lean_object* v___x_615_; uint8_t v_isShared_616_; uint8_t v_isSharedCheck_630_; 
v_stickyDiagsRef_611_ = lean_ctor_get(v___x_608_, 0);
v_diags_612_ = lean_ctor_get(v___x_608_, 1);
v_publishedDiagsAmount_613_ = lean_ctor_get(v___x_608_, 2);
v_isSharedCheck_630_ = !lean_is_exclusive(v___x_608_);
if (v_isSharedCheck_630_ == 0)
{
v___x_615_ = v___x_608_;
v_isShared_616_ = v_isSharedCheck_630_;
goto v_resetjp_614_;
}
else
{
lean_inc(v_publishedDiagsAmount_613_);
lean_inc(v_diags_612_);
lean_inc(v_stickyDiagsRef_611_);
lean_dec(v___x_608_);
v___x_615_ = lean_box(0);
v_isShared_616_ = v_isSharedCheck_630_;
goto v_resetjp_614_;
}
v_resetjp_614_:
{
lean_object* v___x_617_; lean_object* v_size_618_; uint8_t v___x_619_; lean_object* v___x_621_; 
v___x_617_ = lean_st_ref_get(v_stickyDiagsRef_611_);
v_size_618_ = lean_ctor_get(v_diags_612_, 2);
v___x_619_ = 1;
lean_inc(v_size_618_);
lean_inc_ref(v_diags_612_);
if (v_isShared_616_ == 0)
{
lean_ctor_set(v___x_615_, 2, v_size_618_);
v___x_621_ = v___x_615_;
goto v_reusejp_620_;
}
else
{
lean_object* v_reuseFailAlloc_629_; 
v_reuseFailAlloc_629_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_629_, 0, v_stickyDiagsRef_611_);
lean_ctor_set(v_reuseFailAlloc_629_, 1, v_diags_612_);
lean_ctor_set(v_reuseFailAlloc_629_, 2, v_size_618_);
v___x_621_ = v_reuseFailAlloc_629_;
goto v_reusejp_620_;
}
v_reusejp_620_:
{
lean_object* v___x_622_; 
lean_ctor_set_uint8(v___x_621_, sizeof(void*)*3, v___x_619_);
v___x_622_ = lean_st_ref_swap(v___y_595_, v___x_621_);
lean_dec(v___x_622_);
if (v___y_610_ == 0)
{
lean_object* v___x_623_; lean_object* v___x_624_; lean_object* v___x_625_; lean_object* v___x_626_; 
lean_dec(v_publishedDiagsAmount_613_);
v___x_623_ = lean_unsigned_to_nat(0u);
v___x_624_ = ((lean_object*)(l_Lean_Server_FileWorker_EditableDocumentCore_publishDiagnostics___lam__0___closed__0));
v___x_625_ = l_Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_publishDiagnostics_spec__0(v___x_617_, v___x_624_, v___x_623_);
lean_dec(v___x_617_);
v___x_626_ = l_Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_publishDiagnostics_spec__0(v_diags_612_, v___x_625_, v___x_623_);
lean_dec_ref(v_diags_612_);
v_fst_603_ = v___x_626_;
v_snd_604_ = v___y_610_;
goto v___jp_602_;
}
else
{
lean_object* v___x_627_; lean_object* v___x_628_; 
lean_dec(v___x_617_);
v___x_627_ = ((lean_object*)(l_Lean_Server_FileWorker_EditableDocumentCore_publishDiagnostics___lam__0___closed__0));
v___x_628_ = l_Lean_PersistentArray_foldlM___at___00Lean_Server_FileWorker_EditableDocumentCore_publishDiagnostics_spec__1(v_diags_612_, v___x_627_, v_publishedDiagsAmount_613_);
lean_dec(v_publishedDiagsAmount_613_);
lean_dec_ref(v_diags_612_);
v_fst_603_ = v___x_628_;
v_snd_604_ = v___x_619_;
goto v___jp_602_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_EditableDocumentCore_publishDiagnostics___lam__0___boxed(lean_object* v_meta_632_, lean_object* v_writeDiagnostics_633_, lean_object* v_incrementalDiagnosticSupport_634_, lean_object* v___y_635_, lean_object* v___y_636_){
_start:
{
uint8_t v_incrementalDiagnosticSupport_boxed_637_; lean_object* v_res_638_; 
v_incrementalDiagnosticSupport_boxed_637_ = lean_unbox(v_incrementalDiagnosticSupport_634_);
v_res_638_ = l_Lean_Server_FileWorker_EditableDocumentCore_publishDiagnostics___lam__0(v_meta_632_, v_writeDiagnostics_633_, v_incrementalDiagnosticSupport_boxed_637_, v___y_635_);
lean_dec(v___y_635_);
return v_res_638_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_EditableDocumentCore_publishDiagnostics(lean_object* v_doc_639_, uint8_t v_incrementalDiagnosticSupport_640_, lean_object* v_writeDiagnostics_641_){
_start:
{
lean_object* v_meta_643_; lean_object* v_diagnosticsMutex_644_; lean_object* v___x_645_; lean_object* v___f_646_; lean_object* v___x_647_; 
v_meta_643_ = lean_ctor_get(v_doc_639_, 0);
lean_inc_ref(v_meta_643_);
v_diagnosticsMutex_644_ = lean_ctor_get(v_doc_639_, 3);
lean_inc_ref(v_diagnosticsMutex_644_);
lean_dec_ref(v_doc_639_);
v___x_645_ = lean_box(v_incrementalDiagnosticSupport_640_);
v___f_646_ = lean_alloc_closure((void*)(l_Lean_Server_FileWorker_EditableDocumentCore_publishDiagnostics___lam__0___boxed), 5, 3);
lean_closure_set(v___f_646_, 0, v_meta_643_);
lean_closure_set(v___f_646_, 1, v_writeDiagnostics_641_);
lean_closure_set(v___f_646_, 2, v___x_645_);
v___x_647_ = l_Std_Mutex_atomically___at___00Lean_Server_FileWorker_EditableDocumentCore_appendDiagnostics_spec__1___redArg(v_diagnosticsMutex_644_, v___f_646_);
return v___x_647_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_EditableDocumentCore_publishDiagnostics___boxed(lean_object* v_doc_648_, lean_object* v_incrementalDiagnosticSupport_649_, lean_object* v_writeDiagnostics_650_, lean_object* v_a_651_){
_start:
{
uint8_t v_incrementalDiagnosticSupport_boxed_652_; lean_object* v_res_653_; 
v_incrementalDiagnosticSupport_boxed_652_ = lean_unbox(v_incrementalDiagnosticSupport_649_);
v_res_653_ = l_Lean_Server_FileWorker_EditableDocumentCore_publishDiagnostics(v_doc_648_, v_incrementalDiagnosticSupport_boxed_652_, v_writeDiagnostics_650_);
return v_res_653_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_EditableDocument_versionedIdentifier(lean_object* v_ed_654_){
_start:
{
lean_object* v_toEditableDocumentCore_655_; lean_object* v___x_657_; uint8_t v_isShared_658_; uint8_t v_isSharedCheck_666_; 
v_toEditableDocumentCore_655_ = lean_ctor_get(v_ed_654_, 0);
v_isSharedCheck_666_ = !lean_is_exclusive(v_ed_654_);
if (v_isSharedCheck_666_ == 0)
{
lean_object* v_unused_667_; 
v_unused_667_ = lean_ctor_get(v_ed_654_, 1);
lean_dec(v_unused_667_);
v___x_657_ = v_ed_654_;
v_isShared_658_ = v_isSharedCheck_666_;
goto v_resetjp_656_;
}
else
{
lean_inc(v_toEditableDocumentCore_655_);
lean_dec(v_ed_654_);
v___x_657_ = lean_box(0);
v_isShared_658_ = v_isSharedCheck_666_;
goto v_resetjp_656_;
}
v_resetjp_656_:
{
lean_object* v_meta_659_; lean_object* v_uri_660_; lean_object* v_version_661_; lean_object* v___x_662_; lean_object* v___x_664_; 
v_meta_659_ = lean_ctor_get(v_toEditableDocumentCore_655_, 0);
lean_inc_ref(v_meta_659_);
lean_dec_ref(v_toEditableDocumentCore_655_);
v_uri_660_ = lean_ctor_get(v_meta_659_, 0);
lean_inc_ref(v_uri_660_);
v_version_661_ = lean_ctor_get(v_meta_659_, 2);
lean_inc(v_version_661_);
lean_dec_ref(v_meta_659_);
v___x_662_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_662_, 0, v_version_661_);
if (v_isShared_658_ == 0)
{
lean_ctor_set(v___x_657_, 1, v___x_662_);
lean_ctor_set(v___x_657_, 0, v_uri_660_);
v___x_664_ = v___x_657_;
goto v_reusejp_663_;
}
else
{
lean_object* v_reuseFailAlloc_665_; 
v_reuseFailAlloc_665_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_665_, 0, v_uri_660_);
lean_ctor_set(v_reuseFailAlloc_665_, 1, v___x_662_);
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
static lean_object* _init_l_Lean_Server_FileWorker_RpcSession_keepAliveTimeMs(void){
_start:
{
lean_object* v___x_668_; 
v___x_668_ = lean_unsigned_to_nat(30000u);
return v___x_668_;
}
}
static lean_object* _init_l_Lean_Server_FileWorker_RpcSession_new___closed__0(void){
_start:
{
lean_object* v___x_669_; 
v___x_669_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_669_;
}
}
static lean_object* _init_l_Lean_Server_FileWorker_RpcSession_new___closed__1(void){
_start:
{
lean_object* v___x_670_; lean_object* v___x_671_; 
v___x_670_ = lean_obj_once(&l_Lean_Server_FileWorker_RpcSession_new___closed__0, &l_Lean_Server_FileWorker_RpcSession_new___closed__0_once, _init_l_Lean_Server_FileWorker_RpcSession_new___closed__0);
v___x_671_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_671_, 0, v___x_670_);
return v___x_671_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_FileWorker_RpcSession_new(uint8_t v_wireFormat_672_){
_start:
{
size_t v___x_674_; lean_object* v___x_675_; 
v___x_674_ = ((size_t)8ULL);
v___x_675_ = lean_io_get_random_bytes(v___x_674_);
if (lean_ptr_tag(v___x_675_) == 0)
{
lean_object* v_a_676_; uint64_t v___x_677_; lean_object* v___x_678_; lean_object* v___x_679_; size_t v___x_680_; lean_object* v___x_681_; lean_object* v___x_682_; lean_object* v___x_683_; lean_object* v___x_684_; lean_object* v___x_685_; lean_object* v___x_686_; uint8_t v_tag_687_; 
v_a_676_ = lean_ctor_get(v___x_675_, 0);
lean_inc(v_a_676_);
lean_dec_ref_known(v___x_675_, 1);
v___x_677_ = l_ByteArray_toUInt64LE_x21(v_a_676_);
lean_dec(v_a_676_);
v___x_678_ = lean_io_mono_ms_now();
v___x_679_ = lean_obj_once(&l_Lean_Server_FileWorker_RpcSession_new___closed__1, &l_Lean_Server_FileWorker_RpcSession_new___closed__1_once, _init_l_Lean_Server_FileWorker_RpcSession_new___closed__1);
v___x_680_ = ((size_t)0ULL);
v___x_681_ = lean_alloc_ctor(0, 2, sizeof(size_t)*1 + 1);
lean_ctor_set(v___x_681_, 0, v___x_679_);
lean_ctor_set(v___x_681_, 1, v___x_679_);
lean_ctor_set_usize(v___x_681_, 2, v___x_680_);
lean_ctor_set_uint8(v___x_681_, sizeof(void*)*3, v_wireFormat_672_);
v___x_682_ = lean_unsigned_to_nat(30000u);
v___x_683_ = lean_nat_add(v___x_678_, v___x_682_);
lean_dec(v___x_678_);
v___x_684_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_684_, 0, v___x_681_);
lean_ctor_set(v___x_684_, 1, v___x_683_);
v___x_685_ = lean_box_uint64(v___x_677_);
v___x_686_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_686_, 0, v___x_685_);
lean_ctor_set(v___x_686_, 1, v___x_684_);
v_tag_687_ = 0;
struct lean_results_1 _res = {v___x_686_, v_tag_687_};
return _res;
}
else
{
lean_object* v_a_688_; uint8_t v_tag_689_; 
v_a_688_ = lean_ctor_get(v___x_675_, 0);
lean_inc(v_a_688_);
lean_dec_ref_known(v___x_675_, 1);
v_tag_689_ = 1;
struct lean_results_1 _res = {v_a_688_, v_tag_689_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_RpcSession_new___boxed(lean_object* v_wireFormat_690_, lean_object* v_a_691_){
_start:
{
uint8_t v_wireFormat_boxed_692_; lean_object* v_res_693_; 
v_wireFormat_boxed_692_ = lean_unbox(v_wireFormat_690_);
{
struct lean_results_1 _res = l_Lean_Server_FileWorker_RpcSession_new(v_wireFormat_boxed_692_);
v_res_693_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_693_, 0, _res.v0);
}
return v_res_693_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_RpcSession_keptAlive(lean_object* v_monoMsNow_694_, lean_object* v_s_695_){
_start:
{
lean_object* v_objects_696_; lean_object* v___x_698_; uint8_t v_isShared_699_; uint8_t v_isSharedCheck_705_; 
v_objects_696_ = lean_ctor_get(v_s_695_, 0);
v_isSharedCheck_705_ = !lean_is_exclusive(v_s_695_);
if (v_isSharedCheck_705_ == 0)
{
lean_object* v_unused_706_; 
v_unused_706_ = lean_ctor_get(v_s_695_, 1);
lean_dec(v_unused_706_);
v___x_698_ = v_s_695_;
v_isShared_699_ = v_isSharedCheck_705_;
goto v_resetjp_697_;
}
else
{
lean_inc(v_objects_696_);
lean_dec(v_s_695_);
v___x_698_ = lean_box(0);
v_isShared_699_ = v_isSharedCheck_705_;
goto v_resetjp_697_;
}
v_resetjp_697_:
{
lean_object* v___x_700_; lean_object* v___x_701_; lean_object* v___x_703_; 
v___x_700_ = lean_unsigned_to_nat(30000u);
v___x_701_ = lean_nat_add(v_monoMsNow_694_, v___x_700_);
if (v_isShared_699_ == 0)
{
lean_ctor_set(v___x_698_, 1, v___x_701_);
v___x_703_ = v___x_698_;
goto v_reusejp_702_;
}
else
{
lean_object* v_reuseFailAlloc_704_; 
v_reuseFailAlloc_704_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_704_, 0, v_objects_696_);
lean_ctor_set(v_reuseFailAlloc_704_, 1, v___x_701_);
v___x_703_ = v_reuseFailAlloc_704_;
goto v_reusejp_702_;
}
v_reusejp_702_:
{
return v___x_703_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_RpcSession_keptAlive___boxed(lean_object* v_monoMsNow_707_, lean_object* v_s_708_){
_start:
{
lean_object* v_res_709_; 
v_res_709_ = l_Lean_Server_FileWorker_RpcSession_keptAlive(v_monoMsNow_707_, v_s_708_);
lean_dec(v_monoMsNow_707_);
return v_res_709_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_FileWorker_RpcSession_hasExpired(lean_object* v_s_710_){
_start:
{
lean_object* v___x_712_; lean_object* v_expireTime_713_; uint8_t v___x_714_; uint8_t v_tag_715_; lean_object* v___x_716_; 
v___x_712_ = lean_io_mono_ms_now();
v_expireTime_713_ = lean_ctor_get(v_s_710_, 1);
v___x_714_ = lean_nat_dec_le(v_expireTime_713_, v___x_712_);
lean_dec(v___x_712_);
v_tag_715_ = 0;
v___x_716_ = lean_box(v___x_714_);
struct lean_results_1 _res = {v___x_716_, v_tag_715_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_RpcSession_hasExpired___boxed(lean_object* v_s_717_, lean_object* v_a_718_){
_start:
{
lean_object* v_res_719_; 
{
struct lean_results_1 _res = l_Lean_Server_FileWorker_RpcSession_hasExpired(v_s_717_);
v_res_719_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_719_, 0, _res.v0);
}
lean_dec_ref(v_s_717_);
return v_res_719_;
}
}
lean_object* runtime_initialize_Lean_Language_Lean_Types(uint8_t builtin);
lean_object* runtime_initialize_Lean_Server_Snapshots(uint8_t builtin);
lean_object* runtime_initialize_Lean_Server_AsyncList(uint8_t builtin);
lean_object* runtime_initialize_Std_Sync_Mutex(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_ByteArray_Extra(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Server_FileWorker_Utils(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Language_Lean_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Server_Snapshots(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Server_AsyncList(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Sync_Mutex(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_ByteArray_Extra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Server_FileWorker_RpcSession_keepAliveTimeMs = _init_l_Lean_Server_FileWorker_RpcSession_keepAliveTimeMs();
lean_mark_persistent(l_Lean_Server_FileWorker_RpcSession_keepAliveTimeMs);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Server_FileWorker_Utils(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Language_Lean_Types(uint8_t builtin);
lean_object* initialize_Lean_Server_Snapshots(uint8_t builtin);
lean_object* initialize_Lean_Server_AsyncList(uint8_t builtin);
lean_object* initialize_Std_Sync_Mutex(uint8_t builtin);
lean_object* initialize_Init_Data_ByteArray_Extra(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Server_FileWorker_Utils(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Language_Lean_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Server_Snapshots(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Server_AsyncList(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Sync_Mutex(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_ByteArray_Extra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Server_FileWorker_Utils(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Server_FileWorker_Utils(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Server_FileWorker_Utils(builtin);
}
#ifdef __cplusplus
}
#endif
