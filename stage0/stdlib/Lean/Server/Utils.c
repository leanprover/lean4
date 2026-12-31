// Lean compiler output
// Module: Lean.Server.Utils
// Imports: public import Init.System.Uri public import Lean.Data.Lsp.Communication public import Lean.Data.Lsp.Diagnostics public import Lean.Data.Lsp.Extra public import Lean.Elab.InfoTree.Util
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
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Lean_FileMap_lspPosToUtf8Pos(lean_object*, lean_object*);
lean_object* lean_string_utf8_extract(lean_object*, lean_object*, lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
lean_object* l_String_crlfToLf(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Lean_String_toFileMap(lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_mk_io_user_error(lean_object*);
lean_object* l_Lean_FileMap_utf8PosToLspPos(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_System_Uri_fileUriToPath_x3f(lean_object*);
lean_object* l_System_FilePath_extension(lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_getSrcSearchPath();
struct lean_results_1 l_Lean_searchModuleNameOfFileName(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint8_t lean_string_memcmp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_String_Slice_pos_x21(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
extern lean_object* l_Lean_instInhabitedFileMap_default;
lean_object* l_String_Slice_toString(lean_object*);
struct lean_results_1 l_Lean_SearchPath_findModuleWithExt(lean_object*, lean_object*, lean_object*);
lean_object* lean_io_realpath(lean_object*);
lean_object* l_System_Uri_pathToUri(lean_object*);
lean_object* lean_nat_to_int(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IO_throwServerError___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_IO_throwServerError___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IO_throwServerError(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IO_throwServerError___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_chainRight___lam__0(lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_chainRight___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_chainRight___lam__1(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_chainRight___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_chainRight___lam__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_chainRight___lam__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_chainRight(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_chainRight___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_chainLeft___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_chainLeft___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_chainLeft___lam__1(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_chainLeft___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_chainLeft___lam__2(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_chainLeft___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_chainLeft(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_chainLeft___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_withPrefix___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_withPrefix___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_withPrefix___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_withPrefix___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_withPrefix(lean_object*, lean_object*);
static const lean_string_object l_Lean_Server_instInhabitedDocumentMeta_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_Server_instInhabitedDocumentMeta_default___closed__0 = (const lean_object*)&l_Lean_Server_instInhabitedDocumentMeta_default___closed__0_value;
static lean_once_cell_t l_Lean_Server_instInhabitedDocumentMeta_default___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_instInhabitedDocumentMeta_default___closed__1;
LEAN_EXPORT lean_object* l_Lean_Server_instInhabitedDocumentMeta_default;
LEAN_EXPORT lean_object* l_Lean_Server_instInhabitedDocumentMeta;
LEAN_EXPORT lean_object* l_Lean_Server_DocumentMeta_mkInputContext(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_replaceLspRange(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_replaceLspRange___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_applyDocumentChange(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_applyDocumentChange___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_foldDocumentChanges_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_foldDocumentChanges_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_foldDocumentChanges(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_foldDocumentChanges___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_Server_mkPublishDiagnosticsNotification_spec__0(lean_object*);
static const lean_string_object l_Lean_Server_mkPublishDiagnosticsNotification___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "textDocument/publishDiagnostics"};
static const lean_object* l_Lean_Server_mkPublishDiagnosticsNotification___closed__0 = (const lean_object*)&l_Lean_Server_mkPublishDiagnosticsNotification___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Server_mkPublishDiagnosticsNotification(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Server_mkFileProgressNotification___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "$/lean/fileProgress"};
static const lean_object* l_Lean_Server_mkFileProgressNotification___closed__0 = (const lean_object*)&l_Lean_Server_mkFileProgressNotification___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Server_mkFileProgressNotification(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_mkFileProgressNotification___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_mkFileProgressAtPosNotification(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Server_mkFileProgressAtPosNotification___boxed(lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Server_mkFileProgressDoneNotification___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Server_mkFileProgressDoneNotification___closed__0 = (const lean_object*)&l_Lean_Server_mkFileProgressDoneNotification___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Server_mkFileProgressDoneNotification(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_mkFileProgressDoneNotification___boxed(lean_object*);
static const lean_string_object l_Lean_Server_mkApplyWorkspaceEditRequest___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "workspace/applyEdit"};
static const lean_object* l_Lean_Server_mkApplyWorkspaceEditRequest___closed__0 = (const lean_object*)&l_Lean_Server_mkApplyWorkspaceEditRequest___closed__0_value;
static const lean_ctor_object l_Lean_Server_mkApplyWorkspaceEditRequest___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Server_mkApplyWorkspaceEditRequest___closed__0_value)}};
static const lean_object* l_Lean_Server_mkApplyWorkspaceEditRequest___closed__1 = (const lean_object*)&l_Lean_Server_mkApplyWorkspaceEditRequest___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Server_mkApplyWorkspaceEditRequest(lean_object*);
static const lean_string_object l___private_Lean_Server_Utils_0__Lean_Server_externalUriToName___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "external:"};
static const lean_object* l___private_Lean_Server_Utils_0__Lean_Server_externalUriToName___closed__0 = (const lean_object*)&l___private_Lean_Server_Utils_0__Lean_Server_externalUriToName___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Server_Utils_0__Lean_Server_externalUriToName(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Utils_0__Lean_Server_externalUriToName___boxed(lean_object*);
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00__private_Lean_Server_Utils_0__Lean_Server_externalNameToUri_x3f_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00__private_Lean_Server_Utils_0__Lean_Server_externalNameToUri_x3f_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00__private_Lean_Server_Utils_0__Lean_Server_externalNameToUri_x3f_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Utils_0__Lean_Server_externalNameToUri_x3f(lean_object*);
static const lean_string_object l_Lean_Server_documentUriFromModule_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lean"};
static const lean_object* l_Lean_Server_documentUriFromModule_x3f___closed__0 = (const lean_object*)&l_Lean_Server_documentUriFromModule_x3f___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Server_documentUriFromModule_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_documentUriFromModule_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_Server_moduleFromDocumentUri_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_Server_moduleFromDocumentUri_spec__0___boxed(lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Server_moduleFromDocumentUri___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Server_documentUriFromModule_x3f___closed__0_value)}};
static const lean_object* l_Lean_Server_moduleFromDocumentUri___closed__0 = (const lean_object*)&l_Lean_Server_moduleFromDocumentUri___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Server_moduleFromDocumentUri(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_moduleFromDocumentUri___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_Range_toLspRange(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IO_throwServerError___redArg(lean_object* v_err_1_){
_start:
{
lean_object* v___x_3_; uint8_t v_tag_4_; 
v___x_3_ = lean_mk_io_user_error(v_err_1_);
v_tag_4_ = 1;
struct lean_results_1 _res = {v___x_3_, v_tag_4_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_IO_throwServerError___redArg___boxed(lean_object* v_err_5_, lean_object* v_a_6_){
_start:
{
lean_object* v_res_7_; 
{
struct lean_results_1 _res = l_Lean_IO_throwServerError___redArg(v_err_5_);
v_res_7_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_7_, 0, _res.v0);
}
return v_res_7_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IO_throwServerError(lean_object* v_00_u03b1_8_, lean_object* v_err_9_){
_start:
{
return l_Lean_IO_throwServerError___redArg(v_err_9_);
}
}
LEAN_EXPORT lean_object* l_Lean_IO_throwServerError___boxed(lean_object* v_00_u03b1_13_, lean_object* v_err_14_, lean_object* v_a_15_){
_start:
{
lean_object* v_res_16_; 
{
struct lean_results_1 _res = l_Lean_IO_throwServerError(v_00_u03b1_13_, v_err_14_);
v_res_16_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_16_, 0, _res.v0);
}
return v_res_16_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_chainRight___lam__0(lean_object* v_read_17_, lean_object* v_b_18_, uint8_t v_flushEagerly_19_, size_t v_sz_20_){
_start:
{
lean_object* v___x_22_; lean_object* v___x_23_; 
v___x_22_ = lean_box_usize(v_sz_20_);
v___x_23_ = lean_apply_2(v_read_17_, v___x_22_, lean_box(0));
if (lean_ptr_tag(v___x_23_) == 0)
{
lean_object* v_a_24_; lean_object* v_flush_25_; lean_object* v_write_26_; lean_object* v___x_27_; 
v_a_24_ = lean_ctor_get(v___x_23_, 0);
lean_inc_n(v_a_24_, 2);
lean_dec_ref_known(v___x_23_, 1);
v_flush_25_ = lean_ctor_get(v_b_18_, 0);
lean_inc_ref(v_flush_25_);
v_write_26_ = lean_ctor_get(v_b_18_, 2);
lean_inc_ref(v_write_26_);
lean_dec_ref(v_b_18_);
v___x_27_ = lean_apply_2(v_write_26_, v_a_24_, lean_box(0));
if (lean_ptr_tag(v___x_27_) == 0)
{
lean_dec_ref_known(v___x_27_, 1);
if (v_flushEagerly_19_ == 0)
{
uint8_t v_tag_28_; 
lean_dec_ref(v_flush_25_);
v_tag_28_ = 0;
struct lean_results_1 _res = {v_a_24_, v_tag_28_};
return _res;
}
else
{
lean_object* v___x_29_; 
v___x_29_ = lean_apply_1(v_flush_25_, lean_box(0));
if (lean_ptr_tag(v___x_29_) == 0)
{
uint8_t v_tag_30_; 
lean_dec_ref_known(v___x_29_, 1);
v_tag_30_ = 0;
struct lean_results_1 _res = {v_a_24_, v_tag_30_};
return _res;
}
else
{
lean_object* v_a_31_; uint8_t v_tag_32_; 
lean_dec(v_a_24_);
v_a_31_ = lean_ctor_get(v___x_29_, 0);
lean_inc(v_a_31_);
lean_dec_ref_known(v___x_29_, 1);
v_tag_32_ = 1;
struct lean_results_1 _res = {v_a_31_, v_tag_32_};
return _res;
}
}
}
else
{
lean_object* v_a_33_; uint8_t v_tag_34_; 
lean_dec_ref(v_flush_25_);
lean_dec(v_a_24_);
v_a_33_ = lean_ctor_get(v___x_27_, 0);
lean_inc(v_a_33_);
lean_dec_ref_known(v___x_27_, 1);
v_tag_34_ = 1;
struct lean_results_1 _res = {v_a_33_, v_tag_34_};
return _res;
}
}
else
{
lean_dec_ref(v_b_18_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_23_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_23_);
lean_dec_ref(v___x_23_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_chainRight___lam__0___boxed(lean_object* v_read_35_, lean_object* v_b_36_, lean_object* v_flushEagerly_37_, lean_object* v_sz_38_, lean_object* v___y_39_){
_start:
{
uint8_t v_flushEagerly_boxed_40_; size_t v_sz_boxed_41_; lean_object* v_res_42_; 
v_flushEagerly_boxed_40_ = lean_unbox(v_flushEagerly_37_);
v_sz_boxed_41_ = lean_unbox_usize(v_sz_38_);
lean_dec(v_sz_38_);
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_chainRight___lam__0(v_read_35_, v_b_36_, v_flushEagerly_boxed_40_, v_sz_boxed_41_);
v_res_42_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_42_, 0, _res.v0);
}
return v_res_42_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_chainRight___lam__1(lean_object* v_getLine_43_, lean_object* v_b_44_, uint8_t v_flushEagerly_45_){
_start:
{
lean_object* v___x_47_; 
v___x_47_ = lean_apply_1(v_getLine_43_, lean_box(0));
if (lean_ptr_tag(v___x_47_) == 0)
{
lean_object* v_a_48_; lean_object* v_flush_49_; lean_object* v_putStr_50_; lean_object* v___x_51_; 
v_a_48_ = lean_ctor_get(v___x_47_, 0);
lean_inc_n(v_a_48_, 2);
lean_dec_ref_known(v___x_47_, 1);
v_flush_49_ = lean_ctor_get(v_b_44_, 0);
lean_inc_ref(v_flush_49_);
v_putStr_50_ = lean_ctor_get(v_b_44_, 4);
lean_inc_ref(v_putStr_50_);
lean_dec_ref(v_b_44_);
v___x_51_ = lean_apply_2(v_putStr_50_, v_a_48_, lean_box(0));
if (lean_ptr_tag(v___x_51_) == 0)
{
lean_dec_ref_known(v___x_51_, 1);
if (v_flushEagerly_45_ == 0)
{
uint8_t v_tag_52_; 
lean_dec_ref(v_flush_49_);
v_tag_52_ = 0;
struct lean_results_1 _res = {v_a_48_, v_tag_52_};
return _res;
}
else
{
lean_object* v___x_53_; 
v___x_53_ = lean_apply_1(v_flush_49_, lean_box(0));
if (lean_ptr_tag(v___x_53_) == 0)
{
uint8_t v_tag_54_; 
lean_dec_ref_known(v___x_53_, 1);
v_tag_54_ = 0;
struct lean_results_1 _res = {v_a_48_, v_tag_54_};
return _res;
}
else
{
lean_object* v_a_55_; uint8_t v_tag_56_; 
lean_dec(v_a_48_);
v_a_55_ = lean_ctor_get(v___x_53_, 0);
lean_inc(v_a_55_);
lean_dec_ref_known(v___x_53_, 1);
v_tag_56_ = 1;
struct lean_results_1 _res = {v_a_55_, v_tag_56_};
return _res;
}
}
}
else
{
lean_object* v_a_57_; uint8_t v_tag_58_; 
lean_dec_ref(v_flush_49_);
lean_dec(v_a_48_);
v_a_57_ = lean_ctor_get(v___x_51_, 0);
lean_inc(v_a_57_);
lean_dec_ref_known(v___x_51_, 1);
v_tag_58_ = 1;
struct lean_results_1 _res = {v_a_57_, v_tag_58_};
return _res;
}
}
else
{
lean_dec_ref(v_b_44_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_47_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_47_);
lean_dec_ref(v___x_47_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_chainRight___lam__1___boxed(lean_object* v_getLine_59_, lean_object* v_b_60_, lean_object* v_flushEagerly_61_, lean_object* v___y_62_){
_start:
{
uint8_t v_flushEagerly_boxed_63_; lean_object* v_res_64_; 
v_flushEagerly_boxed_63_ = lean_unbox(v_flushEagerly_61_);
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_chainRight___lam__1(v_getLine_59_, v_b_60_, v_flushEagerly_boxed_63_);
v_res_64_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_64_, 0, _res.v0);
}
return v_res_64_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_chainRight___lam__2(lean_object* v_flush_65_, lean_object* v_b_66_){
_start:
{
lean_object* v___x_68_; 
v___x_68_ = lean_apply_1(v_flush_65_, lean_box(0));
if (lean_ptr_tag(v___x_68_) == 0)
{
lean_object* v_flush_69_; lean_object* v___x_70_; 
lean_dec_ref_known(v___x_68_, 1);
v_flush_69_ = lean_ctor_get(v_b_66_, 0);
lean_inc_ref(v_flush_69_);
lean_dec_ref(v_b_66_);
v___x_70_ = lean_apply_1(v_flush_69_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_70_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_70_);
lean_dec_ref(v___x_70_);
return _res;
}
else
{
lean_dec_ref(v_b_66_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_68_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_68_);
lean_dec_ref(v___x_68_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_chainRight___lam__2___boxed(lean_object* v_flush_71_, lean_object* v_b_72_, lean_object* v___y_73_){
_start:
{
lean_object* v_res_74_; 
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_chainRight___lam__2(v_flush_71_, v_b_72_);
v_res_74_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_74_, 0, _res.v0);
}
return v_res_74_;
}
}
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_chainRight(lean_object* v_a_75_, lean_object* v_b_76_, uint8_t v_flushEagerly_77_){
_start:
{
lean_object* v_flush_78_; lean_object* v_read_79_; lean_object* v_write_80_; lean_object* v_getLine_81_; lean_object* v_putStr_82_; lean_object* v_isTty_83_; lean_object* v___x_85_; uint8_t v_isShared_86_; uint8_t v_isSharedCheck_95_; 
v_flush_78_ = lean_ctor_get(v_a_75_, 0);
v_read_79_ = lean_ctor_get(v_a_75_, 1);
v_write_80_ = lean_ctor_get(v_a_75_, 2);
v_getLine_81_ = lean_ctor_get(v_a_75_, 3);
v_putStr_82_ = lean_ctor_get(v_a_75_, 4);
v_isTty_83_ = lean_ctor_get(v_a_75_, 5);
v_isSharedCheck_95_ = !lean_is_exclusive(v_a_75_);
if (v_isSharedCheck_95_ == 0)
{
v___x_85_ = v_a_75_;
v_isShared_86_ = v_isSharedCheck_95_;
goto v_resetjp_84_;
}
else
{
lean_inc(v_isTty_83_);
lean_inc(v_putStr_82_);
lean_inc(v_getLine_81_);
lean_inc(v_write_80_);
lean_inc(v_read_79_);
lean_inc(v_flush_78_);
lean_dec(v_a_75_);
v___x_85_ = lean_box(0);
v_isShared_86_ = v_isSharedCheck_95_;
goto v_resetjp_84_;
}
v_resetjp_84_:
{
lean_object* v___x_87_; lean_object* v___f_88_; lean_object* v___x_89_; lean_object* v___f_90_; lean_object* v___f_91_; lean_object* v___x_93_; 
v___x_87_ = lean_box(v_flushEagerly_77_);
lean_inc_ref_n(v_b_76_, 2);
v___f_88_ = lean_alloc_closure((void*)(l_Lean_IO_FS_Stream_chainRight___lam__0___boxed), 5, 3);
lean_closure_set(v___f_88_, 0, v_read_79_);
lean_closure_set(v___f_88_, 1, v_b_76_);
lean_closure_set(v___f_88_, 2, v___x_87_);
v___x_89_ = lean_box(v_flushEagerly_77_);
v___f_90_ = lean_alloc_closure((void*)(l_Lean_IO_FS_Stream_chainRight___lam__1___boxed), 4, 3);
lean_closure_set(v___f_90_, 0, v_getLine_81_);
lean_closure_set(v___f_90_, 1, v_b_76_);
lean_closure_set(v___f_90_, 2, v___x_89_);
v___f_91_ = lean_alloc_closure((void*)(l_Lean_IO_FS_Stream_chainRight___lam__2___boxed), 3, 2);
lean_closure_set(v___f_91_, 0, v_flush_78_);
lean_closure_set(v___f_91_, 1, v_b_76_);
if (v_isShared_86_ == 0)
{
lean_ctor_set(v___x_85_, 3, v___f_90_);
lean_ctor_set(v___x_85_, 1, v___f_88_);
lean_ctor_set(v___x_85_, 0, v___f_91_);
v___x_93_ = v___x_85_;
goto v_reusejp_92_;
}
else
{
lean_object* v_reuseFailAlloc_94_; 
v_reuseFailAlloc_94_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_94_, 0, v___f_91_);
lean_ctor_set(v_reuseFailAlloc_94_, 1, v___f_88_);
lean_ctor_set(v_reuseFailAlloc_94_, 2, v_write_80_);
lean_ctor_set(v_reuseFailAlloc_94_, 3, v___f_90_);
lean_ctor_set(v_reuseFailAlloc_94_, 4, v_putStr_82_);
lean_ctor_set(v_reuseFailAlloc_94_, 5, v_isTty_83_);
v___x_93_ = v_reuseFailAlloc_94_;
goto v_reusejp_92_;
}
v_reusejp_92_:
{
return v___x_93_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_chainRight___boxed(lean_object* v_a_96_, lean_object* v_b_97_, lean_object* v_flushEagerly_98_){
_start:
{
uint8_t v_flushEagerly_boxed_99_; lean_object* v_res_100_; 
v_flushEagerly_boxed_99_ = lean_unbox(v_flushEagerly_98_);
v_res_100_ = l_Lean_IO_FS_Stream_chainRight(v_a_96_, v_b_97_, v_flushEagerly_boxed_99_);
return v_res_100_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_chainLeft___lam__0(lean_object* v_flush_101_, lean_object* v_flush_102_){
_start:
{
lean_object* v___x_104_; 
v___x_104_ = lean_apply_1(v_flush_101_, lean_box(0));
if (lean_ptr_tag(v___x_104_) == 0)
{
lean_object* v___x_105_; 
lean_dec_ref_known(v___x_104_, 1);
v___x_105_ = lean_apply_1(v_flush_102_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_105_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_105_);
lean_dec_ref(v___x_105_);
return _res;
}
else
{
lean_dec_ref(v_flush_102_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_104_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_104_);
lean_dec_ref(v___x_104_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_chainLeft___lam__0___boxed(lean_object* v_flush_106_, lean_object* v_flush_107_, lean_object* v___y_108_){
_start:
{
lean_object* v_res_109_; 
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_chainLeft___lam__0(v_flush_106_, v_flush_107_);
v_res_109_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_109_, 0, _res.v0);
}
return v_res_109_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_chainLeft___lam__1(lean_object* v_write_110_, uint8_t v_flushEagerly_111_, lean_object* v_write_112_, lean_object* v_flush_113_, lean_object* v_bs_114_){
_start:
{
lean_object* v___x_116_; 
lean_inc_ref(v_bs_114_);
v___x_116_ = lean_apply_2(v_write_110_, v_bs_114_, lean_box(0));
if (lean_ptr_tag(v___x_116_) == 0)
{
lean_dec_ref_known(v___x_116_, 1);
if (v_flushEagerly_111_ == 0)
{
lean_object* v___x_117_; 
lean_dec_ref(v_flush_113_);
v___x_117_ = lean_apply_2(v_write_112_, v_bs_114_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_117_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_117_);
lean_dec_ref(v___x_117_);
return _res;
}
else
{
lean_object* v___x_118_; 
v___x_118_ = lean_apply_1(v_flush_113_, lean_box(0));
if (lean_ptr_tag(v___x_118_) == 0)
{
lean_object* v___x_119_; 
lean_dec_ref_known(v___x_118_, 1);
v___x_119_ = lean_apply_2(v_write_112_, v_bs_114_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_119_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_119_);
lean_dec_ref(v___x_119_);
return _res;
}
else
{
lean_dec_ref(v_bs_114_);
lean_dec_ref(v_write_112_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_118_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_118_);
lean_dec_ref(v___x_118_);
return _res;
}
}
}
else
{
lean_dec_ref(v_bs_114_);
lean_dec_ref(v_flush_113_);
lean_dec_ref(v_write_112_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_116_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_116_);
lean_dec_ref(v___x_116_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_chainLeft___lam__1___boxed(lean_object* v_write_120_, lean_object* v_flushEagerly_121_, lean_object* v_write_122_, lean_object* v_flush_123_, lean_object* v_bs_124_, lean_object* v___y_125_){
_start:
{
uint8_t v_flushEagerly_boxed_126_; lean_object* v_res_127_; 
v_flushEagerly_boxed_126_ = lean_unbox(v_flushEagerly_121_);
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_chainLeft___lam__1(v_write_120_, v_flushEagerly_boxed_126_, v_write_122_, v_flush_123_, v_bs_124_);
v_res_127_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_127_, 0, _res.v0);
}
return v_res_127_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_chainLeft___lam__2(lean_object* v_putStr_128_, uint8_t v_flushEagerly_129_, lean_object* v_putStr_130_, lean_object* v_flush_131_, lean_object* v_s_132_){
_start:
{
lean_object* v___x_134_; 
lean_inc_ref(v_s_132_);
v___x_134_ = lean_apply_2(v_putStr_128_, v_s_132_, lean_box(0));
if (lean_ptr_tag(v___x_134_) == 0)
{
lean_dec_ref_known(v___x_134_, 1);
if (v_flushEagerly_129_ == 0)
{
lean_object* v___x_135_; 
lean_dec_ref(v_flush_131_);
v___x_135_ = lean_apply_2(v_putStr_130_, v_s_132_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_135_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_135_);
lean_dec_ref(v___x_135_);
return _res;
}
else
{
lean_object* v___x_136_; 
v___x_136_ = lean_apply_1(v_flush_131_, lean_box(0));
if (lean_ptr_tag(v___x_136_) == 0)
{
lean_object* v___x_137_; 
lean_dec_ref_known(v___x_136_, 1);
v___x_137_ = lean_apply_2(v_putStr_130_, v_s_132_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_137_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_137_);
lean_dec_ref(v___x_137_);
return _res;
}
else
{
lean_dec_ref(v_s_132_);
lean_dec_ref(v_putStr_130_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_136_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_136_);
lean_dec_ref(v___x_136_);
return _res;
}
}
}
else
{
lean_dec_ref(v_s_132_);
lean_dec_ref(v_flush_131_);
lean_dec_ref(v_putStr_130_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_134_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_134_);
lean_dec_ref(v___x_134_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_chainLeft___lam__2___boxed(lean_object* v_putStr_138_, lean_object* v_flushEagerly_139_, lean_object* v_putStr_140_, lean_object* v_flush_141_, lean_object* v_s_142_, lean_object* v___y_143_){
_start:
{
uint8_t v_flushEagerly_boxed_144_; lean_object* v_res_145_; 
v_flushEagerly_boxed_144_ = lean_unbox(v_flushEagerly_139_);
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_chainLeft___lam__2(v_putStr_138_, v_flushEagerly_boxed_144_, v_putStr_140_, v_flush_141_, v_s_142_);
v_res_145_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_145_, 0, _res.v0);
}
return v_res_145_;
}
}
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_chainLeft(lean_object* v_a_146_, lean_object* v_b_147_, uint8_t v_flushEagerly_148_){
_start:
{
lean_object* v_flush_149_; lean_object* v_write_150_; lean_object* v_putStr_151_; lean_object* v_flush_152_; lean_object* v_read_153_; lean_object* v_write_154_; lean_object* v_getLine_155_; lean_object* v_putStr_156_; lean_object* v_isTty_157_; lean_object* v___x_159_; uint8_t v_isShared_160_; uint8_t v_isSharedCheck_169_; 
v_flush_149_ = lean_ctor_get(v_a_146_, 0);
lean_inc_ref(v_flush_149_);
v_write_150_ = lean_ctor_get(v_a_146_, 2);
lean_inc_ref(v_write_150_);
v_putStr_151_ = lean_ctor_get(v_a_146_, 4);
lean_inc_ref(v_putStr_151_);
lean_dec_ref(v_a_146_);
v_flush_152_ = lean_ctor_get(v_b_147_, 0);
v_read_153_ = lean_ctor_get(v_b_147_, 1);
v_write_154_ = lean_ctor_get(v_b_147_, 2);
v_getLine_155_ = lean_ctor_get(v_b_147_, 3);
v_putStr_156_ = lean_ctor_get(v_b_147_, 4);
v_isTty_157_ = lean_ctor_get(v_b_147_, 5);
v_isSharedCheck_169_ = !lean_is_exclusive(v_b_147_);
if (v_isSharedCheck_169_ == 0)
{
v___x_159_ = v_b_147_;
v_isShared_160_ = v_isSharedCheck_169_;
goto v_resetjp_158_;
}
else
{
lean_inc(v_isTty_157_);
lean_inc(v_putStr_156_);
lean_inc(v_getLine_155_);
lean_inc(v_write_154_);
lean_inc(v_read_153_);
lean_inc(v_flush_152_);
lean_dec(v_b_147_);
v___x_159_ = lean_box(0);
v_isShared_160_ = v_isSharedCheck_169_;
goto v_resetjp_158_;
}
v_resetjp_158_:
{
lean_object* v___f_161_; lean_object* v___x_162_; lean_object* v___f_163_; lean_object* v___x_164_; lean_object* v___f_165_; lean_object* v___x_167_; 
lean_inc_ref_n(v_flush_149_, 2);
v___f_161_ = lean_alloc_closure((void*)(l_Lean_IO_FS_Stream_chainLeft___lam__0___boxed), 3, 2);
lean_closure_set(v___f_161_, 0, v_flush_149_);
lean_closure_set(v___f_161_, 1, v_flush_152_);
v___x_162_ = lean_box(v_flushEagerly_148_);
v___f_163_ = lean_alloc_closure((void*)(l_Lean_IO_FS_Stream_chainLeft___lam__1___boxed), 6, 4);
lean_closure_set(v___f_163_, 0, v_write_150_);
lean_closure_set(v___f_163_, 1, v___x_162_);
lean_closure_set(v___f_163_, 2, v_write_154_);
lean_closure_set(v___f_163_, 3, v_flush_149_);
v___x_164_ = lean_box(v_flushEagerly_148_);
v___f_165_ = lean_alloc_closure((void*)(l_Lean_IO_FS_Stream_chainLeft___lam__2___boxed), 6, 4);
lean_closure_set(v___f_165_, 0, v_putStr_151_);
lean_closure_set(v___f_165_, 1, v___x_164_);
lean_closure_set(v___f_165_, 2, v_putStr_156_);
lean_closure_set(v___f_165_, 3, v_flush_149_);
if (v_isShared_160_ == 0)
{
lean_ctor_set(v___x_159_, 4, v___f_165_);
lean_ctor_set(v___x_159_, 2, v___f_163_);
lean_ctor_set(v___x_159_, 0, v___f_161_);
v___x_167_ = v___x_159_;
goto v_reusejp_166_;
}
else
{
lean_object* v_reuseFailAlloc_168_; 
v_reuseFailAlloc_168_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_168_, 0, v___f_161_);
lean_ctor_set(v_reuseFailAlloc_168_, 1, v_read_153_);
lean_ctor_set(v_reuseFailAlloc_168_, 2, v___f_163_);
lean_ctor_set(v_reuseFailAlloc_168_, 3, v_getLine_155_);
lean_ctor_set(v_reuseFailAlloc_168_, 4, v___f_165_);
lean_ctor_set(v_reuseFailAlloc_168_, 5, v_isTty_157_);
v___x_167_ = v_reuseFailAlloc_168_;
goto v_reusejp_166_;
}
v_reusejp_166_:
{
return v___x_167_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_chainLeft___boxed(lean_object* v_a_170_, lean_object* v_b_171_, lean_object* v_flushEagerly_172_){
_start:
{
uint8_t v_flushEagerly_boxed_173_; lean_object* v_res_174_; 
v_flushEagerly_boxed_173_ = lean_unbox(v_flushEagerly_172_);
v_res_174_ = l_Lean_IO_FS_Stream_chainLeft(v_a_170_, v_b_171_, v_flushEagerly_boxed_173_);
return v_res_174_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_withPrefix___lam__0(lean_object* v_putStr_175_, lean_object* v_pre_176_, lean_object* v_write_177_, lean_object* v_bs_178_){
_start:
{
lean_object* v___x_180_; 
v___x_180_ = lean_apply_2(v_putStr_175_, v_pre_176_, lean_box(0));
if (lean_ptr_tag(v___x_180_) == 0)
{
lean_object* v___x_181_; 
lean_dec_ref_known(v___x_180_, 1);
v___x_181_ = lean_apply_2(v_write_177_, v_bs_178_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_181_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_181_);
lean_dec_ref(v___x_181_);
return _res;
}
else
{
lean_dec_ref(v_bs_178_);
lean_dec_ref(v_write_177_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_180_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_180_);
lean_dec_ref(v___x_180_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_withPrefix___lam__0___boxed(lean_object* v_putStr_182_, lean_object* v_pre_183_, lean_object* v_write_184_, lean_object* v_bs_185_, lean_object* v___y_186_){
_start:
{
lean_object* v_res_187_; 
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_withPrefix___lam__0(v_putStr_182_, v_pre_183_, v_write_184_, v_bs_185_);
v_res_187_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_187_, 0, _res.v0);
}
return v_res_187_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_withPrefix___lam__1(lean_object* v_pre_188_, lean_object* v_putStr_189_, lean_object* v_s_190_){
_start:
{
lean_object* v___x_192_; lean_object* v___x_193_; 
v___x_192_ = lean_string_append(v_pre_188_, v_s_190_);
v___x_193_ = lean_apply_2(v_putStr_189_, v___x_192_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_193_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_193_);
lean_dec_ref(v___x_193_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_withPrefix___lam__1___boxed(lean_object* v_pre_194_, lean_object* v_putStr_195_, lean_object* v_s_196_, lean_object* v___y_197_){
_start:
{
lean_object* v_res_198_; 
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_withPrefix___lam__1(v_pre_194_, v_putStr_195_, v_s_196_);
v_res_198_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_198_, 0, _res.v0);
}
lean_dec_ref(v_s_196_);
return v_res_198_;
}
}
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_withPrefix(lean_object* v_a_199_, lean_object* v_pre_200_){
_start:
{
lean_object* v_flush_201_; lean_object* v_read_202_; lean_object* v_write_203_; lean_object* v_getLine_204_; lean_object* v_putStr_205_; lean_object* v_isTty_206_; lean_object* v___x_208_; uint8_t v_isShared_209_; uint8_t v_isSharedCheck_215_; 
v_flush_201_ = lean_ctor_get(v_a_199_, 0);
v_read_202_ = lean_ctor_get(v_a_199_, 1);
v_write_203_ = lean_ctor_get(v_a_199_, 2);
v_getLine_204_ = lean_ctor_get(v_a_199_, 3);
v_putStr_205_ = lean_ctor_get(v_a_199_, 4);
v_isTty_206_ = lean_ctor_get(v_a_199_, 5);
v_isSharedCheck_215_ = !lean_is_exclusive(v_a_199_);
if (v_isSharedCheck_215_ == 0)
{
v___x_208_ = v_a_199_;
v_isShared_209_ = v_isSharedCheck_215_;
goto v_resetjp_207_;
}
else
{
lean_inc(v_isTty_206_);
lean_inc(v_putStr_205_);
lean_inc(v_getLine_204_);
lean_inc(v_write_203_);
lean_inc(v_read_202_);
lean_inc(v_flush_201_);
lean_dec(v_a_199_);
v___x_208_ = lean_box(0);
v_isShared_209_ = v_isSharedCheck_215_;
goto v_resetjp_207_;
}
v_resetjp_207_:
{
lean_object* v___f_210_; lean_object* v___f_211_; lean_object* v___x_213_; 
lean_inc_ref(v_pre_200_);
lean_inc_ref(v_putStr_205_);
v___f_210_ = lean_alloc_closure((void*)(l_Lean_IO_FS_Stream_withPrefix___lam__0___boxed), 5, 3);
lean_closure_set(v___f_210_, 0, v_putStr_205_);
lean_closure_set(v___f_210_, 1, v_pre_200_);
lean_closure_set(v___f_210_, 2, v_write_203_);
v___f_211_ = lean_alloc_closure((void*)(l_Lean_IO_FS_Stream_withPrefix___lam__1___boxed), 4, 2);
lean_closure_set(v___f_211_, 0, v_pre_200_);
lean_closure_set(v___f_211_, 1, v_putStr_205_);
if (v_isShared_209_ == 0)
{
lean_ctor_set(v___x_208_, 4, v___f_211_);
lean_ctor_set(v___x_208_, 2, v___f_210_);
v___x_213_ = v___x_208_;
goto v_reusejp_212_;
}
else
{
lean_object* v_reuseFailAlloc_214_; 
v_reuseFailAlloc_214_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_214_, 0, v_flush_201_);
lean_ctor_set(v_reuseFailAlloc_214_, 1, v_read_202_);
lean_ctor_set(v_reuseFailAlloc_214_, 2, v___f_210_);
lean_ctor_set(v_reuseFailAlloc_214_, 3, v_getLine_204_);
lean_ctor_set(v_reuseFailAlloc_214_, 4, v___f_211_);
lean_ctor_set(v_reuseFailAlloc_214_, 5, v_isTty_206_);
v___x_213_ = v_reuseFailAlloc_214_;
goto v_reusejp_212_;
}
v_reusejp_212_:
{
return v___x_213_;
}
}
}
}
static lean_object* _init_l_Lean_Server_instInhabitedDocumentMeta_default___closed__1(void){
_start:
{
uint8_t v___x_217_; lean_object* v___x_218_; lean_object* v___x_219_; lean_object* v___x_220_; lean_object* v___x_221_; lean_object* v___x_222_; 
v___x_217_ = 0;
v___x_218_ = l_Lean_instInhabitedFileMap_default;
v___x_219_ = lean_unsigned_to_nat(0u);
v___x_220_ = lean_box(0);
v___x_221_ = ((lean_object*)(l_Lean_Server_instInhabitedDocumentMeta_default___closed__0));
v___x_222_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_222_, 0, v___x_221_);
lean_ctor_set(v___x_222_, 1, v___x_220_);
lean_ctor_set(v___x_222_, 2, v___x_219_);
lean_ctor_set(v___x_222_, 3, v___x_218_);
lean_ctor_set_uint8(v___x_222_, sizeof(void*)*4, v___x_217_);
return v___x_222_;
}
}
static lean_object* _init_l_Lean_Server_instInhabitedDocumentMeta_default(void){
_start:
{
lean_object* v___x_223_; 
v___x_223_ = lean_obj_once(&l_Lean_Server_instInhabitedDocumentMeta_default___closed__1, &l_Lean_Server_instInhabitedDocumentMeta_default___closed__1_once, _init_l_Lean_Server_instInhabitedDocumentMeta_default___closed__1);
return v___x_223_;
}
}
static lean_object* _init_l_Lean_Server_instInhabitedDocumentMeta(void){
_start:
{
lean_object* v___x_224_; 
v___x_224_ = l_Lean_Server_instInhabitedDocumentMeta_default;
return v___x_224_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_DocumentMeta_mkInputContext(lean_object* v_doc_225_){
_start:
{
lean_object* v_text_226_; lean_object* v_uri_227_; lean_object* v_source_228_; lean_object* v___y_230_; lean_object* v___x_233_; 
v_text_226_ = lean_ctor_get(v_doc_225_, 3);
lean_inc_ref(v_text_226_);
v_uri_227_ = lean_ctor_get(v_doc_225_, 0);
lean_inc_ref_n(v_uri_227_, 2);
lean_dec_ref(v_doc_225_);
v_source_228_ = lean_ctor_get(v_text_226_, 0);
lean_inc_ref(v_source_228_);
v___x_233_ = l_System_Uri_fileUriToPath_x3f(v_uri_227_);
if (!lean_is_scalar(v___x_233_))
{
lean_object* v_val_234_; 
lean_dec_ref(v_uri_227_);
v_val_234_ = lean_ctor_get(v___x_233_, 0);
lean_inc(v_val_234_);
lean_dec_ref_known(v___x_233_, 1);
v___y_230_ = v_val_234_;
goto v___jp_229_;
}
else
{
v___y_230_ = v_uri_227_;
goto v___jp_229_;
}
v___jp_229_:
{
lean_object* v___x_231_; lean_object* v___x_232_; 
v___x_231_ = lean_string_utf8_byte_size(v_source_228_);
v___x_232_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_232_, 0, v_source_228_);
lean_ctor_set(v___x_232_, 1, v___y_230_);
lean_ctor_set(v___x_232_, 2, v_text_226_);
lean_ctor_set(v___x_232_, 3, v___x_231_);
return v___x_232_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_replaceLspRange(lean_object* v_text_235_, lean_object* v_r_236_, lean_object* v_newText_237_){
_start:
{
lean_object* v_start_238_; lean_object* v_end_239_; lean_object* v_source_240_; lean_object* v_start_241_; lean_object* v_end_242_; lean_object* v___x_243_; lean_object* v_pre_244_; lean_object* v___x_245_; lean_object* v_post_246_; lean_object* v___x_247_; lean_object* v___x_248_; lean_object* v___x_249_; lean_object* v___x_250_; 
v_start_238_ = lean_ctor_get(v_r_236_, 0);
lean_inc_ref(v_start_238_);
v_end_239_ = lean_ctor_get(v_r_236_, 1);
lean_inc_ref(v_end_239_);
lean_dec_ref(v_r_236_);
v_source_240_ = lean_ctor_get(v_text_235_, 0);
v_start_241_ = l_Lean_FileMap_lspPosToUtf8Pos(v_text_235_, v_start_238_);
v_end_242_ = l_Lean_FileMap_lspPosToUtf8Pos(v_text_235_, v_end_239_);
v___x_243_ = lean_unsigned_to_nat(0u);
v_pre_244_ = lean_string_utf8_extract(v_source_240_, v___x_243_, v_start_241_);
lean_dec(v_start_241_);
v___x_245_ = lean_string_utf8_byte_size(v_source_240_);
v_post_246_ = lean_string_utf8_extract(v_source_240_, v_end_242_, v___x_245_);
lean_dec(v_end_242_);
v___x_247_ = l_String_crlfToLf(v_newText_237_);
v___x_248_ = lean_string_append(v_pre_244_, v___x_247_);
lean_dec_ref(v___x_247_);
v___x_249_ = lean_string_append(v___x_248_, v_post_246_);
lean_dec_ref(v_post_246_);
v___x_250_ = l_Lean_String_toFileMap(v___x_249_);
return v___x_250_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_replaceLspRange___boxed(lean_object* v_text_251_, lean_object* v_r_252_, lean_object* v_newText_253_){
_start:
{
lean_object* v_res_254_; 
v_res_254_ = l_Lean_Server_replaceLspRange(v_text_251_, v_r_252_, v_newText_253_);
lean_dec_ref(v_newText_253_);
lean_dec_ref(v_text_251_);
return v_res_254_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_applyDocumentChange(lean_object* v_oldText_255_, lean_object* v_x_256_){
_start:
{
if (lean_ptr_tag(v_x_256_) == 0)
{
lean_object* v_range_257_; lean_object* v_text_258_; lean_object* v___x_259_; 
v_range_257_ = lean_ctor_get(v_x_256_, 0);
lean_inc_ref(v_range_257_);
v_text_258_ = lean_ctor_get(v_x_256_, 1);
lean_inc_ref(v_text_258_);
lean_dec_ref_known(v_x_256_, 2);
v___x_259_ = l_Lean_Server_replaceLspRange(v_oldText_255_, v_range_257_, v_text_258_);
lean_dec_ref(v_text_258_);
return v___x_259_;
}
else
{
lean_object* v_text_260_; lean_object* v___x_261_; lean_object* v___x_262_; 
v_text_260_ = lean_ctor_get(v_x_256_, 0);
lean_inc_ref(v_text_260_);
lean_dec_ref_known(v_x_256_, 1);
v___x_261_ = l_String_crlfToLf(v_text_260_);
lean_dec_ref(v_text_260_);
v___x_262_ = l_Lean_String_toFileMap(v___x_261_);
return v___x_262_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_applyDocumentChange___boxed(lean_object* v_oldText_263_, lean_object* v_x_264_){
_start:
{
lean_object* v_res_265_; 
v_res_265_ = l_Lean_Server_applyDocumentChange(v_oldText_263_, v_x_264_);
lean_dec_ref(v_oldText_263_);
return v_res_265_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_foldDocumentChanges_spec__0(lean_object* v_as_266_, size_t v_i_267_, size_t v_stop_268_, lean_object* v_b_269_){
_start:
{
uint8_t v___x_270_; 
v___x_270_ = lean_usize_dec_eq(v_i_267_, v_stop_268_);
if (v___x_270_ == 0)
{
lean_object* v___x_271_; lean_object* v___x_272_; size_t v___x_273_; size_t v___x_274_; 
v___x_271_ = lean_array_uget_borrowed(v_as_266_, v_i_267_);
lean_inc(v___x_271_);
v___x_272_ = l_Lean_Server_applyDocumentChange(v_b_269_, v___x_271_);
lean_dec_ref(v_b_269_);
v___x_273_ = ((size_t)1ULL);
v___x_274_ = lean_usize_add(v_i_267_, v___x_273_);
v_i_267_ = v___x_274_;
v_b_269_ = v___x_272_;
goto _start;
}
else
{
return v_b_269_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_foldDocumentChanges_spec__0___boxed(lean_object* v_as_276_, lean_object* v_i_277_, lean_object* v_stop_278_, lean_object* v_b_279_){
_start:
{
size_t v_i_boxed_280_; size_t v_stop_boxed_281_; lean_object* v_res_282_; 
v_i_boxed_280_ = lean_unbox_usize(v_i_277_);
lean_dec(v_i_277_);
v_stop_boxed_281_ = lean_unbox_usize(v_stop_278_);
lean_dec(v_stop_278_);
v_res_282_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_foldDocumentChanges_spec__0(v_as_276_, v_i_boxed_280_, v_stop_boxed_281_, v_b_279_);
lean_dec_ref(v_as_276_);
return v_res_282_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_foldDocumentChanges(lean_object* v_changes_283_, lean_object* v_oldText_284_){
_start:
{
lean_object* v___x_285_; lean_object* v___x_286_; uint8_t v___x_287_; 
v___x_285_ = lean_unsigned_to_nat(0u);
v___x_286_ = lean_array_get_size(v_changes_283_);
v___x_287_ = lean_nat_dec_lt(v___x_285_, v___x_286_);
if (v___x_287_ == 0)
{
return v_oldText_284_;
}
else
{
size_t v___x_288_; size_t v___x_289_; lean_object* v___x_290_; 
v___x_288_ = ((size_t)0ULL);
v___x_289_ = lean_usize_of_nat(v___x_286_);
v___x_290_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_foldDocumentChanges_spec__0(v_changes_283_, v___x_288_, v___x_289_, v_oldText_284_);
return v___x_290_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_foldDocumentChanges___boxed(lean_object* v_changes_291_, lean_object* v_oldText_292_){
_start:
{
lean_object* v_res_293_; 
v_res_293_ = l_Lean_Server_foldDocumentChanges(v_changes_291_, v_oldText_292_);
lean_dec_ref(v_changes_291_);
return v_res_293_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_Server_mkPublishDiagnosticsNotification_spec__0(lean_object* v_a_294_){
_start:
{
lean_object* v___x_295_; 
v___x_295_ = lean_nat_to_int(v_a_294_);
return v___x_295_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_mkPublishDiagnosticsNotification(lean_object* v_m_297_, lean_object* v_diagnostics_298_, lean_object* v_isIncremental_299_){
_start:
{
lean_object* v_uri_300_; lean_object* v_version_301_; lean_object* v___x_302_; lean_object* v___x_303_; lean_object* v___x_304_; lean_object* v___x_305_; lean_object* v___x_306_; 
v_uri_300_ = lean_ctor_get(v_m_297_, 0);
lean_inc_ref(v_uri_300_);
v_version_301_ = lean_ctor_get(v_m_297_, 2);
lean_inc(v_version_301_);
lean_dec_ref(v_m_297_);
v___x_302_ = ((lean_object*)(l_Lean_Server_mkPublishDiagnosticsNotification___closed__0));
v___x_303_ = lean_nat_to_int(v_version_301_);
v___x_304_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_304_, 0, v___x_303_);
v___x_305_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_305_, 0, v_uri_300_);
lean_ctor_set(v___x_305_, 1, v___x_304_);
lean_ctor_set(v___x_305_, 2, v_isIncremental_299_);
lean_ctor_set(v___x_305_, 3, v_diagnostics_298_);
v___x_306_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_306_, 0, v___x_302_);
lean_ctor_set(v___x_306_, 1, v___x_305_);
return v___x_306_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_mkFileProgressNotification(lean_object* v_m_308_, lean_object* v_processing_309_){
_start:
{
lean_object* v_uri_310_; lean_object* v_version_311_; lean_object* v___x_312_; lean_object* v___x_313_; lean_object* v___x_314_; lean_object* v___x_315_; lean_object* v___x_316_; 
v_uri_310_ = lean_ctor_get(v_m_308_, 0);
v_version_311_ = lean_ctor_get(v_m_308_, 2);
v___x_312_ = ((lean_object*)(l_Lean_Server_mkFileProgressNotification___closed__0));
lean_inc(v_version_311_);
v___x_313_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_313_, 0, v_version_311_);
lean_inc_ref(v_uri_310_);
v___x_314_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_314_, 0, v_uri_310_);
lean_ctor_set(v___x_314_, 1, v___x_313_);
v___x_315_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_315_, 0, v___x_314_);
lean_ctor_set(v___x_315_, 1, v_processing_309_);
v___x_316_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_316_, 0, v___x_312_);
lean_ctor_set(v___x_316_, 1, v___x_315_);
return v___x_316_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_mkFileProgressNotification___boxed(lean_object* v_m_317_, lean_object* v_processing_318_){
_start:
{
lean_object* v_res_319_; 
v_res_319_ = l_Lean_Server_mkFileProgressNotification(v_m_317_, v_processing_318_);
lean_dec_ref(v_m_317_);
return v_res_319_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_mkFileProgressAtPosNotification(lean_object* v_m_320_, lean_object* v_pos_321_, uint8_t v_kind_322_){
_start:
{
lean_object* v_text_323_; lean_object* v_source_324_; lean_object* v___x_325_; lean_object* v___x_326_; lean_object* v___x_327_; lean_object* v___x_328_; lean_object* v___x_329_; lean_object* v___x_330_; lean_object* v___x_331_; lean_object* v___x_332_; lean_object* v___x_333_; 
v_text_323_ = lean_ctor_get(v_m_320_, 3);
v_source_324_ = lean_ctor_get(v_text_323_, 0);
lean_inc_ref_n(v_text_323_, 2);
v___x_325_ = l_Lean_FileMap_utf8PosToLspPos(v_text_323_, v_pos_321_);
v___x_326_ = lean_string_utf8_byte_size(v_source_324_);
v___x_327_ = l_Lean_FileMap_utf8PosToLspPos(v_text_323_, v___x_326_);
v___x_328_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_328_, 0, v___x_325_);
lean_ctor_set(v___x_328_, 1, v___x_327_);
v___x_329_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_329_, 0, v___x_328_);
lean_ctor_set_uint8(v___x_329_, sizeof(void*)*1, v_kind_322_);
v___x_330_ = lean_unsigned_to_nat(1u);
v___x_331_ = lean_mk_empty_array_with_capacity(v___x_330_);
v___x_332_ = lean_array_push(v___x_331_, v___x_329_);
v___x_333_ = l_Lean_Server_mkFileProgressNotification(v_m_320_, v___x_332_);
lean_dec_ref(v_m_320_);
return v___x_333_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_mkFileProgressAtPosNotification___boxed(lean_object* v_m_334_, lean_object* v_pos_335_, lean_object* v_kind_336_){
_start:
{
uint8_t v_kind_boxed_337_; lean_object* v_res_338_; 
v_kind_boxed_337_ = lean_unbox(v_kind_336_);
v_res_338_ = l_Lean_Server_mkFileProgressAtPosNotification(v_m_334_, v_pos_335_, v_kind_boxed_337_);
lean_dec(v_pos_335_);
return v_res_338_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_mkFileProgressDoneNotification(lean_object* v_m_341_){
_start:
{
lean_object* v___x_342_; lean_object* v___x_343_; 
v___x_342_ = ((lean_object*)(l_Lean_Server_mkFileProgressDoneNotification___closed__0));
v___x_343_ = l_Lean_Server_mkFileProgressNotification(v_m_341_, v___x_342_);
return v___x_343_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_mkFileProgressDoneNotification___boxed(lean_object* v_m_344_){
_start:
{
lean_object* v_res_345_; 
v_res_345_ = l_Lean_Server_mkFileProgressDoneNotification(v_m_344_);
lean_dec_ref(v_m_344_);
return v_res_345_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_mkApplyWorkspaceEditRequest(lean_object* v_params_349_){
_start:
{
lean_object* v___x_350_; lean_object* v___x_351_; lean_object* v___x_352_; 
v___x_350_ = ((lean_object*)(l_Lean_Server_mkApplyWorkspaceEditRequest___closed__0));
v___x_351_ = ((lean_object*)(l_Lean_Server_mkApplyWorkspaceEditRequest___closed__1));
v___x_352_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_352_, 0, v___x_351_);
lean_ctor_set(v___x_352_, 1, v___x_350_);
lean_ctor_set(v___x_352_, 2, v_params_349_);
return v___x_352_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Utils_0__Lean_Server_externalUriToName(lean_object* v_uri_354_){
_start:
{
lean_object* v___x_355_; lean_object* v___x_356_; lean_object* v___x_357_; lean_object* v___x_358_; 
v___x_355_ = lean_box(0);
v___x_356_ = ((lean_object*)(l___private_Lean_Server_Utils_0__Lean_Server_externalUriToName___closed__0));
v___x_357_ = lean_string_append(v___x_356_, v_uri_354_);
v___x_358_ = l_Lean_Name_str___override(v___x_355_, v___x_357_);
return v___x_358_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Utils_0__Lean_Server_externalUriToName___boxed(lean_object* v_uri_359_){
_start:
{
lean_object* v_res_360_; 
v_res_360_ = l___private_Lean_Server_Utils_0__Lean_Server_externalUriToName(v_uri_359_);
lean_dec_ref(v_uri_359_);
return v_res_360_;
}
}
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00__private_Lean_Server_Utils_0__Lean_Server_externalNameToUri_x3f_spec__0___redArg(lean_object* v_s_361_){
_start:
{
lean_object* v___x_362_; lean_object* v___x_363_; uint8_t v___x_364_; 
v___x_362_ = lean_string_utf8_byte_size(v_s_361_);
v___x_363_ = lean_unsigned_to_nat(9u);
v___x_364_ = lean_nat_dec_le(v___x_363_, v___x_362_);
if (v___x_364_ == 0)
{
lean_object* v___x_365_; 
lean_dec_ref(v_s_361_);
v___x_365_ = lean_box(0);
return v___x_365_;
}
else
{
lean_object* v___x_366_; lean_object* v___x_367_; uint8_t v___x_368_; 
v___x_366_ = ((lean_object*)(l___private_Lean_Server_Utils_0__Lean_Server_externalUriToName___closed__0));
v___x_367_ = lean_unsigned_to_nat(0u);
v___x_368_ = lean_string_memcmp(v_s_361_, v___x_366_, v___x_367_, v___x_367_, v___x_363_);
if (v___x_368_ == 0)
{
lean_object* v___x_369_; 
lean_dec_ref(v_s_361_);
v___x_369_ = lean_box(0);
return v___x_369_;
}
else
{
lean_object* v___x_370_; lean_object* v___x_371_; lean_object* v___x_372_; lean_object* v___x_373_; 
lean_inc_ref(v_s_361_);
v___x_370_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_370_, 0, v_s_361_);
lean_ctor_set(v___x_370_, 1, v___x_367_);
lean_ctor_set(v___x_370_, 2, v___x_362_);
v___x_371_ = l_String_Slice_pos_x21(v___x_370_, v___x_363_);
lean_dec_ref_known(v___x_370_, 3);
v___x_372_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_372_, 0, v_s_361_);
lean_ctor_set(v___x_372_, 1, v___x_371_);
lean_ctor_set(v___x_372_, 2, v___x_362_);
v___x_373_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_373_, 0, v___x_372_);
return v___x_373_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00__private_Lean_Server_Utils_0__Lean_Server_externalNameToUri_x3f_spec__0(lean_object* v_s_374_, lean_object* v_pat_375_){
_start:
{
lean_object* v___x_376_; 
v___x_376_ = l_String_dropPrefix_x3f___at___00__private_Lean_Server_Utils_0__Lean_Server_externalNameToUri_x3f_spec__0___redArg(v_s_374_);
return v___x_376_;
}
}
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00__private_Lean_Server_Utils_0__Lean_Server_externalNameToUri_x3f_spec__0___boxed(lean_object* v_s_377_, lean_object* v_pat_378_){
_start:
{
lean_object* v_res_379_; 
v_res_379_ = l_String_dropPrefix_x3f___at___00__private_Lean_Server_Utils_0__Lean_Server_externalNameToUri_x3f_spec__0(v_s_377_, v_pat_378_);
lean_dec_ref(v_pat_378_);
return v_res_379_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Utils_0__Lean_Server_externalNameToUri_x3f(lean_object* v_name_380_){
_start:
{
if (lean_obj_tag(v_name_380_) == 1)
{
lean_object* v_pre_381_; 
v_pre_381_ = lean_ctor_get(v_name_380_, 0);
if (lean_obj_tag(v_pre_381_) == 0)
{
lean_object* v_str_382_; lean_object* v___x_383_; 
v_str_382_ = lean_ctor_get(v_name_380_, 1);
lean_inc_ref(v_str_382_);
lean_dec_ref_known(v_name_380_, 2);
v___x_383_ = l_String_dropPrefix_x3f___at___00__private_Lean_Server_Utils_0__Lean_Server_externalNameToUri_x3f_spec__0___redArg(v_str_382_);
if (!lean_is_scalar(v___x_383_))
{
lean_object* v_val_385_; lean_object* v___x_387_; uint8_t v_isShared_388_; uint8_t v_isSharedCheck_393_; 
v_val_385_ = lean_ctor_get(v___x_383_, 0);
v_isSharedCheck_393_ = !lean_is_exclusive(v___x_383_);
if (v_isSharedCheck_393_ == 0)
{
v___x_387_ = v___x_383_;
v_isShared_388_ = v_isSharedCheck_393_;
goto v_resetjp_386_;
}
else
{
lean_inc(v_val_385_);
lean_dec(v___x_383_);
v___x_387_ = lean_box(0);
v_isShared_388_ = v_isSharedCheck_393_;
goto v_resetjp_386_;
}
v_resetjp_386_:
{
lean_object* v___x_389_; lean_object* v___x_391_; 
v___x_389_ = l_String_Slice_toString(v_val_385_);
lean_dec(v_val_385_);
if (v_isShared_388_ == 0)
{
lean_ctor_set(v___x_387_, 0, v___x_389_);
v___x_391_ = v___x_387_;
goto v_reusejp_390_;
}
else
{
lean_object* v_reuseFailAlloc_392_; 
v_reuseFailAlloc_392_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_392_, 0, v___x_389_);
v___x_391_ = v_reuseFailAlloc_392_;
goto v_reusejp_390_;
}
v_reusejp_390_:
{
return v___x_391_;
}
}
}
else
{
lean_object* v___x_384_; 
v___x_384_ = lean_box(0);
return v___x_384_;
}
}
else
{
lean_object* v___x_394_; 
lean_dec_ref_known(v_name_380_, 2);
v___x_394_ = lean_box(0);
return v___x_394_;
}
}
else
{
lean_object* v___x_395_; 
lean_dec(v_name_380_);
v___x_395_ = lean_box(0);
return v___x_395_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_documentUriFromModule_x3f(lean_object* v_modName_397_){
_start:
{
lean_object* v___x_399_; 
lean_inc(v_modName_397_);
v___x_399_ = l___private_Lean_Server_Utils_0__Lean_Server_externalNameToUri_x3f(v_modName_397_);
if (lean_obj_tag(v___x_399_) == 1)
{
uint8_t v_tag_400_; 
lean_dec(v_modName_397_);
v_tag_400_ = 0;
struct lean_results_1 _res = {v___x_399_, v_tag_400_};
return _res;
}
else
{
lean_object* v___y_401_; uint8_t v___y_402_; 
lean_dec(v___x_399_);
{
struct lean_results_1 _res = l_Lean_getSrcSearchPath();
v___y_401_ = _res.v0;
v___y_402_ = _res.v1;
}
if (v___y_402_ == 0)
{
lean_object* v___x_403_; lean_object* v___y_404_; uint8_t v___y_405_; 
v___x_403_ = ((lean_object*)(l_Lean_Server_documentUriFromModule_x3f___closed__0));
{
struct lean_results_1 _res = l_Lean_SearchPath_findModuleWithExt(v___y_401_, v___x_403_, v_modName_397_);
v___y_404_ = _res.v0;
v___y_405_ = _res.v1;
}
if (v___y_405_ == 0)
{
if (lean_obj_tag(v___y_404_) == 1)
{
lean_object* v_val_406_; lean_object* v___x_408_; uint8_t v_isShared_409_; uint8_t v_isSharedCheck_419_; 
v_val_406_ = lean_ctor_get(v___y_404_, 0);
v_isSharedCheck_419_ = !lean_is_exclusive(v___y_404_);
if (v_isSharedCheck_419_ == 0)
{
v___x_408_ = v___y_404_;
v_isShared_409_ = v_isSharedCheck_419_;
goto v_resetjp_407_;
}
else
{
lean_inc(v_val_406_);
lean_dec(v___y_404_);
v___x_408_ = lean_box(0);
v_isShared_409_ = v_isSharedCheck_419_;
goto v_resetjp_407_;
}
v_resetjp_407_:
{
lean_object* v___x_410_; 
v___x_410_ = lean_io_realpath(v_val_406_);
if (lean_ptr_tag(v___x_410_) == 0)
{
lean_object* v_a_411_; lean_object* v___x_412_; lean_object* v___x_414_; 
v_a_411_ = lean_ctor_get(v___x_410_, 0);
lean_inc(v_a_411_);
lean_dec_ref_known(v___x_410_, 1);
v___x_412_ = l_System_Uri_pathToUri(v_a_411_);
if (v_isShared_409_ == 0)
{
lean_ctor_set(v___x_408_, 0, v___x_412_);
v___x_414_ = v___x_408_;
goto v_reusejp_413_;
}
else
{
lean_object* v_reuseFailAlloc_416_; 
v_reuseFailAlloc_416_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_416_, 0, v___x_412_);
v___x_414_ = v_reuseFailAlloc_416_;
goto v_reusejp_413_;
}
v_reusejp_413_:
{
uint8_t v_tag_415_; 
v_tag_415_ = 0;
struct lean_results_1 _res = {v___x_414_, v_tag_415_};
return _res;
}
}
else
{
lean_object* v_a_417_; uint8_t v_tag_418_; 
lean_del_object(v___x_408_);
v_a_417_ = lean_ctor_get(v___x_410_, 0);
lean_inc(v_a_417_);
lean_dec_ref_known(v___x_410_, 1);
v_tag_418_ = 1;
struct lean_results_1 _res = {v_a_417_, v_tag_418_};
return _res;
}
}
}
else
{
lean_object* v___x_420_; uint8_t v_tag_421_; 
lean_dec(v___y_404_);
v___x_420_ = lean_box(0);
v_tag_421_ = 0;
struct lean_results_1 _res = {v___x_420_, v_tag_421_};
return _res;
}
}
else
{
uint8_t v_tag_422_; 
v_tag_422_ = 1;
struct lean_results_1 _res = {v___y_404_, v_tag_422_};
return _res;
}
}
else
{
uint8_t v_tag_423_; 
lean_dec(v_modName_397_);
v_tag_423_ = 1;
struct lean_results_1 _res = {v___y_401_, v_tag_423_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_documentUriFromModule_x3f___boxed(lean_object* v_modName_424_, lean_object* v_a_425_){
_start:
{
lean_object* v_res_426_; 
{
struct lean_results_1 _res = l_Lean_Server_documentUriFromModule_x3f(v_modName_424_);
v_res_426_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_426_, 0, _res.v0);
}
return v_res_426_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_Server_moduleFromDocumentUri_spec__0(lean_object* v_x_427_, lean_object* v_x_428_){
_start:
{
if (!lean_is_scalar(v_x_427_))
{
if (!lean_is_scalar(v_x_428_))
{
lean_object* v_val_432_; lean_object* v_val_433_; uint8_t v___x_434_; 
v_val_432_ = lean_ctor_get(v_x_427_, 0);
v_val_433_ = lean_ctor_get(v_x_428_, 0);
v___x_434_ = lean_string_dec_eq(v_val_432_, v_val_433_);
return v___x_434_;
}
else
{
uint8_t v___x_431_; 
v___x_431_ = 0;
return v___x_431_;
}
}
else
{
if (!lean_is_scalar(v_x_428_))
{
uint8_t v___x_430_; 
v___x_430_ = 0;
return v___x_430_;
}
else
{
uint8_t v___x_429_; 
v___x_429_ = 1;
return v___x_429_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_Server_moduleFromDocumentUri_spec__0___boxed(lean_object* v_x_435_, lean_object* v_x_436_){
_start:
{
uint8_t v_res_437_; lean_object* v_r_438_; 
v_res_437_ = l_instBEqOption_beq___at___00Lean_Server_moduleFromDocumentUri_spec__0(v_x_435_, v_x_436_);
lean_dec(v_x_436_);
lean_dec(v_x_435_);
v_r_438_ = lean_box(v_res_437_);
return v_r_438_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_moduleFromDocumentUri(lean_object* v_uri_441_){
_start:
{
lean_object* v___x_443_; 
lean_inc_ref(v_uri_441_);
v___x_443_ = l_System_Uri_fileUriToPath_x3f(v_uri_441_);
if (lean_obj_tag(v___x_443_) == 1)
{
lean_object* v_val_444_; lean_object* v___x_445_; lean_object* v___x_446_; uint8_t v___x_447_; 
v_val_444_ = lean_ctor_get(v___x_443_, 0);
lean_inc_n(v_val_444_, 2);
lean_dec_ref_known(v___x_443_, 1);
v___x_445_ = l_System_FilePath_extension(v_val_444_);
v___x_446_ = ((lean_object*)(l_Lean_Server_moduleFromDocumentUri___closed__0));
v___x_447_ = l_instBEqOption_beq___at___00Lean_Server_moduleFromDocumentUri_spec__0(v___x_445_, v___x_446_);
lean_dec(v___x_445_);
if (v___x_447_ == 0)
{
lean_object* v___x_448_; uint8_t v_tag_449_; 
lean_dec(v_val_444_);
v___x_448_ = l___private_Lean_Server_Utils_0__Lean_Server_externalUriToName(v_uri_441_);
lean_dec_ref(v_uri_441_);
v_tag_449_ = 0;
struct lean_results_1 _res = {v___x_448_, v_tag_449_};
return _res;
}
else
{
lean_object* v___y_450_; uint8_t v___y_451_; 
{
struct lean_results_1 _res = l_Lean_getSrcSearchPath();
v___y_450_ = _res.v0;
v___y_451_ = _res.v1;
}
if (v___y_451_ == 0)
{
lean_object* v___y_452_; uint8_t v___y_453_; 
{
struct lean_results_1 _res = l_Lean_searchModuleNameOfFileName(v_val_444_, v___y_450_);
v___y_452_ = _res.v0;
v___y_453_ = _res.v1;
}
lean_dec(v___y_450_);
if (v___y_453_ == 0)
{
if (lean_obj_tag(v___y_452_) == 1)
{
lean_object* v_val_454_; uint8_t v_tag_455_; 
lean_dec_ref(v_uri_441_);
v_val_454_ = lean_ctor_get(v___y_452_, 0);
lean_inc(v_val_454_);
lean_dec_ref_known(v___y_452_, 1);
v_tag_455_ = 0;
struct lean_results_1 _res = {v_val_454_, v_tag_455_};
return _res;
}
else
{
lean_object* v___x_456_; uint8_t v_tag_457_; 
lean_dec(v___y_452_);
v___x_456_ = l___private_Lean_Server_Utils_0__Lean_Server_externalUriToName(v_uri_441_);
lean_dec_ref(v_uri_441_);
v_tag_457_ = 0;
struct lean_results_1 _res = {v___x_456_, v_tag_457_};
return _res;
}
}
else
{
uint8_t v_tag_458_; 
lean_dec_ref(v_uri_441_);
v_tag_458_ = 1;
struct lean_results_1 _res = {v___y_452_, v_tag_458_};
return _res;
}
}
else
{
uint8_t v_tag_459_; 
lean_dec(v_val_444_);
lean_dec_ref(v_uri_441_);
v_tag_459_ = 1;
struct lean_results_1 _res = {v___y_450_, v_tag_459_};
return _res;
}
}
}
else
{
lean_object* v___x_460_; uint8_t v_tag_461_; 
lean_dec(v___x_443_);
v___x_460_ = l___private_Lean_Server_Utils_0__Lean_Server_externalUriToName(v_uri_441_);
lean_dec_ref(v_uri_441_);
v_tag_461_ = 0;
struct lean_results_1 _res = {v___x_460_, v_tag_461_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_moduleFromDocumentUri___boxed(lean_object* v_uri_462_, lean_object* v_a_463_){
_start:
{
lean_object* v_res_464_; 
{
struct lean_results_1 _res = l_Lean_Server_moduleFromDocumentUri(v_uri_462_);
v_res_464_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_464_, 0, _res.v0);
}
return v_res_464_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_Range_toLspRange(lean_object* v_text_465_, lean_object* v_r_466_){
_start:
{
lean_object* v_start_467_; lean_object* v_stop_468_; lean_object* v___x_470_; uint8_t v_isShared_471_; uint8_t v_isSharedCheck_477_; 
v_start_467_ = lean_ctor_get(v_r_466_, 0);
v_stop_468_ = lean_ctor_get(v_r_466_, 1);
v_isSharedCheck_477_ = !lean_is_exclusive(v_r_466_);
if (v_isSharedCheck_477_ == 0)
{
v___x_470_ = v_r_466_;
v_isShared_471_ = v_isSharedCheck_477_;
goto v_resetjp_469_;
}
else
{
lean_inc(v_stop_468_);
lean_inc(v_start_467_);
lean_dec(v_r_466_);
v___x_470_ = lean_box(0);
v_isShared_471_ = v_isSharedCheck_477_;
goto v_resetjp_469_;
}
v_resetjp_469_:
{
lean_object* v___x_472_; lean_object* v___x_473_; lean_object* v___x_475_; 
lean_inc_ref(v_text_465_);
v___x_472_ = l_Lean_FileMap_utf8PosToLspPos(v_text_465_, v_start_467_);
lean_dec(v_start_467_);
v___x_473_ = l_Lean_FileMap_utf8PosToLspPos(v_text_465_, v_stop_468_);
lean_dec(v_stop_468_);
if (v_isShared_471_ == 0)
{
lean_ctor_set(v___x_470_, 1, v___x_473_);
lean_ctor_set(v___x_470_, 0, v___x_472_);
v___x_475_ = v___x_470_;
goto v_reusejp_474_;
}
else
{
lean_object* v_reuseFailAlloc_476_; 
v_reuseFailAlloc_476_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_476_, 0, v___x_472_);
lean_ctor_set(v_reuseFailAlloc_476_, 1, v___x_473_);
v___x_475_ = v_reuseFailAlloc_476_;
goto v_reusejp_474_;
}
v_reusejp_474_:
{
return v___x_475_;
}
}
}
}
lean_object* runtime_initialize_Init_System_Uri(uint8_t builtin);
lean_object* runtime_initialize_Lean_Data_Lsp_Communication(uint8_t builtin);
lean_object* runtime_initialize_Lean_Data_Lsp_Diagnostics(uint8_t builtin);
lean_object* runtime_initialize_Lean_Data_Lsp_Extra(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_InfoTree_Util(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Server_Utils(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_System_Uri(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_Lsp_Communication(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_Lsp_Diagnostics(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_Lsp_Extra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_InfoTree_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Server_instInhabitedDocumentMeta_default = _init_l_Lean_Server_instInhabitedDocumentMeta_default();
lean_mark_persistent(l_Lean_Server_instInhabitedDocumentMeta_default);
l_Lean_Server_instInhabitedDocumentMeta = _init_l_Lean_Server_instInhabitedDocumentMeta();
lean_mark_persistent(l_Lean_Server_instInhabitedDocumentMeta);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Server_Utils(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_System_Uri(uint8_t builtin);
lean_object* initialize_Lean_Data_Lsp_Communication(uint8_t builtin);
lean_object* initialize_Lean_Data_Lsp_Diagnostics(uint8_t builtin);
lean_object* initialize_Lean_Data_Lsp_Extra(uint8_t builtin);
lean_object* initialize_Lean_Elab_InfoTree_Util(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Server_Utils(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_System_Uri(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Data_Lsp_Communication(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Data_Lsp_Diagnostics(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Data_Lsp_Extra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_InfoTree_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Server_Utils(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Server_Utils(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Server_Utils(builtin);
}
#ifdef __cplusplus
}
#endif
